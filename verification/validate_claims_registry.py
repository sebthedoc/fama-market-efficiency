#!/usr/bin/env python3
"""Validator and negative-control CI suite for claims_registry_v32.json."""

import sys

sys.dont_write_bytecode = True

import argparse
import copy
import hashlib
import json
import math
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple


DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[1]
ROOT = DEFAULT_REPO_ROOT
REGISTRY_PATH = Path(__file__).resolve().parent / "claims_registry_v32.json"

REQUIRED_TOP_LEVEL = {
    "registry_id",
    "schema_version",
    "version",
    "target_milestones",
    "created_wave",
    "dont_write_bytecode",
    "canonical_sources",
    "claims",
    "retired_claims",
}

REQUIRED_CLAIM_FIELDS = {
    "claim_id",
    "title",
    "category",
    "domain",
    "filtration_horizon_scope",
    "quantifier",
    "status",
    "certified_values",
    "source_bindings",
    "open_obligations",
    "retired_supersessions",
    "notes",
}

ALLOWED_QUANTIFIERS = {
    "universal",
    "existential",
    "pointwise",
    "partition_exact",
    "formal_kernel",
}

ALLOWED_STATUSES = {
    "CERTIFIED_PASS",
    "PASS_WITH_MINOR_NOTES",
    "PARTIAL_WITH_OPEN",
    "FORMAL_VERIFIED",
}

REQUIRED_RETIRED_FIELDS = {
    "retired_id",
    "label",
    "pattern_tokens",
    "reason",
    "superseded_by",
}


class ValidationError(Exception):
    """Raised when schema, provenance, numeric binding, or CI invariants fail."""


def resolve_json_path(doc: Any, path_expr: str) -> Any:
    if path_expr.startswith("/"):
        cur = doc
        for raw_part in path_expr[1:].split("/"):
            part = raw_part.replace("~1", "/").replace("~0", "~")
            if isinstance(cur, dict) and part in cur:
                cur = cur[part]
            else:
                raise ValidationError(f"JSON pointer '{path_expr}' failed at key '{part}'")
        return cur

    parts = path_expr.split(".")
    cur = doc
    i = 0
    while i < len(parts):
        if not isinstance(cur, dict):
            raise ValidationError(
                f"JSON path '{path_expr}' expected dict at segment '{parts[i]}'"
            )
        # Match longest dotted key (handles keys like 'global_summary_0_1_x_2.05_30.0')
        matched = False
        for j in range(len(parts), i, -1):
            candidate = ".".join(parts[i:j])
            if candidate in cur:
                cur = cur[candidate]
                i = j
                matched = True
                break
        if not matched:
            raise ValidationError(f"JSON path '{path_expr}' failed at key '{parts[i]}'")
    return cur


def values_equal(expected: Any, actual: Any) -> bool:
    if isinstance(expected, bool) or isinstance(actual, bool):
        return type(expected) is type(actual) and expected == actual
    if isinstance(expected, (int, float)) and isinstance(actual, (int, float)):
        if type(expected) is int and type(actual) is int:
            return expected == actual
        return math.isclose(float(expected), float(actual), rel_tol=0.0, abs_tol=1e-15)
    return expected == actual


def sha256_file(path: Path) -> Tuple[str, int]:
    data = path.read_bytes()
    return hashlib.sha256(data).hexdigest(), len(data)


def validate_registry(registry: Dict[str, Any], sources: Dict[str, Dict[str, Any]]) -> None:
    # 1. Top-level schema
    missing_top = REQUIRED_TOP_LEVEL - set(registry.keys())
    if missing_top:
        raise ValidationError(f"Missing top-level keys: {sorted(missing_top)}")
    if registry["registry_id"] != "claims_registry_v32":
        raise ValidationError(f"Unexpected registry_id: {registry['registry_id']}")
    if registry["dont_write_bytecode"] is not True:
        raise ValidationError("dont_write_bytecode must be true")

    # 2. Canonical sources exist and hashes match
    reg_sources = registry["canonical_sources"]
    if not isinstance(reg_sources, dict) or len(reg_sources) != 8:
        raise ValidationError(f"Expected exactly 8 canonical_sources entries, got {len(reg_sources)}")
    for sid, meta in reg_sources.items():
        if sid not in sources:
            raise ValidationError(f"Unknown canonical source id '{sid}'")
        p = ROOT / meta["path"]
        if not p.is_file():
            raise ValidationError(f"Missing canonical source file: {meta['path']}")
        digest, nbytes = sha256_file(p)
        if digest != meta["sha256"]:
            raise ValidationError(
                f"SHA-256 mismatch for {sid}: expected {meta['sha256']}, got {digest}"
            )
        if nbytes != meta["bytes"]:
            raise ValidationError(
                f"Byte size mismatch for {sid}: expected {meta['bytes']}, got {nbytes}"
            )

    # 3. Retired claims schema & token collection
    retired_claims = registry["retired_claims"]
    if not isinstance(retired_claims, list) or not retired_claims:
        raise ValidationError("retired_claims must be a non-empty list")
    retired_ids = set()
    banned_tokens: List[Tuple[str, str]] = []
    for rc in retired_claims:
        missing_rc = REQUIRED_RETIRED_FIELDS - set(rc.keys())
        if missing_rc:
            raise ValidationError(f"Retired claim missing fields: {sorted(missing_rc)}")
        rid = rc["retired_id"]
        if rid in retired_ids:
            raise ValidationError(f"Duplicate retired_id: {rid}")
        retired_ids.add(rid)
        if not rc["pattern_tokens"]:
            raise ValidationError(f"Retired claim {rid} must define non-empty pattern_tokens")
        for tok in rc["pattern_tokens"]:
            banned_tokens.append((rid, tok))

    # 4. Active claims schema, binding verification, and retired-token scan
    claims = registry["claims"]
    if not isinstance(claims, list) or not claims:
        raise ValidationError("claims must be a non-empty list")
    claim_ids = set()
    claims_by_id: Dict[str, Dict[str, Any]] = {}

    for clm in claims:
        missing_c = REQUIRED_CLAIM_FIELDS - set(clm.keys())
        if missing_c:
            raise ValidationError(
                f"Claim {clm.get('claim_id', '<unknown>')} missing fields: {sorted(missing_c)}"
            )
        cid = clm["claim_id"]
        if cid in claim_ids:
            raise ValidationError(f"Duplicate claim_id: {cid}")
        claim_ids.add(cid)
        claims_by_id[cid] = clm

        if clm["quantifier"] not in ALLOWED_QUANTIFIERS:
            raise ValidationError(f"Invalid quantifier in {cid}: {clm['quantifier']}")
        if clm["status"] not in ALLOWED_STATUSES:
            raise ValidationError(f"Invalid status in {cid}: {clm['status']}")
        for sup_id in clm["retired_supersessions"]:
            if sup_id not in retired_ids:
                raise ValidationError(f"Claim {cid} references unknown retired_id: {sup_id}")

        # Negative-token scan over active claim fields (excluding retired_supersessions)
        scan_payload = {
            k: v for k, v in clm.items() if k not in {"retired_supersessions", "open_obligations"}
        }
        serialized = json.dumps(scan_payload, sort_keys=True)
        for rid, tok in banned_tokens:
            if tok in serialized:
                raise ValidationError(
                    f"Banned retired claim token '{tok}' ({rid}) found in active claim {cid}"
                )

        # Verify every bound numeric/value against copied source JSON
        cert_vals = clm["certified_values"]
        bindings = clm["source_bindings"]
        if not bindings:
            raise ValidationError(f"Claim {cid} has no source_bindings")
        bound_fields = set()
        for b in bindings:
            sid = b["source_id"]
            jpath = b["json_path"]
            cfield = b["claim_field"]
            if sid not in sources:
                raise ValidationError(f"Claim {cid} binds unknown source_id '{sid}'")
            if cfield not in cert_vals:
                raise ValidationError(
                    f"Claim {cid} binding references missing certified_values key '{cfield}'"
                )
            src_val = resolve_json_path(sources[sid], jpath)
            clm_val = cert_vals[cfield]
            if not values_equal(src_val, clm_val):
                raise ValidationError(
                    f"Mismatch in {cid}.{cfield} vs {sid}:{jpath}: "
                    f"registry={clm_val!r}, source={src_val!r}"
                )
            bound_fields.add(cfield)
        unbound = set(cert_vals.keys()) - bound_fields
        if unbound:
            raise ValidationError(
                f"Claim {cid} has unbound certified_values keys: {sorted(unbound)}"
            )

    # Check every retired claim's superseded_by resolves to an active claim
    for rc in retired_claims:
        if rc["superseded_by"] not in claim_ids:
            raise ValidationError(
                f"Retired claim {rc['retired_id']} superseded_by unknown claim {rc['superseded_by']}"
            )

    # 5. Cross-claim mathematical & soundness invariants
    # 5a. G2 finite-amplitude quadfix clears z_B* in all variants
    g2 = claims_by_id["CLM-G2-QUADFIX-01"]["certified_values"]
    z_b = Decimal(g2["z_B_star_ref"])
    for key in [
        "z_fin_w117_L1_lb",
        "z_fin_true_L2_lb",
        "z_fin_true_L2_ch1pt_lb",
        "z_fin_Linf_lb",
    ]:
        if Decimal(g2[key]) <= z_b:
            raise ValidationError(f"G2 invariant failed: {key}={g2[key]} <= z_B*={z_b}")
    if not (
        g2["novikov_holds"]
        and g2["all_split_normal_sound"]
        and g2["e_tail_ub_sound"]
        and g2["clears_zB_star_all_variants"]
        and g2["hs_comb_ub_match"]
    ):
        raise ValidationError("G2 boolean soundness flag failed")

    # 5b. G3 continuum 800-tile exact partition
    g3 = claims_by_id["CLM-G3-CONTINUUM-800"]["certified_values"]
    if g3["n_tiles"] != 800 or g3["n_gaps"] != 0 or g3["n_failed"] != 0 or g3["total_OPEN"] != 0:
        raise ValidationError("G3 tile/gap/fail/OPEN invariant failed")
    if Fraction(g3["covered_measure_exact"]) != Fraction(11, 50) - Fraction(9, 50):
        raise ValidationError("G3 covered measure mismatch")
    if Fraction(g3["gap_measure_exact"]) != 0:
        raise ValidationError("G3 gap measure must be 0")
    if Decimal(g3["max_D_ub_b"]) >= 0:
        raise ValidationError(f"G3 max_D_ub_b must be strictly negative: {g3['max_D_ub_b']}")
    c_sum = (
        g3["c_D_NEG"]
        + g3["c_INFEAS_P"]
        + g3["c_INFEAS_SIG"]
        + g3["c_OPEN"]
        + g3["c_PROFIT_BELOW_B"]
    )
    if c_sum != g3["total_c_leaves"]:
        raise ValidationError(f"G3 c_leaves sum mismatch: {c_sum} != {g3['total_c_leaves']}")

    # 5c. G1 Ledger v3.2 strict area conservation & COLLAR_IFT separation
    g1 = claims_by_id["CLM-G1-LEDGER-V32"]["certified_values"]
    if g1["n_rectangles"] != 35 or g1["n_overlaps"] != 0 or not g1["exact_geometry_conserved"]:
        raise ValidationError("G1 v3.2 geometry conservation invariant failed")
    if Fraction(g1["exact_area_sum"]) != Fraction(559, 20):
        raise ValidationError("G1 exact area sum must be 559/20")
    def_sign = g1["area_feas"] + g1["area_infeas"]
    if not math.isclose(def_sign, g1["area_definite_sign"], rel_tol=0.0, abs_tol=1e-12):
        raise ValidationError(
            "G1 definite-sign invariant failed: area_definite_sign must equal "
            f"area_feas + area_infeas ({def_sign}), got {g1['area_definite_sign']} "
            "(COLLAR_IFT must NOT be counted as definite-sign FEAS)"
        )
    if g1["area_collar_ift"] <= 0:
        raise ValidationError("G1 area_collar_ift must be strictly positive and tracked separately")
    total_check = g1["area_feas"] + g1["area_infeas"] + g1["area_collar_ift"] + g1["area_open"]
    if not math.isclose(total_check, g1["area_total"], rel_tol=0.0, abs_tol=1e-12):
        raise ValidationError(f"G1 total area conservation failed: {total_check} != {g1['area_total']}")
    non_open_frac = (g1["area_definite_sign"] + g1["area_collar_ift"]) / g1["area_total"]
    if not math.isclose(non_open_frac, g1["frac_certified_non_open"], rel_tol=0.0, abs_tol=1e-12):
        raise ValidationError("G1 frac_certified_non_open invariant failed")
    if g1["frac_definite_sign"] >= g1["frac_certified_non_open"]:
        raise ValidationError(
            "G1 invariant failed: frac_definite_sign must be strictly less than "
            "frac_certified_non_open because COLLAR_IFT > 0"
        )
    # Also cross-check rectangles in source JSON
    g1_src = sources["g1_ledger_v32"]
    if len(g1_src["rectangles"]) != g1["n_rectangles"]:
        raise ValidationError("G1 source rectangle count mismatch")

    # 5d. G5 continuous band enclosure (Regime II UNCONDITIONAL vs Regime I CONDITIONAL_ON_W97_TW35)
    g5 = claims_by_id["CLM-G5-LOC-BAND-01"]["certified_values"]
    if g5["regime_II_status"] != "UNCONDITIONAL CERTIFIED_PASS":
        raise ValidationError(f"G5 Regime II must be UNCONDITIONAL CERTIFIED_PASS, got {g5['regime_II_status']}")
    if g5["regime_I_status"] != "CONDITIONAL_ON_W97_TW35":
        raise ValidationError(f"G5 Regime I must be CONDITIONAL_ON_W97_TW35, got {g5['regime_I_status']}")
    if not g5["regime_II_all_boxes_pass"]:
        raise ValidationError("G5 Regime II continuous band box pass flag failed")
    if Decimal(g5["regime_II_worst_dUB_per_eps_hi"]) >= 0:
        raise ValidationError("G5 Regime II worst_dUB_per_eps_hi must be < 0")
    if not g5["drift_disc_lt_1p608e_17"] or not g5["UB_W5_L4_strictly_below_ceiling"]:
        raise ValidationError("G5 drift_disc / UB ceiling check failed")
    r2_band = sources["g5_loc_band_repaired"]["gap2_continuous_band_enclosure"]["regime_II_band"]
    if len(r2_band["boxes"]) != r2_band["n_boxes"] or not all(b["pass"] for b in r2_band["boxes"]):
        raise ValidationError("G5 source box check failed for regime_II_band")

    # 5f. G4 finite-horizon H^2 threshold H_{0,star}*=160
    g4 = claims_by_id["CLM-G4-FINITEH-160"]["certified_values"]
    if g4["H0_star_unconditional"] != 160 or g4["r_loc"] != 0 or g4["inflated_OPEN"] != 0:
        raise ValidationError("G4 finite-horizon threshold invariant failed")
    if Decimal(g4["max_outer_D_ub_159_b"]) <= 0 or Decimal(g4["max_outer_D_ub_160_b"]) >= 0:
        raise ValidationError("G4 first-certified-horizon invariant failed (need H=159 outer UB > 0 [uncertified] and H=160 outer UB < 0)")

    # 5g. T4PP-G3 SEC Form N-CSR Broad 90.32% + W133 offline Item C.3(b)/C.7 NO
    ncsr = claims_by_id["CLM-T4PPG3-NCSR-9032"]["certified_values"]
    if not math.isclose(ncsr["broad_w99_merged_pct"], 90.32, rel_tol=0.0, abs_tol=1e-9):
        raise ValidationError("T4PP-G3 Broad linkage must be 90.32%")
    if ncsr["nport_p_verdict"] != "NO" or ncsr["return_info_oth_ind_hits"] != 0:
        raise ValidationError("W133 N-PORT-P negative probe invariant failed")
    if not str(ncsr["ncen_verdict"]).startswith("NO"):
        raise ValidationError("W133 N-CEN negative probe invariant failed")

    # 5e. Lean 53 formal checker + cross-file SHA-256 link to G3
    ln = claims_by_id["CLM-LEAN53-G3CHECK-01"]["certified_values"]
    if not (ln["compile_ok"] and ln["hygiene_ok"] and ln["axioms_all_clean"]):
        raise ValidationError("Lean 53 compile/hygiene/axioms check failed")
    if ln["audited_theorems"] != ln["total_theorems"] or ln["total_theorems"] != 32:
        raise ValidationError("Lean 53 theorem count mismatch")
    if ln["lean_mutations_killed"] != ln["lean_mutations_total"]:
        raise ValidationError("Lean 53 Lean mutations not all killed")
    if ln["python_mutations_killed"] != ln["python_mutations_total"]:
        raise ValidationError("Lean 53 Python driver mutations not all killed")
    if not ln["python_driver_checkChain_pass"]:
        raise ValidationError("Lean 53 Python driver checkChain failed")
    if ln["python_driver_source_sha256"] != g3["canonical_jsonl_sha256"]:
        raise ValidationError(
            "Cross-certificate SHA-256 mismatch between Lean 53 driver and G3 canonical JSONL"
        )


def run_negative_controls(
    registry: Dict[str, Any], sources: Dict[str, Dict[str, Any]]
) -> List[str]:
    cases = []

    # Neg 1: Inject retired H_0*=146
    r1 = copy.deepcopy(registry)
    r1["claims"][0]["notes"] += " Legacy ref H_0*=146."
    cases.append(("NEG_H0_STAR_146", r1))

    # Neg 2: Inject retired Broad 88.75%
    r2 = copy.deepcopy(registry)
    r2["claims"][2]["title"] = "Broad 88.75% coverage"
    cases.append(("NEG_BROAD_8875", r2))

    # Neg 3: Inject retired L_off=22 eps*=3e-9
    r3 = copy.deepcopy(registry)
    r3["claims"][3]["domain"] += " (L_off=22 eps*=3e-9)"
    cases.append(("NEG_LOFF22_EPS3E9", r3))

    # Neg 4: Count COLLAR_IFT as definite-sign FEAS in G1 v3.2
    r4 = copy.deepcopy(registry)
    for clm in r4["claims"]:
        if clm["claim_id"] == "CLM-G1-LEDGER-V32":
            cv = clm["certified_values"]
            cv["area_feas"] = cv["area_feas"] + cv["area_collar_ift"]
            cv["area_definite_sign"] = cv["area_feas"] + cv["area_infeas"]
            cv["area_collar_ift"] = 0.0
    cases.append(("NEG_COLLAR_IFT_AS_FEAS", r4))

    # Neg 5: Tamper G3 max_D_ub_b to positive
    r5 = copy.deepcopy(registry)
    for clm in r5["claims"]:
        if clm["claim_id"] == "CLM-G3-CONTINUUM-800":
            clm["certified_values"]["max_D_ub_b"] = "1.0E-12"
    cases.append(("NEG_G3_POSITIVE_D_UB", r5))

    # Neg 6: Tamper Lean 53 cross-certificate SHA-256
    r6 = copy.deepcopy(registry)
    for clm in r6["claims"]:
        if clm["claim_id"] == "CLM-LEAN53-G3CHECK-01":
            clm["certified_values"]["python_driver_source_sha256"] = "0" * 64
    cases.append(("NEG_LEAN53_SHA_MISMATCH", r6))

    # Neg 7: Inject retired 9.7124e-23 as canonical-Q bound
    r7 = copy.deepcopy(registry)
    for clm in r7["claims"]:
        if clm["claim_id"] == "CLM-G5-LOC-BAND-01":
            clm["notes"] += " Legacy canonical-Q bound 9.7124e-23."
    cases.append(("NEG_CANONQ_97124E23", r7))

    passed: List[str] = []
    for name, mutated in cases:
        try:
            validate_registry(mutated, sources)
        except ValidationError as exc:
            print(f"[NEG PASS] {name}: rejected as expected -> {exc}")
            passed.append(name)
        else:
            raise ValidationError(f"Negative control {name} FAILED to reject invalid registry!")
    return passed


def main() -> int:
    global ROOT
    parser = argparse.ArgumentParser(description="Validate claims_registry_v32.json and run negative-control CI suite")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=DEFAULT_REPO_ROOT,
        help="Path to repository root containing canonical source JSONs (default: auto-detected repo root)",
    )
    parser.add_argument(
        "--registry",
        type=Path,
        default=REGISTRY_PATH,
        help="Path to claims_registry_v32.json",
    )
    args = parser.parse_args()
    ROOT = args.repo_root.resolve()
    reg_path = args.registry.resolve()

    registry = json.loads(reg_path.read_text(encoding="utf-8"))
    sources: Dict[str, Dict[str, Any]] = {}
    for sid, meta in registry["canonical_sources"].items():
        sources[sid] = json.loads((ROOT / meta["path"]).read_text(encoding="utf-8"))

    validate_registry(registry, sources)
    n_claims = len(registry["claims"])
    n_bindings = sum(len(c["source_bindings"]) for c in registry["claims"])
    n_retired = len(registry["retired_claims"])
    n_sources = len(registry["canonical_sources"])
    print(
        f"[OK] Registry valid: {n_claims} active claims, {n_bindings} verified source bindings, "
        f"{n_retired} retired claims, {n_sources}/{n_sources} canonical SHA-256 hashes verified."
    )

    neg_passed = run_negative_controls(registry, sources)
    print(f"[OK] Negative-control CI suite passed: {len(neg_passed)}/{len(neg_passed)} rejected.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
