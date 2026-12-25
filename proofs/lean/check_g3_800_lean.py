#!/usr/bin/env python3
"""Exact rational partition checker for T4P-G3 800 canonical tiles.

Mirrors the exact Lean 4 predicate `Fama.RationalPartitionG3.checkChain`
from `RationalPartitionG3.lean` (module #53) using exact `fractions.Fraction`:

  checkChain [] lo hi             = (lo == hi)
  checkChain ((a, b, m) :: r) l h = (a == l) && (a < b) && (m < 0) && checkChain r b h

Strictly read-only on `verification/g3_800_canonical_tiles.jsonl`.
Exits 0 iff all 800 canonical tiles pass and all 5 mutation checks are rejected.
"""
import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction
from typing import List, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
DEFAULT_TILES = os.path.join(
    REPO, "verification", "g3_800_canonical_tiles.jsonl"
)

G3_LO = Fraction(9, 50)
G3_HI = Fraction(11, 50)
G3_DV = Fraction(1, 20000)
G3_WIDTH = Fraction(1, 25)
EXPECTED_N = 800

Tile = Tuple[Fraction, Fraction, Fraction]


def check_chain(tiles: List[Tile], lo: Fraction, hi: Fraction) -> Tuple[bool, str]:
    """Iterative exact equivalent of Lean `Fama.RationalPartitionG3.checkChain`."""
    cur = lo
    for idx, (a, b, m) in enumerate(tiles):
        if a != cur:
            return False, f"tile[{idx}]: endpoint mismatch a={a} != cur={cur}"
        if not (a < b):
            return False, f"tile[{idx}]: non-positive width a={a} >= b={b}"
        if not (m < 0):
            return False, f"tile[{idx}]: non-negative margin m={m}"
        cur = b
    if cur != hi:
        return False, f"final endpoint mismatch cur={cur} != hi={hi}"
    return True, "ok"


def sum_widths(tiles: List[Tile]) -> Fraction:
    total = Fraction(0)
    for a, b, _ in tiles:
        total += b - a
    return total


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_canonical_tiles(path: str) -> Tuple[List[Tile], List[dict]]:
    tiles: List[Tile] = []
    meta_errors: List[str] = []
    records: List[dict] = []
    with open(path, "r", encoding="utf-8") as f:
        for idx, line in enumerate(f):
            row = json.loads(line)
            if row.get("fail"):
                meta_errors.append(f"row[{idx}]: non-empty fail={row['fail']}")
            certs = row.get("cert", [])
            if len(certs) != 1:
                meta_errors.append(f"row[{idx}]: expected 1 cert, got {len(certs)}")
                continue
            c = certs[0]
            if c.get("OPEN") != 0:
                meta_errors.append(f"row[{idx}]: OPEN={c.get('OPEN')} != 0")
            a = Fraction(row["chunk_lo"])
            b = Fraction(row["chunk_hi"])
            ca = Fraction(c["v_lo_frac"])
            cb = Fraction(c["v_hi_frac"])
            if a != ca or b != cb:
                meta_errors.append(
                    f"row[{idx}]: chunk ({a},{b}) != cert ({ca},{cb})"
                )
            m = Fraction(str(c["max_D_ub_b"]))
            tiles.append((a, b, m))
            records.append(
                {
                    "index": idx,
                    "lo_frac": str(a),
                    "hi_frac": str(b),
                    "max_D_ub_b_str": str(c["max_D_ub_b"]),
                    "max_D_ub_b_frac": f"{m.numerator}/{m.denominator}",
                    "margin_neg": m < 0,
                    "width_eq_dv": (b - a) == G3_DV,
                }
            )
    if meta_errors:
        raise ValueError("Metadata validation errors:\n" + "\n".join(meta_errors))
    return tiles, records


def run_python_mutations(tiles: List[Tile], worst_idx: int) -> List[dict]:
    results = []

    def test(name: str, mutated: List[Tile]) -> None:
        ok, reason = check_chain(mutated, G3_LO, G3_HI)
        results.append(
            {
                "name": name,
                "rejected": not ok,
                "reason": reason,
            }
        )

    # 1. Missing tile (drop worst tile)
    m_missing = tiles[:worst_idx] + tiles[worst_idx + 1 :]
    test("missing_tile_217", m_missing)

    # 2. Shifted endpoint (shift worst tile lo and prev tile hi by +1/100000)
    # Wait: shifting only worst tile lo also introduces a gap; shifting the shared
    # boundary without matching next or shifting first tile lo tests endpoint mismatch.
    m_shifted = list(tiles)
    a0, b0, m0 = m_shifted[0]
    m_shifted[0] = (a0 + Fraction(1, 100000), b0, m0)
    test("shifted_start_endpoint", m_shifted)

    # 3. Gap (between tile 216 and tile 217)
    m_gap = list(tiles)
    aw, bw, mw = m_gap[worst_idx]
    m_gap[worst_idx] = (aw + Fraction(1, 100000), bw, mw)
    test("gap_before_tile_217", m_gap)

    # 4a. Non-positive margin: zero
    m_zero = list(tiles)
    m_zero[worst_idx] = (aw, bw, Fraction(0))
    test("zero_margin_tile_217", m_zero)

    # 4b. Non-positive margin: strictly positive
    m_pos = list(tiles)
    m_pos[worst_idx] = (aw, bw, Fraction(1, 10**12))
    test("positive_margin_tile_217", m_pos)

    # 5. Swapped order (swap tile 216 and tile 217)
    m_swap = list(tiles)
    m_swap[worst_idx - 1], m_swap[worst_idx] = m_swap[worst_idx], m_swap[worst_idx - 1]
    test("swapped_order_216_217", m_swap)

    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tiles", default=DEFAULT_TILES)
    parser.add_argument("--json-out", default=None)
    args = parser.parse_args()

    digest = sha256_file(args.tiles)
    tiles, records = load_canonical_tiles(args.tiles)

    n_tiles = len(tiles)
    chain_ok, chain_reason = check_chain(tiles, G3_LO, G3_HI)
    total_width = sum_widths(tiles)
    gap = (G3_HI - G3_LO) - total_width
    all_uniform_dv = all((b - a) == G3_DV for a, b, _ in tiles)
    all_margin_neg = all(m < 0 for _, _, m in tiles)

    worst_idx = max(range(n_tiles), key=lambda i: tiles[i][2])
    wa, wb, wm = tiles[worst_idx]
    worst_rec = records[worst_idx]

    mutations = run_python_mutations(tiles, worst_idx)
    mut_killed = sum(1 for m in mutations if m["rejected"])

    all_pass = (
        n_tiles == EXPECTED_N
        and chain_ok
        and total_width == G3_WIDTH
        and gap == 0
        and all_uniform_dv
        and all_margin_neg
        and mut_killed == len(mutations)
    )

    summary = {
        "source_file": os.path.relpath(args.tiles, REPO),
        "source_sha256": digest,
        "domain_lo": str(G3_LO),
        "domain_hi": str(G3_HI),
        "expected_width": str(G3_WIDTH),
        "expected_dv": str(G3_DV),
        "n_tiles": n_tiles,
        "checkChain_pass": chain_ok,
        "checkChain_reason": chain_reason,
        "sumWidths": str(total_width),
        "gapMeasure": f"{gap.numerator}/{gap.denominator}",
        "all_uniform_dv": all_uniform_dv,
        "all_margin_neg": all_margin_neg,
        "worst_tile": {
            "index": worst_idx,
            "lo_frac": str(wa),
            "hi_frac": str(wb),
            "width_frac": str(wb - wa),
            "max_D_ub_b_str": worst_rec["max_D_ub_b_str"],
            "max_D_ub_b_frac": worst_rec["max_D_ub_b_frac"],
            "strictly_negative": wm < 0,
        },
        "python_mutations_killed": mut_killed,
        "python_mutations_total": len(mutations),
        "python_mutations": mutations,
        "status": "PASS" if all_pass else "FAIL",
    }

    print(f"Source: {summary['source_file']} (SHA-256: {digest[:16]}...)")
    print(f"Tiles: {n_tiles} | Domain: {G3_LO} -> {G3_HI} | Width: {total_width} | Gap: {summary['gapMeasure']}")
    print(f"checkChain: {chain_ok} ({chain_reason})")
    print(f"Uniform dv={G3_DV}: {all_uniform_dv} | All max_D_ub_b < 0: {all_margin_neg}")
    print(
        f"Worst tile [{worst_idx}]: [{wa}, {wb}], max_D_ub_b={worst_rec['max_D_ub_b_str']} "
        f"(exact {worst_rec['max_D_ub_b_frac']})"
    )
    print(f"Python mutations killed: {mut_killed}/{len(mutations)}")
    for m in mutations:
        print(f"  - {m['name']}: rejected={m['rejected']} ({m['reason']})")
    print(f"STATUS: {summary['status']}")

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)

    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
