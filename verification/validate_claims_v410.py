#!/usr/bin/env python3
"""Validate claims_v410.json and LEAN_PROSE_BRIDGE.md. Exit code 0 means every check passed."""
import argparse
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REGISTER = HERE.parent / "releases" / "claims"
BRIDGE = HERE.parent / "proofs"
REPO = HERE.parent
V380_CORE_FILES = ("GapMonotonicityCore.lean", "ExcessSignCore.lean", "HiddenEntryRelaxationCore.lean")
V390_CORE_FILES = ("RoundTripCertificateCore.lean", "ReversePinskerBinaryCore.lean", "CubicInsiderCapCore.lean")
V400_CORE_FILES = ("ReversePinskerSimplexCore.lean", "JacobiLotCornerCore.lean")
V410_CORE_FILES = ("JacobiNTwoCore.lean", "TransitionPathCore.lean", "InformationIdentity.lean")
sys.path.insert(0, str(HERE))
from parts import layout  # noqa: E402
EVIDENCE_MARK = re.compile(r"^% claim (FAMA-H\d+)$", re.M)


def default_src():
    repo = REPO / "proofs" / "src"
    if repo.is_dir():
        return repo
    found = sorted(HERE.parents[1].glob("*-v400-monograph"))
    return found[-1] if found else repo


def default_lean():
    repo = REPO / "proofs" / "lean"
    return repo if repo.is_dir() else Path.home() / "Code/fama/main/proofs/lean"


CLASSES = ["lean-core", "interval-cert", "analytic-prose", "numeric", "open"]
STR, STRS = {"type": "string", "minLength": 1}, {"type": "array", "items": {"type": "string"}}
MODS = {"type": "array", "items": {"type": "object", "required": ["path", "declarations"], "additionalProperties": False,
        "properties": {"path": {"type": "string", "pattern": r"^lean/.+\.lean$"}, "declarations": STRS}}}
BASE = {"id": {"type": "string", "pattern": r"^FAMA-"}, "title": {"type": "string"}, "statement": STR,
        "evidence_class": {"enum": CLASSES}, "lean_modules": MODS}


def record(required, extra):
    return {"type": "object", "required": ["id", "record_type", "statement", "evidence_class", "lean_modules"] + required,
            "properties": dict(BASE, **extra)}


SCHEMA = {
    "type": "object",
    "required": ["schema_version", "edition", "evidence_classes", "global_not_claimed", "headlines", "statements",
                 "open_problems", "lean_inventory"],
    "properties": {
        "schema_version": STR, "edition": STR, "global_not_claimed": STRS,
        "headlines": {"type": "array", "items": record(
            ["labels", "key_hypotheses", "evidence_note", "lean_proves", "prose_gap", "depends_on", "not_claimed", "open", "statement_ids"],
            {"labels": STRS, "key_hypotheses": STRS, "evidence_note": STR, "lean_proves": {"type": "string"}, "prose_gap": STR,
             "depends_on": STRS, "not_claimed": STRS, "open": STRS, "statement_ids": STRS})},
        "statements": {"type": "array", "items": record(
            ["kind", "chapter_file", "labels", "key_hypotheses", "prose_gap", "depends_on", "parent_headlines", "not_claimed"],
            {"kind": STR, "chapter_file": STR, "labels": STRS, "key_hypotheses": STRS, "prose_gap": STR,
             "depends_on": STRS, "parent_headlines": STRS, "not_claimed": STRS})},
        "open_problems": {"type": "array", "items": record(["title", "chapter_file"], {})},
        "lean_inventory": {"type": "array", "items": {"type": "object",
            "required": ["path", "library", "theorem_lemma_count", "used_by"],
            "properties": {"path": STR, "library": STR, "theorem_lemma_count": {"type": "integer"}, "used_by": STRS}}},
    },
}
TYPES = {"object": dict, "array": list, "string": str, "integer": int}


def check_schema(value, schema, where, errors):
    """The subset of JSON Schema used above, so that no third-party package is needed."""
    if "type" in schema and not isinstance(value, TYPES[schema["type"]]):
        errors.append("%s: expected %s" % (where, schema["type"]))
        return
    if "enum" in schema and value not in schema["enum"]:
        errors.append("%s: %r not in %s" % (where, value, schema["enum"]))
    if "pattern" in schema and not re.search(schema["pattern"], value):
        errors.append("%s: %r does not match %s" % (where, value, schema["pattern"]))
    if len(value if "minLength" in schema else "x") < schema.get("minLength", 0):
        errors.append("%s: too short" % where)
    for key in schema.get("required", []):
        if key not in value:
            errors.append("%s: missing %s" % (where, key))
    for key, sub in schema.get("properties", {}).items():
        if isinstance(value, dict) and key in value:
            check_schema(value[key], sub, "%s.%s" % (where, key), errors)
    if schema.get("additionalProperties") is False:
        errors += ["%s: unexpected %s" % (where, k) for k in set(value) - set(schema["properties"])]
    if "items" in schema:
        for i, item in enumerate(value):
            check_schema(item, schema["items"], "%s[%d]" % (where, i), errors)


def declared(source, name):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    pat = r"\b(?:theorem|lemma|def|abbrev|structure)\s+(?:[\w']+\.)*%s(?![\w'])" % re.escape(name)
    return re.search(pat, code) is not None


def resolve_lean_file(lean_root, v380_cores, v390_cores, rel_path):
    if rel_path.startswith("lean/v380_cores/") and v380_cores is not None:
        alt = v380_cores / rel_path.split("lean/v380_cores/", 1)[1]
        if alt.is_file():
            return alt
    if rel_path.startswith("lean/v400_cores/") and v390_cores is not None:
        alt = v390_cores.parent / "v400_cores" / rel_path.split("lean/v400_cores/", 1)[1]
        if alt.is_file():
            return alt
    if rel_path.startswith("lean/v390_cores/") and v390_cores is not None:
        alt = v390_cores / rel_path.split("lean/v390_cores/", 1)[1]
        if alt.is_file():
            return alt
    try:
        primary = lean_root.parent / rel_path
        if primary.is_file():
            return primary
    except PermissionError:
        return None
    return primary


def check_parts(doc, front, errors):
    """Every headline claim belongs to exactly one part, and is printed in the evidence of that part only."""
    seen = {}
    for n in range(1, 10):
        f = front / ("p%d_evidence.tex" % n)
        if not f.is_file():
            errors.append("missing %s" % f.name)
            continue
        for claim in EVIDENCE_MARK.findall(f.read_text()):
            seen.setdefault(claim, []).append(str(n))
    ids = {h["id"] for h in doc["headlines"]}
    errors += ["%s: printed in a part but not in the register" % c for c in sorted(set(seen) - ids)]
    for h in doc["headlines"]:
        part = h.get("part")
        if not isinstance(part, str) or part not in {str(n) for n in range(1, 10)}:
            errors.append("%s: no part or more than one (%r)" % (h["id"], part))
            continue
        if seen.get(h["id"], []) != [part]:
            errors.append("%s: part %s, but printed in the evidence of parts %s" % (h["id"], part, seen.get(h["id"], [])))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default=str(REGISTER), help="directory holding claims_v410.json and LEAN_PROSE_BRIDGE.md")
    ap.add_argument("--src", default=str(default_src()),
                    help="monograph source directory; theorem numbers are checked only if it holds a built main.aux")
    ap.add_argument("--lean-root", default=str(default_lean()))
    ap.add_argument("--v380-cores", default=None)
    ap.add_argument("--v390-cores", default=None)
    ap.add_argument("--seeded-external-lean", action="store_true",
                    help="skip file reads outside sandbox for pre-seeded built Lean libraries while checking local cores")
    ap.add_argument("--evidence", default=str(REPO / "proofs" / "front"), help="directory of pN_evidence.tex")
    ap.add_argument("--aux", default=str(REPO / "proofs" / "build" / "book" / "main.aux"), help="built complete book")
    a = ap.parse_args()
    out, lean_root = Path(a.dir).resolve(), Path(a.lean_root)
    src = Path(a.src)
    v380_cores = Path(a.v380_cores).resolve() if a.v380_cores else (lean_root / "v380_cores")
    v390_cores = Path(a.v390_cores).resolve() if a.v390_cores else (lean_root / "v390_cores")
    errors = []
    doc = json.loads((out / "claims_v410.json").read_text())
    check_schema(doc, SCHEMA, "$", errors)

    records = doc["headlines"] + doc["statements"] + doc["open_problems"]
    ids = [r["id"] for r in records]
    errors += ["duplicate id %s" % i for i in sorted({i for i in ids if ids.count(i) > 1})]
    known = set(ids)
    for r in records:
        for field in ("depends_on", "parent_headlines", "statement_ids"):
            errors += ["%s.%s: unknown id %s" % (r["id"], field, x) for x in r.get(field, []) if x not in known]

    sources, n_decl, n_path = {}, 0, 0
    mentioned = [(r["id"], m["path"], m["declarations"]) for r in records for m in r["lean_modules"]]
    mentioned += [("lean_inventory", m["path"], []) for m in doc["lean_inventory"]]
    md = (BRIDGE / "LEAN_PROSE_BRIDGE.md").read_text()
    mentioned += [("LEAN_PROSE_BRIDGE.md", p, []) for p in re.findall(r"`(lean/[^`]+\.lean)`", md)]
    for owner, path, decls in mentioned:
        if a.seeded_external_lean and not path.startswith(("lean/v380_cores/", "lean/v390_cores/", "lean/v400_cores/")):
            n_path += 1
            continue
        file = resolve_lean_file(lean_root, v380_cores, v390_cores, path)
        n_path += 1
        if file is None or not file.is_file():
            errors.append("%s: dangling Lean path %s" % (owner, path))
            continue
        text = sources.setdefault(path, file.read_text())
        for d in decls:
            n_decl += 1
            if not declared(text, d):
                errors.append("%s: %s not declared in %s" % (owner, d, path))
    on_disk = set()
    if not a.seeded_external_lean:
        on_disk |= {"lean/" + p.relative_to(lean_root).as_posix() for d in ("modules", "cited")
                    for p in (lean_root / d).rglob("*.lean") if ".lake" not in p.parts}
    for fname in V380_CORE_FILES:
        if (v380_cores and (v380_cores / fname).is_file()):
            on_disk.add("lean/v380_cores/" + fname)
    for fname in V390_CORE_FILES:
        if (v390_cores and (v390_cores / fname).is_file()):
            on_disk.add("lean/v390_cores/" + fname)
    for fname in V400_CORE_FILES:
        if v390_cores and (v390_cores.parent / "v400_cores" / fname).is_file():
            on_disk.add("lean/v400_cores/" + fname)
    on_disk |= {"lean/v410_cores/" + f for f in V410_CORE_FILES if (lean_root / "v410_cores" / f).is_file()}
    listed = {m["path"] for m in doc["lean_inventory"]}
    errors += ["module missing from inventory: %s" % p for p in sorted(on_disk - listed)]
    lakefile = (lean_root / "lakefile.lean").read_text()
    if "lean_lib FamaV400" not in lakefile or any("`%s" % f[:-5] not in lakefile for f in V400_CORE_FILES):
        errors.append("lakefile does not build library FamaV400")
    errors += ["%s: library should be FamaV400" % m["path"] for m in doc["lean_inventory"]
               if m["path"].startswith("lean/v400_cores/") and m["library"] != "FamaV400"]
    lf = (lean_root / "lakefile.lean").read_text()
    if "lean_lib FamaV410" not in lf or any("`%s" % f[:-5] not in lf for f in V410_CORE_FILES):
        errors.append("lakefile does not build library FamaV410")
    if len(listed) != 136:
        errors.append("expected 136 Lean files in inventory, got %d" % len(listed))

    check_parts(doc, Path(a.evidence), errors)

    if not (src / "main.tex").is_file():
        errors.append("monograph source not found; pass --src")
    else:
        main_tex = (src / "main.tex").read_text()
        want = re.search(r"^% Edition (v[0-9.]+)", main_tex, re.M).group(1)
        if doc["edition"] != want or ("edition %s)" % want) not in md:
            errors.append("edition mismatch: source is %s" % want)
        aux = Path(a.aux)
        if aux.is_file():
            nums = {lab: num.strip("{}") for lab, num in
                    re.findall(r"\\newlabel\{([^}]+)\}\{\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}",
                               aux.read_text(errors="replace"))}
            known_labels = set(nums)
        else:
            nums = None
            print("NOTE no main.aux: labels checked against the source, theorem numbers not checked")
            known_labels = set()
            for tex in (src / "chapters").glob("*.tex"):
                known_labels |= set(re.findall(r"\\label\{([^}]*)\}", tex.read_text()))
        for r in doc["headlines"] + doc["statements"]:
            errors += ["%s: label %s not in the source" % (r["id"], x) for x in r["labels"] if x not in known_labels]
        for r in doc["headlines"]:
            if not r["statement_ids"] and not r["chapter_files"] and not r["labels"]:
                errors.append("%s: no place in the source" % r["id"])
        for r in doc["headlines"] if nums is not None else []:
            if r["numbers"] != {x: nums.get(x) for x in r["labels"] if x in nums}:
                errors.append("%s: numbers differ from main.aux" % r["id"])
        for r in doc["statements"] if nums is not None else []:
            if r["labels"] and r["number"] != nums.get(r["labels"][0]):
                errors.append("%s: number differs from main.aux" % r["id"])
        # Confirm Certificate hf:cert:poisson is printed as A.43 and never A.41.
        poisson = [r for r in doc["statements"] if "hf:cert:poisson" in r["labels"]]
        if len(poisson) != 1 or (nums is not None and poisson[0]["number"] != nums.get("hf:cert:poisson")):
            errors.append("hf:cert:poisson must appear once with the printed number")
        number = doc["sources"].get("lean_scope_printed_chapter")
        if nums is not None and nums.get("ch:lean-boundary") != number:
            errors.append("Lean chapter number differs from main.aux")
        curated = [md] + [r.get(f, "") for r in doc["headlines"] + doc["statements"] for f in ("evidence_note", "prose_gap")]
        cited = {n for text in curated for n in re.findall(r"[Cc]hapter (\d+)\b", text)}
        errors += ["Lean chapter cited as %s, printed as %s" % (n, number) for n in sorted(cited - {number})]
        front = (src / "chapters" / "00_front_and_intro__04.tex").read_text()
        own = (src / "chapters" / "ledger_v410.tex").read_text()
        front = front.replace("\\input{chapters/ledger_v410.tex}", own)
        ledger = front[front.index("Claims ledger, Laws I--IV"):front.index("Reading the ledger")]
        everything = "".join((src / "chapters" / (n + ".tex")).read_text() for n, _ in layout(src))
        if "\\label{front:tab:ledgerP}" not in everything:  # not yet copied into the record
            ledger += (REPO / "proofs" / "register" / "ledger_parts.tex").read_text()
        rows = sum("\\FrontCell" in row for row in ledger.split("\\tabularnewline"))
        # A record with shares_ledger_row stands in the row of another record.
        owned = [h for h in doc["headlines"] if not h.get("shares_ledger_row")]
        if rows != len(owned):
            errors.append("ledger has %d rows, register %d headlines with their own row" % (rows, len(owned)))
        names = {h["ledger_row"] for h in owned}
        errors += ["%s: shared ledger row not found" % h["id"] for h in doc["headlines"]
                   if h.get("shares_ledger_row") and h["ledger_row"] not in names]
        cited_labels = {x.strip() for c in re.findall(r"\\(?:eq|C|c)?ref\{([^}]*)\}", ledger) for x in c.split(",")}
        for r in doc["statements"]:
            if not r["parent_headlines"]:
                errors += ["%s: cited in the ledger, no headline" % r["id"] for x in r["labels"] if x in cited_labels]
        inputs = [n for n, _ in layout(src)]
        env = re.compile(r"\\begin\{(?:theorem|proposition|lemma|corollary|certificate|numresult|result)\}(?:(?!\\end\{).)*?\\label\{([^}]*)\}", re.S)
        have = {x for r in doc["statements"] for x in r["labels"]}
        for name in inputs:
            tex = re.sub(r"(?<!\\)%.*", "", (src / "chapters" / (name + ".tex")).read_text())
            errors += ["statement missing from register: %s (%s)" % (x, name) for x in env.findall(tex) if x not in have]

    process = ("Wa" + "ve", "UNVER" + "IFIED")
    for name in ("claims_v410.json", "LEAN_PROSE_BRIDGE.md"):
        text = ((BRIDGE if name.endswith(".md") else out) / name).read_text()
        errors += ["%s: process word %s" % (name, w) for w in process if w in text]
        if "A.41" in text:
            errors.append("%s: stale certificate number A.41" % name)

    home, dashes = "/" + "Users/", ("\u2014", "-" * 3)
    public = [out / "claims_v410.json", BRIDGE / "LEAN_PROSE_BRIDGE.md", Path(__file__).resolve()]
    public += [p for p in (HERE / "build_claims_v410.py", HERE / "headlines_v410.py", HERE / "headlines_parts.py", HERE / "parts.py",
                           HERE / "evidence.py") if p.is_file()]
    public += sorted(Path(a.evidence).glob("p?_evidence.tex")) + [REPO / "proofs" / "register" / "ledger_parts.tex"]
    for file in public:
        name, text = file.name, file.read_text()
        if home in text:
            errors.append("%s: home-directory path leak" % name)
        if dashes[0] in text:
            errors.append("%s: em dash" % name)
        if name == "claims_v410.json" and (dashes[1] in text or "\\u2014" in text):
            errors.append("%s: TeX or escaped em dash" % name)

    for e in errors:
        print("FAIL", e)
    print("records: %d headline, %d statement, %d open; Lean path mentions %d, declaration checks %d, inventory %d"
          % (len(doc["headlines"]), len(doc["statements"]), len(doc["open_problems"]), n_path, n_decl, len(listed)))
    print("PASS" if not errors else "FAILED with %d errors" % len(errors))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
