#!/usr/bin/env python3
"""
Assemble the verdict of a full regeneration of Certificate 5.25.

Usage: check_g3_full.py DIR [DIR ...] [--out summary.json]
Each DIR holds tile_NNN.json files written by repro_g3_tile_sample.py, one tile
per file.  Exit code 0 only if all 800 tiles are present, each passes the
certificate's own criteria and each agrees with the shipped record in every
non-timing field.  The criteria and the comparison are evaluated here from the
fields; the flags own_pass and record_match written by the generator must agree
but are not relied on.
"""
import argparse
import glob
import json
import os
import sys
from fractions import Fraction

ap = argparse.ArgumentParser()
ap.add_argument("dirs", nargs="+")
ap.add_argument("--out", default=None)
ap.add_argument("--record", default="verification/g3_800_canonical_tiles.jsonl")
a = ap.parse_args()

with open(a.record) as fh:
    record = [json.loads(line) for line in fh if line.strip()]
if len(record) != 800:
    sys.exit("record does not hold 800 tiles")


def strip(c):
    return {k: v for k, v in c.items() if k != "elapsed_s"}


def defects(i, r, head):
    """Reasons why row r is not a certificate of tile i (empty list: accepted)."""
    lo, hi = Fraction(9, 50) + Fraction(i, 20000), Fraction(9, 50) + Fraction(i + 1, 20000)
    out = []
    if len(r["generated"]) != 1 or r["failed"]:
        return ["not a single certified tile"]
    c = r["generated"][0]
    if Fraction(c["v_lo_frac"]) != lo or Fraction(c["v_hi_frac"]) != hi:
        out.append("generated interval")
    if (r["te_comp"], r["te_hess"]) != ((3, 4) if i < 438 else (6, 8)):
        out.append("quadrature exponents")
    if (head["mpmath"], head["dps_globals"], head["dps_tiles"], head["r_B"]) != ("1.4.1", 80, 50, "0.0015"):
        out.append("settings")
    n = c["c_counts"]
    if not (c["OPEN"] == 0 and n["OPEN"] == 0 and n["D_NEG"] > 0):
        out.append("undecided boxes")
    if not (c["interior_inclusion"] is True and 0 <= Fraction(c["rho"]) < 1):
        out.append("contraction")
    if not (Fraction(c["max_HLL"]) < 0 and Fraction(c["max_HII"]) < 0 and Fraction(c["min_detH"]) > 0):
        out.append("Hessian")
    if not (Fraction(c["min_det_rem"]) > 0 and Fraction(c["max_D_ub_b"]) < 0):
        out.append("sign of a bound")
    if not (c["r_hess"] == c["r_comp"] == "0.0015" and c["annulus_area"] == "0"):
        out.append("box radius")
    ref = record[i]["cert"]
    if len(ref) != 1 or strip(ref[0]) != strip(c):
        out.append("differs from the record")
    return out


rows, bad_files, conflicts, rejected = {}, [], [], {}
for d in a.dirs:
    for f in sorted(glob.glob(os.path.join(d, "tile_*.json"))):
        try:
            with open(f) as fh:
                data = json.load(fh)
            for r in data["rows"]:
                i = r["tile"]
                if not (isinstance(i, int) and 0 <= i < 800):
                    raise ValueError("tile index")
                why = defects(i, r, data)
                if why:
                    rejected[i] = why
                if i in rows and rows[i]["generated"][0]["max_D_ub_b"] != r["generated"][0]["max_D_ub_b"]:
                    conflicts.append(i)
                rows[i] = r
        except (ValueError, KeyError, IndexError, TypeError):
            bad_files.append(os.path.basename(f))

missing = [i for i in range(800) if i not in rows]
failed = sorted(i for i, r in rows.items() if r.get("own_pass") is not True)
differing = sorted(i for i, r in rows.items() if r.get("record_match") is not True)
# tile i must be exactly [9/50 + i/20000, 9/50 + (i+1)/20000]
misplaced = sorted(i for i, r in rows.items()
                   if Fraction(r["v_lo_frac"]) != Fraction(9, 50) + Fraction(i, 20000)
                   or Fraction(r["v_hi_frac"]) != Fraction(9, 50) + Fraction(i + 1, 20000))
ok = not (missing or failed or differing or misplaced or conflicts or bad_files or rejected)
summary = dict(tiles_present=len(rows), missing=len(missing), first_missing=missing[:10], failed=failed,
               differing_from_record=differing, misplaced=misplaced, conflicting_duplicates=conflicts,
               unreadable_files=bad_files, rejected=rejected,
               cpu_hours=round(sum(r["elapsed_s"] for r in rows.values()) / 3600, 2),
               complete_and_identical=ok)
print(json.dumps(summary, indent=1))
if a.out:
    with open(a.out, "w") as fh:
        json.dump(summary, fh, indent=1)
sys.exit(0 if ok else 1)
