#!/bin/sh
# run_tile.sh OUTDIR PYTHON TILE: one tile of Certificate 8.25, called by `make verify-cert525-full`.
# A tile that already has its output file is skipped. PYTHON may carry options, as in "python3 -B".
f="$1/tile_$(printf %03d "$3").json"
test -f "$f" || { $2 verification/generators/cert5_25/repro_g3_tile_sample.py --tiles "$3" --workers 1 \
    --record verification/g3_800_canonical_tiles.jsonl --out "$f.tmp" >"$f.log" 2>&1 && mv "$f.tmp" "$f"; }
