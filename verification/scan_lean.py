#!/usr/bin/env python3
"""Fail if sorry, admit, axiom or native_decide occurs outside comments in the Lean sources."""
import pathlib
import re
import sys


def strip_comments(src):
    out, i, depth, in_line = [], 0, 0, False
    while i < len(src):
        c, pair = src[i], src[i:i + 2]
        if in_line:
            if c == "\n":
                in_line = False
                out.append(c)
            i += 1
        elif pair == "/-":
            depth += 1
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            i += 2
        elif depth:
            if c == "\n":
                out.append(c)
            i += 1
        elif pair == "--":
            in_line = True
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


root = pathlib.Path(__file__).resolve().parent.parent / "proofs" / "lean"
files = sorted((root / "modules").glob("*.lean")) + sorted((root / "cited" / "standalone").glob("*.lean")) \
    + sorted((root / "cited" / "multifile").rglob("*.lean")) \
    + sorted((root / "v380_cores").glob("*Core.lean")) \
    + sorted((root / "v390_cores").glob("*Core.lean")) \
    + sorted((root / "v400_cores").glob("*Core.lean")) \
    + sorted(f for f in (root / "v410_cores").glob("*.lean") if f.name != "AxiomAudit.lean")
pat = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
hits = [(f, n, line.strip()) for f in files
        for n, line in enumerate(strip_comments(f.read_text(encoding="utf-8")).splitlines(), 1) if pat.search(line)]
print("Scanned %d Lean files; forbidden hits outside comments: %d" % (len(files), len(hits)))
for f, n, line in hits[:20]:
    print("  %s:%d: %s" % (f.relative_to(root.parent), n, line))
sys.exit(1 if hits or len(files) != 136 else 0)
