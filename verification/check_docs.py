#!/usr/bin/env python3
"""Check docs/*.html relative links and scan public files for local home-directory paths."""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
docs = root / "docs"
htmls = sorted(docs.glob("*.html"))
if not htmls:
    sys.exit("No HTML files found in docs/")

broken = []
for page in htmls:
    for m in re.finditer(r'(?:href|src)="([^"]+)"', page.read_text(encoding="utf-8")):
        url = m.group(1)
        if url.startswith(("http://", "https://", "mailto:", "#", "data:", "javascript:")):
            continue
        target = url.split("#", 1)[0].split("?", 1)[0]
        if target and not (page.parent / target).exists():
            broken.append((page.name, url))

names = ["docs", "README.md", "CITATION.cff", ".zenodo.json", "llms.txt", "Makefile",
         "MANIFEST_V400_PUBLIC.json", "claims_v400.json", "LEAN_PROSE_BRIDGE.md", "reviews", "monograph/src", "verification", "lean/v390_cores", "lean/v400_cores"]
needle = "/" + "Users" + "/"
leaks = []
for name in names:
    r = root / name
    for p in [r] if r.is_file() else sorted(r.rglob("*")):
        if not p.is_file() or p.suffix.lower() in {".pdf", ".png", ".jpg", ".jpeg", ".gif", ".zip"}:
            continue
        for i, line in enumerate(p.read_text(encoding="utf-8", errors="ignore").splitlines(), 1):
            if needle in line:
                leaks.append((str(p.relative_to(root)), i))

print("Checked %d HTML files in docs; broken relative links: %d" % (len(htmls), len(broken)))
for page, link in broken:
    print("  %s: %s" % (page, link))
print("Local home-directory path leaks: %d" % len(leaks))
for path, line in leaks[:20]:
    print("  %s:%d" % (path, line))
sys.exit(1 if (broken or leaks) else 0)
