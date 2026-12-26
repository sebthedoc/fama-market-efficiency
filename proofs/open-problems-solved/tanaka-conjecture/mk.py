"""Writes a Makefile that compiles TSU/*.lean and TSUM/*.lean in the order of their imports."""
import glob, re
fs = [f[:-5] for f in sorted(glob.glob('TSU/*.lean') + glob.glob('TSUM/*.lean'))]
print('all: ' + ' '.join(f'out/{b}.done' for b in fs))
for b in fs:
    deps = re.findall(r'^import (TSUM?\.\w+)', open(b + '.lean').read(), re.M)
    print(f'out/{b}.done: {b}.lean ' + ' '.join('out/' + d.replace('.', '/') + '.done' for d in deps))
    print(f'\t@$$LEANBIN -M 7000 -o out/{b}.olean {b}.lean > out/{b}.log 2>&1 || {{ echo "{b} FAILED"; cat out/{b}.log; exit 1; }}')
    print(f'\t@echo "{b} ok, sorry warnings: $$(grep -c sorry out/{b}.log)"; touch $@')
