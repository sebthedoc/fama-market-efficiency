#!/usr/bin/env python3
"""The open problems in proofs/open-problems-solved/, one folder for each, and their Lean files.

  python3 -B verification/check_open_problems.py                quick: the files are there, no forbidden word outside comments
  python3 -B verification/check_open_problems.py --lean [DIR]   also runs Lean on each Main.lean and reads the axioms behind the
                                                                named theorems. DIR is a Lean project with Mathlib already
                                                                fetched; without it proofs/lean/ is used

problems.json names the folders and, for each, the theorems that answer the question. Lean is asked for the axioms of just these
theorems at the end of a copy of the file, so the answer does not rest on what the file prints. Allowed are propext,
Classical.choice and Quot.sound. Whether the formal statement says what the authors asked is not checked here: a reader has to
compare the two, and the page of each problem sets them side by side."""
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
HOME = ROOT / 'proofs/open-problems-solved'
FORBIDDEN = re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler|skipKernelTC|implemented_by|extern'
                       r'|unsafe|opaque)\b')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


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


def quick(p):
    d, bad = HOME / p['name'], []
    for f in ('README.md', 'Main.lean', 'main.tex', p['name'] + '.pdf'):
        if not (d / f).is_file():
            bad.append('%s: %s is missing' % (p['name'], f))
    if bad:
        return bad
    if not p['theorems']:
        bad.append('%s: no theorem is named' % p['name'])
    text = strip_comments((d / 'Main.lean').read_text(encoding='utf-8'))
    for n, line in enumerate(text.splitlines(), 1):
        if FORBIDDEN.search(line):
            bad.append('%s/Main.lean:%d: %s' % (p['name'], n, line.strip()))
    return bad


def lean(p, project):
    source = (HOME / p['name'] / 'Main.lean').read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory() as t:
        f = pathlib.Path(t) / 'Main.lean'
        f.write_text(source + '\n' + ''.join('\n#print axioms %s' % x for x in p['theorems']) + '\n', encoding='utf-8')
        r = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=project, capture_output=True, text=True)
    out, bad = r.stdout + r.stderr, []
    if r.returncode:
        return ['%s: Lean stops with an error\n%s' % (p['name'], out[-3000:])]
    if 'declaration uses' in out:
        bad.append('%s: Lean warns of an unfinished proof' % p['name'])
    for x in p['theorems']:
        name = re.escape("'%s'" % x)
        found = re.findall(name + r' depends on axioms:\s*\[([^\]]*)\]', out)
        none = re.findall(name + r' does not depend on any axioms', out)
        used = {a.strip() for q in found for a in q.split(',') if a.strip()}
        if not found and not none:
            bad.append('%s: no answer for %s' % (p['name'], x))
        elif used - ALLOWED:
            bad.append('%s: %s rests on %s' % (p['name'], x, ', '.join(sorted(used - ALLOWED))))
        else:
            print('  %s: %s, axioms: %s' % (p['name'], x, ', '.join(sorted(used)) or 'none'))
    return bad


def main():
    problems = json.loads((HOME / 'problems.json').read_text(encoding='utf-8'))
    names = [p['name'] for p in problems]
    bad = [] if len(set(names)) == len(names) else ['a name stands twice in problems.json']
    bad += ['%s is not in problems.json' % d.name for d in sorted(HOME.iterdir()) if d.is_dir() and d.name not in names]
    for p in problems:
        bad += quick(p)
    print('Open problems: %d; faults: %d' % (len(problems), len(bad)))
    if '--lean' in sys.argv and not bad:
        i = sys.argv.index('--lean') + 1
        project = pathlib.Path(sys.argv[i]).resolve() if i < len(sys.argv) else ROOT / 'proofs/lean'
        if not shutil.which('lake'):
            sys.exit('lake is not installed: see https://github.com/leanprover/elan')
        if not (project / '.lake/packages/mathlib').exists():
            sys.exit('Mathlib is not there yet: run "lake exe cache get" in proofs/lean/')
        for p in problems:
            bad += lean(p, project)
        print('Lean: %s' % ('faults found' if bad else 'all right'))
    for b in bad:
        print('  ' + b)
    return bool(bad)


if __name__ == '__main__':
    sys.exit(main())
