#!/usr/bin/env python3
"""The quick checks of an edition, run together, before it is published.

  python3 -B verification/check_release.py                        compare with the newest edition (the newest tag v*)
  python3 -B verification/check_release.py --before v51.2         compare with this edition or commit
  python3 -B verification/check_release.py --edition v52.0        also test what must name the new edition
  python3 -B verification/check_release.py --gone PATH ...        these files were taken out on purpose
  python3 -B verification/check_release.py --renew-checksums      no check: write the fingerprints in SHA256SUMS anew

It works on a copy of what is staged or committed in this clone (git add first) and changes nothing in it,
unless it is asked to renew the checksums. It needs the packages of
verification/requirements.txt, git with the tags, and pdftotext for the title pages. The Lean build and the long certificates are not
in it. A pass says that the package is whole. It says nothing on whether a result is true. The steps that people and
sessions do are in releases/HOW_TO_RELEASE.md."""
import argparse, concurrent.futures, json, os, pathlib, re, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PY = [sys.executable, '-B']
HOME = re.compile('/' + r'Users/[a-z]|/' + r'home/[a-z]')
MAIL = re.compile(r'[\w.+-]+@[a-z0-9-]+(?:\.[a-z0-9-]+)*\.[a-z]{2,}')
OWN = 'the-price-of-being-right/'


class Fault(Exception):
    pass


def git(*a):
    return subprocess.run(['git', *a], cwd=ROOT, capture_output=True, text=True, errors='replace', check=True).stdout


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, errors='replace')
    if r.returncode:
        raise Fault((r.stdout + r.stderr)[-1500:])
    return r.stdout


def last(text, n=1):
    return '\n'.join(text.strip().split('\n')[-n:])


def make(target):
    return lambda c: last(run(['make', target, 'PYTHON=' + ' '.join(PY)], c.new))


def checksums(c):
    import hashlib
    lines = [l.split('  ', 1) for l in (c.new / 'SHA256SUMS').read_text().splitlines()]
    bad = [f for h, f in lines if not (c.new / f).is_file() or hashlib.sha256((c.new / f).read_bytes()).hexdigest() != h]
    if bad:
        raise Fault('missing or changed: ' + ', '.join(bad[:20]))
    return '%d files right; %d files of the package have no line in SHA256SUMS' % (len(lines), len(c.files - {f for _, f in lines}))


def renew():
    import hashlib
    p, out, n = ROOT / 'SHA256SUMS', [], 0
    for l in p.read_text().splitlines():
        h, f = l.split('  ', 1)
        if not (ROOT / f).is_file():
            print('line taken out, the file is gone: ' + f)
            continue
        now = hashlib.sha256((ROOT / f).read_bytes()).hexdigest()
        n += now != h
        out.append(now + '  ' + f)
    p.write_text('\n'.join(out) + '\n')
    print('%d fingerprints renewed of %d. A new file gets its line by: shasum -a 256 FILE >> SHA256SUMS' % (n, len(out)))


def ledger(c):
    return last(run(PY + ['verification/ledger/ledger.py', 'validate'], c.new))


def states(c):
    a, b = (set(run(PY + ['verification/ledger/ledger.py', 'list'], t).split('\n')) for t in (c.old, c.new))
    new = sorted(b - a)
    return '%d items are new or stand otherwise than before; look whether one has to be read again%s' % (len(new), ''.join('\n  ' + x[:160] for x in new))


def expected(c):
    n = 0
    for folder in ('monograph/introduction/background/how-wrong-can-a-price-be', 'proofs/from-the-works/how-wrong-can-a-price-be-appendices'):
        for want in sorted((c.new / folder / 'expected').glob('check_*.out')):
            if run(PY + [want.stem + '.py'], c.new / folder) != want.read_text():
                raise Fault('another output than the stored one: %s/%s.py' % (folder, want.stem))
            n += 1
    if not n:
        raise Fault('no stored output found')
    return '%d programs print what is stored' % n


def registers(c):
    t = c.copy('registers')
    w = t / 'monograph/introduction/background/how-wrong-can-a-price-be'
    if run(PY + ['make_claims.py', '.'], w) != (t / 'releases/claims/claims_how_wrong.json').read_text():
        raise Fault('releases/claims/claims_how_wrong.json is not what its program makes')
    f = t / 'releases/claims/claims_works.json'
    before = f.read_bytes()
    run(PY + ['releases/claims/make_work_claims.py'], t)
    if f.read_bytes() != before:
        raise Fault('releases/claims/claims_works.json is not what its program makes')
    return 'both registers come out the same'


def workflow(c):
    """the programs written inside the workflow of GitHub, and the paths that it names"""
    s = (c.new / '.github/workflows/verify.yml').read_text()
    blocks = re.findall(r"python3 -B - <<'EOF'\n(.*?)\n\s*EOF", s, re.S)
    if not blocks:
        raise Fault('no program found in the workflow')
    for b in blocks:
        ind = len(re.match(r' *', b)[0])
        run(PY + ['-c', '\n'.join(l[ind:] for l in b.split('\n'))], c.new)
    names = set(re.findall(r'working-directory: (\S+)', s)) | {x for x in re.findall(r'(?:proofs|verification)/[\w./-]+', s) if '.lake' not in x}
    gone = sorted(x for x in names if not (c.new / x.rstrip('/.')).exists())
    if gone:
        raise Fault('named in the workflow and not there: ' + ', '.join(gone))
    return '%d programs pass, %d paths are there' % (len(blocks), len(names))


def files(c):
    gone, new = sorted(c.before_files - c.files), sorted(c.files - c.before_files)
    surprise = [f for f in gone if f not in c.gone]
    if surprise:
        raise Fault('files that the edition before had and this one has not (name them with --gone if this is meant): ' + ', '.join(surprise))
    return '%d gone on purpose, %d new; look through the new ones%s' % (len(gone), len(new), ''.join('\n  ' + f for f in new))


def assets(c):
    a, b = ((t / 'releases/release-assets.txt').read_text().split() for t in (c.old, c.new))
    missing = [f for f in b if not (c.new / f).is_file()]
    lost = sorted({f.split('/')[-1] for f in a} - {f.split('/')[-1] for f in b} - {f.split('/')[-1] for f in c.gone})
    if missing or lost:
        raise Fault('not there: %s; attached before and not now: %s' % (missing, lost))
    return '%d files to attach, all there' % len(b)


def edition(c):
    v = c.edition
    if not v:
        return 'SKIPPED: no --edition given'
    title = (c.new / 'releases/RELEASE_TITLE.txt').read_text()
    wrong = [] if re.search(r'\b%s\b' % re.escape(v), title) else ['releases/RELEASE_TITLE.txt']
    if not (c.new / ('releases/RELEASE_NOTES_%s.md' % v)).is_file():
        wrong.append('no release note')
    if not re.search(r'(?m)^## %s\b' % re.escape(v), (c.new / 'releases/CHANGELOG.md').read_text()):
        wrong.append('no entry in the change log')
    if not shutil.which('pdftotext'):
        raise Fault('pdftotext is needed to read the title pages')
    n = same = 0
    for f in (c.new / 'releases/release-assets.txt').read_text().split():
        if f.startswith('proofs/parts') or 'one-book' in f:   # the book of proofs keeps the number of its own last edition
            continue
        text = run(['pdftotext', '-l', '2', '-layout', f, '-'], c.new)
        if (c.old / f).is_file() and (c.old / f).read_bytes() == (c.new / f).read_bytes() and 'Draft of' not in text:   # an unchanged file keeps the edition in which it was built
            same += 1
            continue
        n += 1
        if not re.search(r'(?i)edition\s+%s\b' % re.escape(v), text) or 'Draft of' in text:
            wrong.append('title page of ' + f)
    if wrong:
        raise Fault('does not name %s, or is a draft: %s' % (v, '; '.join(wrong)))
    return 'title, note and change log name %s, and so do the title pages of %d new or changed files; %d files are unchanged' % (v, n, same)


def addresses(c):
    """addresses of this repository on the pages and in the texts must lead to something"""
    bad = []
    for f in sorted(c.files):
        p = c.new / f
        if p.suffix not in ('.md', '.html', '.tex', '.txt') or f.startswith(('releases/evaluations', 'releases/old-pages')) or 'RELEASE_NOTES' in f:
            continue
        for m in re.finditer(OWN + r'(?:blob|tree)/main/([\w./-]+)', p.read_text(errors='replace')):
            if not (c.new / m[1].rstrip('/.')).exists():
                bad.append('%s: %s' % (f, m[1]))
    if bad:
        raise Fault('\n'.join(bad[:30]))
    return 'all lead to something'


def new_lines(c):
    """what must not come in with a new line: a private folder, a dash that the texts do not use; addresses of mail are shown"""
    diff = git('diff', '--cached', '-M', '--unified=0', c.before, '--', '.', ':!*.pdf')
    f, bad, mail = '', [], set()
    for l in diff.split('\n'):
        if l.startswith('+++ '):
            f = l[6:]
        elif l.startswith('+'):
            if HOME.search(l):
                bad.append('private folder in ' + f)
            if '\u2014' in l and f.endswith(('.md', '.html', '.txt')):
                bad.append('em dash in ' + f)
            mail |= {'%s in %s' % (m, f) for m in MAIL.findall(l)}
    if bad:
        raise Fault('; '.join(sorted(set(bad))[:30]))
    return 'no private folder and no em dash; mail addresses to look at: %s' % (', '.join(sorted(mail)) or 'none')


CHECKS = [('verify-fast', make('verify-fast')), ('verify-docs', make('verify-docs')), ('verify-lean-scan', make('verify-lean-scan')),
          ('checksums', checksums), ('ledger', ledger), ('ledger items', states), ('stored outputs', expected), ('registers', registers),
          ('workflow', workflow), ('files', files), ('files to attach', assets), ('edition', edition), ('addresses', addresses),
          ('new lines', new_lines)]


class Case:
    def __init__(self, a, tmp):
        self.before = a.before or git('describe', '--tags', '--abbrev=0', '--match', 'v*').strip()
        self.edition, self.gone, self.tmp = a.edition, set(a.gone), tmp
        self.files = set(git('ls-files').split('\n')) - {''}
        self.before_files = set(git('ls-tree', '-r', '--name-only', self.before).split('\n')) - {''}
        self.new, self.old = self.copy('new'), tmp / 'old'
        self.old.mkdir()
        tar = tmp / 'old.tar'
        git('archive', '-o', str(tar), self.before)
        subprocess.run(['tar', '-xf', str(tar), '-C', str(self.old)], check=True)

    def copy(self, name):
        git('checkout-index', '-a', '--prefix=%s/' % (self.tmp / name))
        return self.tmp / name


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--before'); p.add_argument('--edition'); p.add_argument('--gone', nargs='*', default=[])
    p.add_argument('--renew-checksums', action='store_true')
    a = p.parse_args()
    if a.renew_checksums:
        return renew()
    if git('diff', '--name-only').strip():
        print('NOTE: this clone has changes that are not staged; they are not tested')
    failed = []
    with tempfile.TemporaryDirectory() as d:
        c = Case(a, pathlib.Path(d).resolve())
        print('compared with %s' % c.before)

        def one(check):
            try:
                return True, check[1](c)
            except Exception as e:
                return False, '%s: %s' % (type(e).__name__, e)
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 4) as pool:
            for (name, _), (ok, text) in zip(CHECKS, pool.map(one, CHECKS)):
                print('%-6s %s: %s' % ('ok' if ok else 'FAILED', name, text))
                failed += [] if ok else [name]
    print('ALL PASS' if not failed else 'FAILED: ' + ', '.join(failed))
    return bool(failed)


if __name__ == '__main__':
    sys.exit(main())
