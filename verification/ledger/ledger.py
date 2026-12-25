#!/usr/bin/env python3
"""The verification ledger: what has been verified, when, by which AI, and with what verdict.

Look before you verify. An item that is verified and has not changed since is not verified again.

  ledger.py check ITEM [ITEM ...]     state of items; exit code 0 if none of them needs a reading by the rule (see the states below)
  ledger.py todo ITEM [ITEM ...]      only the items that still need a verification, one per line; where only a changed
                                      part needs reading, the place follows the name
  ledger.py list [--state STATE] [--text WORDS]
  ledger.py show ITEM                 every record of one item, in full
  ledger.py add RECORD.json           add one record or a list of records (- reads standard input)
  ledger.py fingerprint FILE [LABEL]  the fingerprint of a file, or of one statement in a TeX file with its proof
  ledger.py validate                  check the whole ledger
  ledger.py table                     rewrite TABLE.md

States: verified; 'passed, not tied to the public text' (as verified, but no record that counts
has the fingerprint of a public text or program, so a later change would not be noticed); changed (verified, but the text
or program is no longer the same); 'repaired, not read again' (the
change asked for is in the text, nobody has read it); withdrawn; open (the text is unchanged, or it is not known);
'not found in the published text' (the published sources were searched and have no
counterpart of what the finding is about; this does not say that it was once published and removed, which is
withdrawn); partial (not all was checked); repair and failed (a bad verdict that has not been followed up yet); none.
'repaired, wording only', 'not found in the published text' and 'passed, not tied to the public text' need no reading.
A record with the public fingerprint, made after a comparison of the texts, moves an item from this last state to verified.
The outcome 'not found in the published text' needs 'where' to say what was searched. 'not known' is for what was not searched.
A follow-up is the field 'after' {outcome, where, scope} of a record, or the same in after.json for older records.
The last record of each kind counts, so that a later check of one kind does not hide a finding of another.
The ledger only grows: a record is not edited, a later one is added. Only the standard library is used."""
import datetime, functools, hashlib, json, os, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
WORK = os.environ.get('FAMA_WORKING')   # the unpublished working repository, for targets marked repo: working
BOOK = HERE / 'ledger.jsonl'
KINDS = {'proof-read', 'own-derivation', 'program-run', 'lean', 'source-check', 'numbers', 'build'}
VERDICTS = {'pass', 'pass-with-changes', 'partial', 'fail'}
OUTCOMES = {'changed as asked, not read again': 'repaired, not read again', 'changed and read again': 'verified',
            'removed or withdrawn': 'withdrawn', 'still in the text unchanged': 'open',
            'nothing to change in the text': 'partial', 'not known': 'open',
            'not found in the published text': 'not found in the published text'}
NOWHERE = 'passed, not tied to the public text'
SCOPES = {'statement', 'proof', 'number', 'wording'}
RANK = ['open', 'failed', 'repair', 'changed', 'partial', 'repaired, not read again', 'repaired, wording only', 'not found in the published text', 'withdrawn', NOWHERE, 'verified']
NEED = ['item', 'title', 'kind', 'when', 'by', 'verdict', 'statements', 'version', 'targets', 'backfilled']


DONE = ('verified', 'withdrawn', 'repaired, wording only', 'not found in the published text', NOWHERE)


def records():
    rs = [json.loads(l) for l in BOOK.read_text(encoding='utf-8').splitlines() if l.strip()] if BOOK.exists() else []
    f = HERE / 'after.json'
    extra = json.loads(f.read_text(encoding='utf-8')) if f.exists() else {}
    for r in rs:
        if r['id'] in extra:
            r['after'] = extra[r['id']]  # a later follow-up, the record itself is not edited
    return rs


@functools.lru_cache(None)
def stages():
    """The two times when files were moved, v49.0 and v50.0, the older first: tables old -> new, and lines that only the move changed."""
    f = HERE / 'moved.json'
    m = json.loads(f.read_text(encoding='utf-8')) if f.exists() else {}
    return [m, m.get('v50.0', {})]


def places(path):
    """Every place where a file named in a record can be now: its own path and what the tables make of it. A path can be
    in use again for another file, so all are compared; a fingerprint fits only the right one."""
    out = [path]
    for m in stages():
        for p in list(out):
            q = m.get('files', {}).get(p) or next((b + p[len(a):] for a, b in m.get('folders', []) if p.startswith(a)), None)
            if q and q not in out:
                out.append(q)
    return out


def place(path):
    """Where a file named in a record is now. Old records keep the paths of their time."""
    return next((p for p in places(path) if (ROOT / p).is_file()), path)


def before_move(path, text, steps):
    """The text as it was before v50.0 moved it, or with two steps before v49.0: printed paths, input lines and title pages are put back, and nothing else."""
    for m in stages()[::-1][:steps]:
        for now, then in m.get('changed by the move alone', {}).get(path, []):
            text = text.replace(now, then)
        path = next((a for a, b in m.get('files', {}).items() if b == path), path)
    return text


def fingerprints(path, label=None, repo=None):
    """The fingerprints that a record may carry and still speak of the present text."""
    here = [path] if repo == 'working' else [p for p in places(path) if (ROOT / p).is_file()]
    touched = lambda p: any(p in m.get('changed by the move alone', {}) for m in stages()) or p in stages()[1].get('files', {}).values()
    return {fingerprint(p, label, repo, n) for p in here for n in ((0, 1, 2) if repo != 'working' and touched(p) else (0,))}


@functools.lru_cache(None)
def without_comments(p, now, steps):
    """The text of a file without its comments; kept, since many statements stand in one file."""
    s = p.read_text(encoding='utf-8', errors='replace')
    return re.sub(r'(?<!\\)%.*', '', before_move(now, s, steps) if steps else s)


@functools.lru_cache(None)
def fingerprint(path, label=None, repo=None, steps=0):
    """SHA-256 of a file, or of the statement with this label and the proof that follows it, spaces evened out."""
    now = path if repo == 'working' else place(path)
    p = (pathlib.Path(WORK) if repo == 'working' else ROOT) / now
    if not p.is_file():
        return None
    if not label:
        b = p.read_bytes()
        try:
            return hashlib.sha256(before_move(now, b.decode('utf-8'), steps).encode('utf-8') if steps else b).hexdigest()
        except UnicodeDecodeError:
            return hashlib.sha256(b).hexdigest()
    s = without_comments(p, now, steps)
    at = s.find('\\label{%s}' % label)
    if at < 0:
        return None
    # the innermost environment that holds the label
    stack = []
    for m in re.finditer(r'\\(begin|end)\{([A-Za-z*]+)\}', s):
        if m.group(1) == 'begin':
            stack.append((m.start(), m.group(2)))
        elif stack and stack[-1][1] == m.group(2):
            start, name = stack.pop()
            if start < at < m.start() and name not in ('equation', 'align', 'enumerate', 'itemize', 'gather', 'equation*', 'align*'):
                body, rest = s[start:m.end()], s[m.end():]
                q = re.match(r'(?:(?!\\begin\{(?!proof)|\\(?:sub)*section).){0,1500}?\\begin\{proof\}.*?\\end\{proof\}', rest, re.S)
                text = body + (q.group(0) if q else '')
                return hashlib.sha256(' '.join(text.split()).encode()).hexdigest()
    return None


def one_state(last):
    if last['verdict'] != 'pass':
        if last.get('after'):
            s = OUTCOMES.get(last['after'].get('outcome'), 'open')
            if s == 'repaired, not read again' and last['after'].get('scope') == 'wording':
                return 'repaired, wording only'
            return s
        return 'failed' if last['verdict'] == 'fail' else 'repair'
    for t in last['targets']:
        if t.get('repo') == 'working' and not WORK:
            continue   # cannot be compared from here
        a = (t['file'], t.get('label'), t.get('repo'))
        if t.get('sha256') and t['sha256'] not in fingerprints(*a):
            return 'changed'
    return 'verified'


def latest(rs):
    """The last record of each kind."""
    k = {}
    for r in sorted(rs, key=lambda r: datetime.datetime.fromisoformat(r['when'])):
        k[r['kind']] = r
    return list(k.values())


def in_public(r):
    """Whether a record has a fingerprint that fits a text or program published here as it is today."""
    return any(t.get('sha256') and t.get('repo') != 'working' and t['sha256'] in fingerprints(t['file'], t.get('label')) for t in r['targets'])


def state(rs):
    """State of one item: the worst among the last records of each kind. A record counts for what its own targets were.
    An item that would be verified, but has no public fingerprint in any of these records, is told apart."""
    if not rs:
        return 'none'
    last = latest(rs)
    s = min(map(one_state, last), key=RANK.index)
    return NOWHERE if s == 'verified' and not any(map(in_public, last)) else s


def grouped():
    g = {}
    for r in records():
        g.setdefault(r['item'], []).append(r)
    return g


def problems(rs):
    out, ids = [], set()
    for n, r in enumerate(rs, 1):
        w = r.get('id', 'line %d' % n)
        out += ['%s: no %s' % (w, k) for k in NEED if k not in r]
        if w in ids:
            out.append('%s: used twice' % w)
        ids.add(w)
        if r.get('kind') not in KINDS:
            out.append('%s: kind %s' % (w, r.get('kind')))
        if r.get('verdict') not in VERDICTS:
            out.append('%s: verdict %s' % (w, r.get('verdict')))
        if 'after' in r:
            a = r['after']
            if not isinstance(a, dict) or a.get('outcome') not in OUTCOMES or not a.get('where'):
                out.append('%s: after needs a known outcome and where' % w)
            elif a['outcome'] == 'changed as asked, not read again' and a.get('scope') not in SCOPES:
                out.append('%s: a change not read again needs a scope' % w)
            else:
                if r.get('verdict') == 'pass':
                    out.append('%s: after on a pass' % w)
                if a['outcome'] == 'nothing to change in the text' and r.get('verdict') != 'partial':
                    out.append('%s: only a partial verdict can have nothing to change' % w)
                if a['outcome'] == 'changed and read again' and not any(
                        x.get('item') == r.get('item') and x is not r and x.get('when', '') > r.get('when', '') for x in rs):
                    out.append('%s: read again, but there is no later record of the item' % w)
        if not r.get('statements'):
            out.append('%s: no statement of the verdict' % w)
        if not isinstance(r.get('by'), dict) or not r['by'].get('model'):
            out.append('%s: by whom (model) is missing; write "not recorded" if it is not known' % w)
        try:
            if not datetime.datetime.fromisoformat(r['when']).tzinfo:
                out.append('%s: the time has no zone' % w)
        except (KeyError, TypeError, ValueError):
            out.append('%s: time %s' % (w, r.get('when')))
        if re.search(r'/(Users|home)/|@[a-z]+\.[a-z]', json.dumps(r)):
            out.append('%s: a home path or an address' % w)
    return out


def table():
    g = grouped()
    rows = {}
    for item, rs in g.items():
        rows.setdefault(state(rs), []).append((item, max(rs, key=lambda r: r['when']), len(rs)))
    t = ['# What is verified', '', 'Made by `ledger.py table` from `ledger.jsonl`; do not edit. An item that is not here has no record.', '',
         '%d items, %d records.' % (len(g), sum(map(len, g.values()))), '',
         '| State | Items |', '|---|---:|'] + ['| %s | %d |' % (s, len(rows[s])) for s in RANK[::-1] if s in rows] + ['']
    for s, v in sorted(rows.items()):
        t += ['## ' + s, '', '| Item | What | Kind | Last verified | By | Verdict | Records |', '|---|---|---|---|---|---|---:|']
        for item, r, n in sorted(v, key=lambda x: x[0]):
            t.append('| `%s` | %s | %s | %s | %s | %s | %d |' % (item, r['title'].replace('|', '/'), r['kind'], r['when'][:16].replace('T', ' '), r['by']['model'], r['verdict'], n))
        t.append('')
    (HERE / 'TABLE.md').write_text('\n'.join(t), encoding='utf-8')


def main(a):
    if not a or a[0] in ('-h', '--help'):
        print(__doc__); return 0
    cmd, a = a[0], a[1:]
    if cmd in ('check', 'todo'):
        g, bad = grouped(), 0
        for i in a:
            s = state(g.get(i, []))
            bad += s not in DONE
            if cmd == 'todo':
                if s == 'repaired, not read again':
                    print('%s  (changed part only: %s)' % (i, '; '.join(r['after']['where'] for r in latest(g[i]) if r.get('after'))))
                elif s not in DONE:
                    print(i)
            else:
                r = max(g[i], key=lambda r: r['when']) if i in g else None
                print('%-9s %s%s' % (s, i, '  (%s, %s, %s)' % (r['when'][:16], r['by']['model'], r['kind']) if r else ''))
        return 1 if bad else 0
    if cmd == 'list':
        want = a[a.index('--state') + 1] if '--state' in a else None
        text = a[a.index('--text') + 1].lower() if '--text' in a else ''
        for i, rs in sorted(grouped().items()):
            s = state(rs)
            if (not want or s == want) and text in json.dumps(rs, ensure_ascii=False).lower():
                print('%-9s %s  %s' % (s, i, rs[-1]['title']))
        return 0
    if cmd == 'show':
        rs = grouped().get(a[0], [])
        print(json.dumps(rs, indent=1, ensure_ascii=False)); print('state:', state(rs)); return 0
    if cmd == 'fingerprint':
        print(fingerprint(*a) or 'not found'); return 0
    if cmd == 'add':
        new = json.loads(sys.stdin.read() if a[0] == '-' else pathlib.Path(a[0]).read_text(encoding='utf-8'))
        new, old = new if isinstance(new, list) else [new], records()
        n = max([int(r['id'][2:]) for r in old] or [0])
        for k, r in enumerate(new, 1):
            r['id'] = 'V-%05d' % (n + k)
            for t in r.get('targets', []):
                if t.pop('now', False):
                    t['sha256'] = fingerprint(t['file'], t.get('label'))
                    if not t['sha256']:
                        sys.exit('no such target: %s' % t)
        p = problems(old + new)
        if p:
            sys.exit('nothing added:\n' + '\n'.join(p))
        with BOOK.open('a', encoding='utf-8') as f:
            for r in new:
                f.write(json.dumps({'id': r['id'], **{k: v for k, v in r.items() if k != 'id'}}, ensure_ascii=False) + '\n')
        table(); print('added', len(new)); return 0
    if cmd == 'validate':
        p = problems(records())
        print('\n'.join(p) or 'ledger: %d records, %d items, all well formed' % (len(records()), len(grouped()))); return bool(p)
    if cmd == 'table':
        table(); return 0
    print(__doc__); return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
