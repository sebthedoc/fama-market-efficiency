#!/usr/bin/env python3
"""Our results held against published studies: one home for the facts, three places where they are shown.

  python3 evidence.py freeze CHAPTER   fingerprint and time of CHAPTER/PREDICTIONS.md into FROZEN.tsv (once)
  python3 evidence.py check            every CHAPTER/evidence.json is whole and keeps the rules
  python3 evidence.py write            CHAPTER/table.tex, CHAPTER/page.md, EVIDENCE.md, counts.json
  python3 evidence.py verify           like write, but only says whether the written files are up to date
  (check, write and verify with a CHAPTER look at that one only and leave the files for the whole alone)
  python3 evidence.py sources --from DIR  into every CHAPTER/evidence.bib the entries of DIR/CHAPTER/sources.bib for studies that
                                   no other list of sources of the chapter has, so that verify finds every study
  python3 evidence.py handover CHAPTER fingerprints of what the owner of the chapter gets, into CHAPTER/HANDOVER.sha256

CHAPTER/changes.json lists the verdicts that the second reading changed: first, now, the condition that decided. An empty list
says that a second reading changed none; no file says that there was none yet. write shows the list at the end of CHAPTER/READING.md.

If CHAPTER/README.md has the heading "## What the evidence says", the part up to the next heading of the same rank is made
there, and there is no page.md: the same words are kept once.

In a chapter where the owner has entered the table as sections/N-evidence-table.tex, that file is written and compared.

The directory with the chapters is the one of this file, or the one given with --root DIR. FROZEN.tsv stands beside this file,
and --frozen FILE names another one.
Nobody edits table.tex, page.md, EVIDENCE.md or counts.json by hand. It needs only Python.
"""
import argparse, datetime, hashlib, json, pathlib, re, sys

VERDICTS = ('speaks against', 'mixed', 'cannot tell', 'supports')          # in this order everywhere: the unwelcome first
WHOLE = VERDICTS + ('no study found', 'nothing to see')
SHOWN = {'speaks against': 'speaks against', 'mixed': 'mixed', 'cannot tell': 'cannot tell', 'supports': 'in line with it',
         'no study found': 'no study found', 'nothing to see': 'cannot be observed'}
READ = ('full', 'part', 'abstract')
SAME = {'greenwood2014': 'greenwoodshleifer2014', 'nagel2023': 'nagelxu2023', 'dahlquist2024': 'dahlquistibert2024',
        'bao2020': 'baohennequinhommesmassaro2020', 'dufwenberg2005': 'dufwenberglindqvistmoore2005', 'stoeckl2014': 'stockl2014',
        'enke2023': 'enkegraeberoprea2023', 'akey2022hacked': 'akey2022'}   # one work, two keys in two chapters: counted once
YES = ('yes', 'partly', 'no')
KNOWN = ('yes', 'no', 'not known')
HEADING = '## What the evidence says'
GROUNDS = {'conditions': 'a condition written down beforehand was not met', 'page': 'the study says something else than we had written',
           'test': 'the test cannot tell what we had read out of it'}
LIST = '<!-- first and new verdicts, made by evidence.py from changes.json -->'
ALL = 13   # Chapters 2 to 14; Chapter 1 has no results
OPPONENT = ('An AI of another make then went through the verdicts that had become kinder to us in Chapters 3 to 8 and 10 to 12. It found none undeserved, '
            'and one verdict elsewhere that was too kind, which was corrected. This is no confirmation: a further reader, who opened the pages again, put back three '
            'of the changes that it had accepted, two in Chapter 8 and one in Chapter 12. '
            'Later one of our own judges wanted to make two more verdicts kinder, in Chapter 7 on free entry. The AI of another make found that undeserved, and they were left as they were.')
END = '<!-- end of the list made by evidence.py -->'
ROWS, MORE, LONG = 14, 2, []   # MORE: rows for the other side in a chapter on accounts of others that is full of rows against them; a table in the text has at most so many studies; the page for the whole has them all
HANDED = ('evidence.json', 'PREDICTIONS.md', 'section.tex', 'table.tex', 'sources.bib')
WARNING = ('A count of verdicts is no measure of truth. It depends on which studies we found, and one good study can weigh more than '
           'ten. Nothing here says that the theory is confirmed.')


def fail(where, what):
    sys.exit('%s: %s' % (where, what))


def need(d, fields, where):
    for f in fields:
        if f not in d or d[f] in ('', None):
            fail(where, 'the field "%s" is missing or empty' % f)


def one_of(d, field, allowed, where):
    if d[field] not in allowed:
        fail(where, '"%s" is "%s"; allowed: %s' % (field, d[field], ', '.join(allowed)))


HERE = pathlib.Path(__file__).resolve().parent
FROZEN = HERE / 'FROZEN.tsv'
MONTHS = 'January February March April May June July August September October November December'.split()


def day(iso):
    y, m, d = iso[:10].split('-')
    return '%d %s %s' % (int(d), MONTHS[int(m) - 1], y)


def moment(iso):
    t = datetime.datetime.fromisoformat(iso).astimezone(datetime.timezone.utc)
    return '%s, %s UTC' % (day(t.date().isoformat()), t.strftime('%H:%M:%S'))


def plain(d, fields, where):
    """Text that both LaTeX and the web page can show; *italics* only in pairs."""
    for f in fields:
        t = d.get(f) or ''
        if re.search(r'[|`\[\]$\\{}<>]', t) or t.count('*') % 2:
            fail(where, 'the field "%s" has one of | ` [ ] $ \\ { } < > or an unpaired *' % f)


def frozen():
    p = FROZEN
    return {l.split('\t')[0]: l.split('\t')[1:] for l in p.read_text().splitlines()[1:]} if p.exists() else {}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def freeze(root, chapter):
    p, table = root / chapter / 'PREDICTIONS.md', FROZEN
    if chapter in frozen():
        fail(chapter, 'its predictions are frozen already')
    if not table.exists():
        table.write_text('chapter\tsha256\tfrozen\n')
    now = datetime.datetime.now().astimezone().isoformat(timespec='seconds')
    with table.open('a') as f:
        f.write('%s\t%s\t%s\n' % (chapter, sha(p), now))
    print('frozen: %s, %s' % (chapter, now))


def changes(folder, c):
    p = folder / 'changes.json'
    if not p.exists():
        return None
    out, seen = json.loads(p.read_text()), set()
    for x in out:
        w = '%s, changes.json, %s %s' % (folder.name, x.get('result'), x.get('study') or 'whole')
        need(x, ('result', 'first', 'now', 'ground', 'condition', 'where'), w)
        plain(x, ('condition', 'where'), w)
        one_of(x, 'ground', tuple(GROUNDS), w)
        r = [r for r in c['results'] if r['id'] == x['result']]
        them = [s for s in r[0]['studies'] if s['key'] == x['study']] if r and x.get('study') else r
        if len(them) != 1 or (x['result'], x.get('study')) in seen:
            fail(w, 'is not one line of evidence.json, or stands twice')
        seen.add((x['result'], x.get('study')))
        order = VERDICTS if x.get('study') else WHOLE
        one_of(x, 'first', order, w)
        if x['now'] != them[0]['verdict'] or x['now'] == x['first']:
            fail(w, 'evidence.json says "%s"; "now" must be the same and "first" another' % them[0]['verdict'])
    return out


def way(x):
    """Kinder to the result, less kind, or neither (a verdict without studies has no place in the order)."""
    if x['first'] not in VERDICTS or x['now'] not in VERDICTS:
        return 'neither'
    return 'kinder' if VERDICTS.index(x['now']) > VERDICTS.index(x['first']) else 'less kind'


def changed(chapters, them):
    cs = [(c, {r['id']: r for r in c['results'] if foreign(c, r) == them}) for c in chapters if c['changes'] is not None]
    cs = [(c, rs) for c, rs in cs if rs]
    xs = [x for c, rs in cs for x in c['changes'] if x['result'] in rs]
    ways = lambda xs: {k: n for k in ('kinder', 'less kind', 'neither') for n in [sum(way(x) == k for x in xs)] if n}
    return {'chapters': len(cs), 'verdicts': sum(1 + len(r['studies']) for c, rs in cs for r in rs.values()), 'changed': len(xs),
            'whole_results': sum(not x.get('study') for x in xs), 'by_direction': ways(xs), 'whole_by_direction': ways([x for x in xs if not x.get('study')]),
            'by_ground': {k: n for k in GROUNDS for n in [sum(x['ground'] == k for x in xs)] if n}}


def listed(ns):
    ns = [str(n) for n in ns]
    return ns[0] if len(ns) == 1 else ', '.join(ns[:-1]) + ' and ' + ns[-1]


def changed_md(chapters):
    out = []
    for them, whom in ((False, 'us'), (True, 'the account')):
        n = changed(chapters, them)
        if n['chapters']:
            k = n['by_direction']
            out += ['%s the second reading and the looks that followed it changed %d of %d verdicts: %d to one that is kinder to %s, %d to one that is less kind%s.' % (
                'On accounts of others' if them else 'On our own results', n['changed'], n['verdicts'], k.get('kinder', 0), whom, k.get('less kind', 0),
                (', %d to one that is neither' % k['neither'] if 'neither' in k else '') + (
                    ' (on whole results: %s)' % ', '.join('%d %s' % (m, w) for w, m in n['whole_by_direction'].items()) if n['whole_by_direction'] else '')
                )
                + (' The reasons: %s.' % '; '.join('%s (%d)' % (GROUNDS[g], m) for g, m in n['by_ground'].items()) if n['by_ground'] else '')]
    late = [str(c['chapter']) for c in chapters if c['changes'] is None and any(r['studies'] for r in c['results'])]
    if {8, 10} <= {c['chapter'] for c in chapters}:
        out += [OPPONENT]
    if late:
        out += ['Not counted here, since the list of their second reading is not made yet: Chapter%s %s.' % ('s' if len(late) > 1 else '', ', '.join(late))]
    return ' '.join(out)


def reading_md(c):
    out = [LIST, '## First verdict, new verdict and what decided', '', 'Made by the program from changes.json; "kinder" and "less kind" are meant towards the result or account.', '',
           '| Result | Study | First verdict | New verdict | Direction | Condition that decided | Where |', '|---|---|---|---|---|---|---|']
    out += ['| %s | %s | %s | %s | %s | %s: %s | %s |' % (x['result'], x.get('study') or 'the whole', SHOWN[x['first']], SHOWN[x['now']], way(x),
                                                       GROUNDS[x['ground']], x['condition'], x['where']) for x in c['changes']]
    return '\n'.join((out if c['changes'] else out[:2] + ['', 'The second reading changed no verdict.']) + ['', END])


def load(root, only=None):
    chapters, ice = [], frozen()
    for p in root.glob((only or '*') + '/evidence.json'):
        name = p.parent.name
        c = json.loads(p.read_text())
        need(c, ('chapter', 'title', 'searched_until', 'lead', 'results'), name)
        bad = re.search('[\u2014\u2015]', p.read_text())
        if bad:
            fail(name, 'an em dash in evidence.json')
        prediction = p.parent / 'PREDICTIONS.md'
        if prediction.exists():   # in the public tree too, so that everybody can compare the fingerprint
            if name not in ice:
                fail(name, 'the predictions are not frozen')
            if sha(prediction) != ice[name][0]:
                fail(name, 'PREDICTIONS.md has changed since it was frozen')
        else:
            fail(name, 'PREDICTIONS.md is missing')
        c['folder'], c['frozen'], c['searched'] = name, moment(ice[name][1]), day(c['searched_until'])
        plain(c, ('title', 'lead'), name)
        page = p.parent / 'README.md'   # the page of the chapter gives its title, where there is one
        title = re.match(r'# %d\. (.+)' % c['chapter'], page.read_text()) if page.exists() else None
        c['title'] = title.group(1).strip() if title else c['title']
        ids = set()
        for r in c['results']:
            w = '%s, result %s' % (name, r.get('id'))
            need(r, ('id', 'name', 'sentence', 'place', 'conditions', 'predicts', 'would_refute', 'verdict', 'verdict_text'), w)
            r.setdefault('rivals', [])
            plain(r, ('name', 'sentence', 'place', 'conditions', 'predicts', 'would_refute', 'verdict_text', 'verdict_short'), w)
            if len(r.get('verdict_short', '').split()) > 45:
                fail(w, 'verdict_short has more than 45 words')
            for x in r['rivals']:
                need(x, ('name', 'expects'), w), plain(x, ('name', 'expects'), w)
            if r['id'] in ids:
                fail(w, 'the name is used twice')
            ids.add(r['id'])
            one_of(r, 'verdict', WHOLE, w)
            r.setdefault('studies', [])
            if (r['verdict'] in ('no study found', 'nothing to see')) != (not r['studies']):
                fail(w, 'the verdict of the whole and the list of studies do not fit together')
            names = [x['name'] for x in r['rivals']]
            for s in r['studies']:
                v = '%s, %s' % (w, s.get('key'))
                need(s, ('key', 'cite', 'sample', 'finding', 'where', 'read', 'meets_conditions', 'verdict', 'why', 'known_before', 'open_address'), v)
                one_of(s, 'verdict', VERDICTS, v), one_of(s, 'read', READ, v), one_of(s, 'meets_conditions', YES, v), one_of(s, 'known_before', KNOWN, v)
                plain(s, ('cite', 'sample', 'finding', 'where', 'why'), v)
                if not re.fullmatch(r'https://[^\s()]+', s['open_address']):
                    fail(v, 'open_address must begin with https:// and have no round brackets (write %28 and %29)')
                apart = s.get('separates_from', [])
                if set(apart) - set(names):
                    fail(v, 'separates_from names a rival that the result does not list')
                if s['verdict'] == 'supports' and not apart:
                    fail(v, '"supports" needs a rival that led one to expect something else (separates_from)')
            if r['verdict'] == 'supports' and not any(s['verdict'] == 'supports' for s in r['studies']):
                fail(w, 'the whole is "supports" and no study is')
            if any(s['verdict'] == 'speaks against' for s in r['studies']) and r['verdict'] == 'supports':
                fail(w, 'a study speaks against it, so the whole is at most "mixed"')
            if any(s['verdict'] == 'speaks against' and not s.get('in_table', True) for s in r['studies']):
                fail(w, 'a study that speaks against the result is left out of the table')
            r['studies'].sort(key=lambda s: VERDICTS.index(s['verdict']))
        c['changes'] = changes(p.parent, c)
        shown = sum(s.get('in_table', True) for r in c['results'] for s in r['studies'])
        rows = ROWS + (MORE if others(c) else 0)
        if shown > rows and not all(s['verdict'] == 'speaks against' for r in c['results'] for s in r['studies'] if s.get('in_table', True)):
            LONG.append('%s: %d rows in the table, at most %d (in_table: false for the others)' % (name, shown, rows))
        chapters.append(c)
    return sorted(chapters, key=lambda c: c['chapter'])


def count(items, order):
    n = {v: sum(x['verdict'] == v for x in items) for v in order}
    return {v: k for v, k in n.items() if k}


def words(n):
    return ', '.join('%s %d' % (SHOWN[v], k) for v, k in n.items()) or 'none'


def tex(s):
    s = re.sub(r'([&%#_$])', r'\\\1', s)
    s = re.sub(r'(\d)-(\d)', r'\1--\2', s)
    return re.sub(r'\*([^*]+)\*', r'\\emph{\1}', s)


def others(c):
    """True for a chapter that orders accounts of others and judges no result of ours ("accounts_of_others": true)."""
    return c.get('accounts_of_others', False)


def foreign(c, r):
    """The same for one result: its own mark goes before that of the chapter."""
    return r.get('accounts_of_others', others(c))


def table_of_others(c):
    judged = [foreign(c, r) for r in c['results'] if r['studies']]
    return others(c) or bool(judged) and all(judged)


def section(r):
    return 'Sections' if ' and ' in r['place'] or ',' in r['place'] else 'Section'


def table_tex(c):
    out = ['%% Made by evidence.py from evidence.json. Change that file and not this one.',
           r'\begin{small}\setlength{\LTcapwidth}{\textwidth}',
           r'\begin{longtable}{@{}L{3.5cm}L{6.9cm}L{4.1cm}@{}}\toprule',
           r'Study and sample & What was found & Verdict on %s \\ \midrule\endhead' % ('the account' if table_of_others(c) else 'our result'),
           None]   # the foot of the last page: rule and caption, which so never stand on a page without a row
    for r in c['results']:
        if not any(s.get('in_table', True) for s in r['studies']):
            continue
        out.append(r'\multicolumn{3}{@{}L{15.2cm}@{}}{\emph{%s} (%s~%s)}\\*[2pt]' % (tex(r['name']), section(r), r['place']))
        for s in r['studies']:
            if s.get('in_table', True):
                read = '' if s['read'] == 'full' else ', read in part' if s['read'] == 'part' else ', abstract only'
                out.append(r'\citet{%s}%s. %s & %s (%s) & %s: %s \\[3pt]' % (
                    s['key'], read, tex(s['sample']), tex(s['finding']), tex(s['where']), SHOWN[s['verdict']].capitalize(), tex(s['why'])))
        out.append(r'\midrule')
    if out[-1] == r'\midrule':
        out.pop()
    name = lambda s: SAME.get(s['key'], s['key'])
    shown = {name(s) for r in c['results'] for s in r['studies'] if s.get('in_table', True)}
    left = len({name(s) for r in c['results'] for s in r['studies']} - shown)   # different studies, not entries
    more = '' if not left else ' %d further stud%s on the web page of the chapters, Held against published studies.' % (left, 'y is' if left == 1 else 'ies are')
    out[out.index(None)] = (r'\bottomrule\caption{Published studies held against %s. Searched until %s.%s}\label{ev:tab:%d}' % (
        'the accounts %sin this chapter, for each account the ones that speak against it first' % ('of others ' if all(foreign(c, r) for r in c['results'] if r['studies']) else '') if table_of_others(c) else
        'the results of this chapter, for each result the unwelcome ones first', c['searched'], more, c['chapter']) + r'\endlastfoot')
    out += [r'\end{longtable}\end{small}', '']
    return '\n'.join(out)


def cell(s):
    return s.replace('|', '/').replace('\n', ' ')


def studies(r):
    return ['- %s: %s *%s.* %s%s' % (
        '[%s](%s)' % (s['cite'], s['open_address']), s['finding'], SHOWN[s['verdict']].capitalize(), s['why'],
        '' if s['read'] == 'full' else ' (Read in part.)' if s['read'] == 'part' else ' (Abstract only.)') for s in r['studies']]


def page_md(c):
    out = [HEADING, '', c['lead'], '', '| %s | What published studies say |' % ('Account' if others(c) else 'Result'), '|---|---|']
    out += ['| %s | *%s.* %s |' % (cell(r['name']), SHOWN[r['verdict']].capitalize(), cell(r.get('verdict_short') or r['verdict_text'])) for r in c['results']]
    s = [s for r in c['results'] for s in r['studies']]
    if others(c):   # a verdict on an account of our own is not counted among those of the field
        two = [[s for r in c['results'] if foreign(c, r) == them for s in r['studies']] for them in (True, False)]
        tally = words(count(two[0], VERDICTS)) + ('' if not two[1] else '. On the account that we added ourselves, counted apart: ' + words(count(two[1], VERDICTS)))
    else:
        tally = words(count(s, VERDICTS))
    out += ['', 'Studies so far: %s. A study that bears on two %s is counted twice. What %s expected was written down before the search, on %s. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).' % (tally, 'accounts' if others(c) else 'results', 'would be' if others(c) else 'we', c['frozen']), '']
    return '\n'.join(out)


def split(chapters, them):
    rs = [r for c in chapters for r in c['results'] if foreign(c, r) == them]
    return rs, [s for r in rs for s in r['studies']]


def address(title):
    """The address that GitHub, and the site program, give a heading."""
    return re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-')


def whole_md(chapters):
    apart = any(foreign(c, r) for c in chapters for r in c['results'])
    rs = [r for c in chapters for r in c['results']]
    ss = [s for r in rs for s in r['studies']]
    out = ['# Held against published studies', '',
           'We do no measurements of our own. Others have measured very much, so %s. For each result we write down first what one would see if it holds, what one would see if it does not, and what rival accounts would lead one to expect. Then we search, also for the contrary. A second AI, which did not search, then goes through the verdicts and opens the studies behind those that matter most; not every study was opened twice.' % (
               'the results of ours that matter most in Chapters 2 to 14, and the accounts of others that we order there, are held against what they have published'
               if len(chapters) == ALL else 'our results are held against what they have published, chapter by chapter. So far this is done for Chapter%s %s, and the other chapters follow'
               % ('s' if len(chapters) > 1 else '', listed([c['chapter'] for c in chapters]))), '',
           'A study is *in line with* a result only if a rival account would have led one to expect something else. If both expect it, the verdict is *cannot tell*. No human referee has checked these verdicts.', '',
           WARNING, '',
           '| | Our results | Studies on them |' + (' Accounts of others | Studies on them |' if apart else ''), '|---|---|---|' + ('---|---|' if apart else '')]
    groups = [split(chapters, False)] + ([split(chapters, True)] if apart else [])
    for v in WHOLE:
        out += ['| %s |' % SHOWN[v].capitalize() + ''.join(' %d | %s |' % (count(x, WHOLE).get(v, 0), count(y, VERDICTS).get(v, 0) if v in VERDICTS else '') for x, y in groups)]
    out += ['| All |' + ''.join(' %d | %d |' % (len(x), len(y)) for x, y in groups), '',
            'A study that bears on two results is counted twice. Known to us when the result was made, and so no test of it: %d of these %d. For %d more our notes do not tell whether we knew them; they may be no test either.' % (sum(s['known_before'] == 'yes' for s in ss), len(ss), sum(s['known_before'] == 'not known' for s in ss)), '', changed_md(chapters), '']
    out += ['## Contents', ''] + ['- [%s](#%s)' % (title, title.lower().replace(' ', '-')) for title, them in (('What speaks against us', False), ('What speaks against accounts of others', True))
                                  if any(s['verdict'] == 'speaks against' for s in split(chapters, them)[1])]
    for c in chapters:
        title = 'Chapter %d. %s' % (c['chapter'], c['title'])
        two = [(them, count([r for r in c['results'] if foreign(c, r) == them], WHOLE)) for them in (False, True)]
        out += ['- [%s](#%s). %s.' % (title, address(title), '. '.join('%s: %s' % ('Verdicts on accounts of others' if them else 'Verdicts on our results', words(n)) for them, n in two if n))]
    out += ['']
    for title, them in (('What speaks against us', False), ('What speaks against accounts of others', True)):
        lines = ['- Chapter %d, *%s*: [%s](%s). %s %s' % (c['chapter'], r['name'], s['cite'], s['open_address'], s['finding'], s['why'])
                 for c in chapters for r in c['results'] if foreign(c, r) == them for s in r['studies'] if s['verdict'] == 'speaks against']
        out += ['## ' + title, ''] + lines + [''] if lines else []
    out += ['']
    for c in chapters:
        out += ['## Chapter %d. %s' % (c['chapter'], c['title']), '', c['lead'], '']
        for r in c['results']:
            out += ['### %s' % r['name'], '', '%s (%s %s.) %s' % (r['sentence'], section(r), r['place'], 'Conditions: ' + r['conditions']), '',
                    'One would see: %s If it does not hold: %s' % (r['predicts'], r['would_refute']), '',
                    ' '.join('%s: %s' % (x['name'], x['expects']) for x in r['rivals']), '',
                    '*%s.* %s' % (SHOWN[r['verdict']].capitalize(), r['verdict_text']), '']
            out += studies(r) + [''] if r['studies'] else []
        out += ['Predictions written down on %s, searched until %s.' % (c['frozen'], c['searched']), '']
    return re.sub(r'\n{3,}', '\n\n', '\n'.join(out))


def keys_there(folder, c):
    """Every study in the table has an entry in a list of sources beside it, or the text does not build."""
    bib = ''.join(p.read_text() for p in folder.glob('*.bib'))
    there = set(re.findall(r'@\w+\s*\{\s*([^,\s]+)', bib))
    return sorted({s['key'] for r in c['results'] for s in r['studies']} - there)


def entries(text):
    """The entries of a list of sources by key; an entry ends where its brackets close."""
    out = {}
    for m in re.finditer(r'@\w+\s*\{\s*([^,\s]+)\s*,', text):
        i, depth = text.index('{', m.start()), 0
        for j in range(i, len(text)):
            depth += (text[j] == '{') - (text[j] == '}')
            if depth == 0:
                out[m.group(1)] = text[m.start():j + 1]
                break
        else:
            sys.exit('an entry without an end: ' + m.group(1))
    return out


def sources(root, chapters, start):
    """Studies of evidence.json that the text of the chapter does not cite still get their entry, in a file of its own."""
    for c in chapters:
        folder = root / c['folder']
        there = {k for p in folder.glob('*.bib') if p.name != 'evidence.bib' for k in entries(p.read_text())}
        want = sorted({s['key'] for r in c['results'] for s in r['studies']} - there)
        have = entries((start / c['folder'] / 'sources.bib').read_text()) if want else {}
        if set(want) - set(have):
            fail(c['folder'], 'no entry anywhere for ' + ', '.join(sorted(set(want) - set(have))))
        target = folder / 'evidence.bib'
        if want:
            target.write_text('% Studies held against this chapter that its text does not cite. Made by evidence.py sources.\n\n' + '\n\n'.join(have[k] for k in want) + '\n')
        elif target.exists():
            target.unlink()
        print(c['folder'], len(want))


def made(root, chapters):
    files = {}
    for c in chapters:
        folder = root / c['folder']
        there = sorted(folder.glob('sections/*evidence-table.tex'))   # where the owner of the chapter has entered it
        if len(there) > 1:
            fail(c['folder'], 'two tables of the evidence in sections/')
        files[there[0] if there else folder / 'table.tex'] = table_tex(c)
        readme = folder / 'README.md'
        old = readme.read_text() if readme.exists() else ''
        part = re.compile(r'^' + re.escape(HEADING) + r'\n.*?(?=^## |\Z)', re.M | re.S)
        if len(part.findall(old)) > 1:
            fail(c['folder'], 'README.md has the heading "%s" twice' % HEADING)
        if part.search(old):
            files[readme] = part.sub(lambda m: page_md(c) + '\n', old).rstrip('\n') + '\n'
        else:
            files[folder / 'page.md'] = page_md(c)
        reading = folder / 'READING.md'
        if c['changes'] is not None and reading.exists():
            old = reading.read_text()   # what somebody has written before or after the list stays
            part = re.compile(re.escape(LIST) + '.*?' + re.escape(END), re.S)
            files[reading] = part.sub(lambda m: reading_md(c), old) if part.search(old) else old.rstrip('\n') + '\n\n' + reading_md(c) + '\n'
    rs = [r for c in chapters for r in c['results']]
    files[root / 'EVIDENCE.md'] = whole_md(chapters)
    files[root / 'counts.json'] = json.dumps({'chapters': len(chapters), 'results': len(rs), 'results_by_verdict': count(rs, WHOLE),
                                              'studies': sum(len(r['studies']) for r in rs),
                                              'different_studies': len({SAME.get(s['key'], s['key']) for r in rs for s in r['studies']}),
                                              'studies_by_verdict': count([s for r in rs for s in r['studies']], VERDICTS),
                                              **{k + n: f(split(chapters, them)) for k, them in (('own_', False), ('others_', True)) for n, f in (
                                                  ('results', lambda x: len(x[0])), ('results_by_verdict', lambda x: count(x[0], WHOLE)),
                                                  ('studies', lambda x: len(x[1])), ('studies_by_verdict', lambda x: count(x[1], VERDICTS)))},
                                              'second_reading': changed(chapters, False), 'second_reading_others': changed(chapters, True)}, indent=1) + '\n'
    return files


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('what', choices=('freeze', 'check', 'write', 'verify', 'handover', 'sources'))
    a.add_argument('chapter', nargs='?')
    a.add_argument('--root', type=pathlib.Path, default=HERE)
    a.add_argument('--frozen', type=pathlib.Path)
    a.add_argument('--from', dest='start', type=pathlib.Path)
    o = a.parse_args()
    if o.frozen:
        global FROZEN
        FROZEN = o.frozen
    if o.what == 'freeze':
        return freeze(o.root, o.chapter)
    chapters = load(o.root, o.chapter)   # with a chapter named, the others are not looked at
    if o.chapter and not chapters:
        fail(o.chapter, 'no such chapter with an evidence.json')
    if o.what == 'sources':
        if not o.start or o.start.resolve() == o.root.resolve():
            a.error('sources needs --from DIR, another directory than --root')
        return sources(o.root, chapters, o.start)
    files = made(o.root, chapters)
    counts = files[o.root / 'counts.json']
    if o.chapter:   # the two files for the whole need all chapters
        files = {p: text for p, text in files.items() if p.parent != o.root}
    if o.what in ('verify', 'handover'):
        for c in chapters:
            missing = keys_there(o.root / c['folder'], c)
            if missing and (o.what == 'verify' or c['folder'] == o.chapter):
                fail(c['folder'], 'no entry in a list of sources (*.bib) for ' + ', '.join(missing))
    if o.what == 'handover':
        if o.chapter not in [c['folder'] for c in chapters]:
            fail(o.chapter or 'handover', 'no such chapter with an evidence.json')
        folder = o.root / o.chapter
        for n in HANDED:
            if not (folder / n).exists():
                fail(o.chapter, n + ' is missing')
        if (folder / 'table.tex').read_text() != files[folder / 'table.tex']:
            fail(o.chapter, 'table.tex is not up to date, run evidence.py write')
        if any(l.startswith(o.chapter + ':') for l in LONG):
            fail(o.chapter, 'the table is too long, see ROWS')
        (folder / 'HANDOVER.sha256').write_text(''.join('%s  %s\n' % (sha(folder / n), n) for n in HANDED + tuple(sorted(x.name for x in folder.glob('PREDICTIONS_*.md'))) + tuple(n for n in ('page.md', 'changes.json', 'READING.md') if (folder / n).exists())))
    if o.what == 'write':
        for p, text in files.items():
            p.write_text(text)
    if o.what == 'verify':
        old = [str(p.relative_to(o.root)) for p, text in files.items() if not p.exists() or p.read_text() != text]
        if old:
            sys.exit('not up to date, run evidence.py write: ' + ', '.join(sorted(old)))
    for l in LONG:
        print('too long, ' + l)
    print('in order: ' + counts.replace('\n', ''))


if __name__ == '__main__':
    main()
