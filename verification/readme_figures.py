#!/usr/bin/env python3
"""The figures of README.md, docs/index.html and docs/method.html, computed from the tree.

  readme_figures.py --check   fail if a figure on one of the three pages is out of date (the default)
  readme_figures.py --write   write the figures into the pages
  readme_figures.py --pages   first count the pages of the PDFs with pdfinfo and write pages.json, then as --write

The first page of the site also takes its list of chapters, and the text it recommends to begin with, from the table in
monograph/README.md. The state of a chapter there decides: "Written ..." gives a link to the PDF in the folder of the chapter,
anything else gives none. When Chapter 1 is written the site recommends it too. So change the state in that one line, then --write.

A figure stands between <!--n:KEY--> and <!--/n-->. No other program and no hand writes there.
pages.json holds the number of pages of each PDF with its sha256, so that --check needs no PDF program: it fails if a
PDF is no longer the one that was counted. work.json holds the count of runs and tokens; it is made at each release
from the logs of the AI sessions, which are not published. Only the standard library is used."""
import hashlib, html, importlib.util, json, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
PAGES = ('README.md', 'docs/index.html', 'docs/method.html')
MARK = re.compile(r'<!--n:([a-z0-9_]+)-->(.*?)<!--/n-->', re.S)
WORDS = 'no one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty'.split()
MONTHS = 'January February March April May June July August September October November December'.split()
START, BOOK, SITE_BOOK = 'monograph/introduction/background/how-wrong-can-a-price-be.pdf', 'proofs/the-theory-as-one-book.pdf', 'docs/the-theory-as-one-book.pdf'
CORE, NEW, PARTS = 'proofs/core-text/the-core-text.pdf', 'proofs/new-results/the-new-results.pdf', 'proofs/parts'
GUIDE = 'monograph/QUESTIONS.md'
CONTENTS, GITHUB = 'monograph/README.md', 'https://github.com/sebthedoc/the-price-of-being-right/'


def word(n):
    return WORDS[n] if n < len(WORDS) else str(n)


def day(iso):
    y, m, d = iso[:10].split('-')
    return '%d %s %s' % (int(d), MONTHS[int(m) - 1], y)


def sha(p):
    return hashlib.sha256((ROOT / p).read_bytes()).hexdigest()


def pdfs():
    """The PDFs that are published: not figures, not what a build leaves beside its source."""
    return sorted(str(p.relative_to(ROOT)) for d in ('monograph', 'proofs', 'findings', 'docs') for p in (ROOT / d).rglob('*.pdf')
                  if p.is_file() and not {'fig', 'build', '.lake'} & set(p.relative_to(ROOT).parts) and not p.with_suffix('.tex').exists())


def reviews():
    """The reviews of published work say so under their title."""
    return [p for p in (ROOT / 'monograph').rglob('main.tex') if r'\large A review of' in p.read_text(encoding='utf-8')]


def count_pages():
    out = {}
    for p in pdfs():
        r = subprocess.run(['pdfinfo', str(ROOT / p)], capture_output=True, text=True, check=True).stdout
        out[p] = {'pages': int(re.search(r'^Pages:\s+(\d+)', r, re.M).group(1)), 'sha256': sha(p)}
    (HERE / 'pages.json').write_text(json.dumps(out, indent=1) + '\n', encoding='utf-8')


def lean():
    """Files, lines and declarations of the modules in the seven libraries of proofs/lean/: the files that `lake build`
    compiles and scan_lean.py reads. Comments and blank lines count; lakefile.lean and the three lists of axioms do not."""
    files = [p for p in (ROOT / 'proofs/lean').rglob('*.lean')
             if '.lake' not in p.parts and p.name not in ('lakefile.lean', 'AxiomAudit.lean')]
    text = [p.read_bytes() for p in files]
    return len(files), sum(b.count(b'\n') for b in text), \
        sum(len(re.findall(rb'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma)\s', b, re.M)) for b in text)


def chapters(pages):
    """The rows of the list of chapters for the site, and the sentence on what to read first."""
    rows = re.findall(r'^\| (\d+) \| \[(.+?)\]\((.+?)/\) \| (.+?) \| (.+?) \|$', (ROOT / CONTENTS).read_text(encoding='utf-8'), re.M)
    if [int(r[0]) for r in rows] != list(range(1, 15)):
        sys.exit(CONTENTS + ': the table does not have the chapters 1 to 14, one in each line')
    link = lambda p, text: '<a href="%sblob/main/%s">%s</a>' % (GITHUB, p, text)
    start = 'read %s (PDF, %d pages)' % (link(START, 'How wrong can a price be?'), pages[START]['pages'])
    out = []
    for number, title, folder, tells, state in rows:
        pdf = ''
        if state.startswith('Written'):
            found = [p for p in pages if str(pathlib.PurePosixPath(p).parent) == 'monograph/' + folder]
            if len(found) != 1:
                sys.exit('%s: chapter %s is called written, and monograph/%s/ has %d PDFs and not one' % (CONTENTS, number, folder, len(found)))
            pdf = link(found[0], 'PDF') + ', %d pages' % pages[found[0]]['pages']
            if number == '1':
                start = 'read the %s (PDF, %d pages), which gives the answers in short, or %s, which gives them at length' % (
                    link(found[0], html.escape(title)), pages[found[0]]['pages'], start.removeprefix('read '))
        elif state.startswith('Being rewritten'):
            state = 'Being rewritten.'
        out.append('<tr><td class="num">%s</td><td><a href="%stree/main/monograph/%s">%s</a></td><td>%s</td><td>%s</td><td>%s</td></tr>' % (
            number, GITHUB, folder, *(html.escape(t, quote=False) for t in (title, tells, state)), pdf))
    return '\n' + '\n'.join(out) + '\n', start


def figures():
    bad = []
    pages = json.loads((HERE / 'pages.json').read_text(encoding='utf-8'))
    now = set(pdfs())
    bad += ['pages.json does not know ' + p for p in sorted(now - set(pages))] + ['pages.json names a missing file: ' + p for p in sorted(set(pages) - now)]
    bad += ['pages.json counted another version of ' + p for p in sorted(now & set(pages)) if sha(p) != pages[p]['sha256']]
    if bad:
        sys.exit('\n'.join(bad))
    n = lambda p: pages[p]['pages']
    cff = (ROOT / 'CITATION.cff').read_text(encoding='utf-8')
    work = json.loads((HERE / 'work.json').read_text(encoding='utf-8'))
    spec = importlib.util.spec_from_file_location('ledger', HERE / 'ledger' / 'ledger.py')
    ledger = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(ledger)
    items = ledger.grouped()
    files, lines, decls = lean()
    claims = json.loads((ROOT / 'releases/claims/claims_v410.json').read_text(encoding='utf-8'))
    guide = (ROOT / GUIDE).read_text(encoding='utf-8')
    rows = guide[guide.index('| If you ask |'):].split('\n\n')[0].split('\n')[2:]
    f = {
        'edition': re.search(r'^version: "(.*)"', cff, re.M).group(1),
        'date': day(re.search(r'^date-released: "(.*)"', cff, re.M).group(1)),
        'pages_start': n(START),
        'pages_core': n(CORE), 'pages_new': n(NEW), 'pages_book': n(BOOK),
        'book_bytes': format((ROOT / SITE_BOOK).stat().st_size, ','), 'book_sha256': sha(SITE_BOOK),
        'works': word(len(set(re.findall(r'lab@W(\d)@', (ROOT / 'monograph/common/labels.tex').read_text(encoding='utf-8'))))),
        'reviews': word(len(reviews())),
        'guide_questions': len(rows),
        'claims_headline': len(claims['headlines']), 'claims_statement': len(claims['statements']), 'claims_open': len(claims['open_problems']),
        'lean_files': files, 'lean_lines': format(lines, ','), 'lean_declarations': format(decls, ','),
        'ledger_items': format(len(items), ','), 'ledger_records': format(sum(map(len, items.values())), ','),
        'ledger_verified': format(sum(ledger.state(r) == 'verified' for r in items.values()), ','),
        'runs_before': format(work['before']['runs'], ','), 'tokens_before': work['before']['tokens'].removeprefix('about '), 'lean_before': format(work['before']['lean_lines'], ','),
        'work_until': day(work['until']), 'runs_since': format(work['runs'], ','), 'tokens_since': '%.1f billion' % (work['tokens'] / 1e9),
    }
    f['chapters'], f['start'] = chapters(pages)
    for i in range(1, 10):
        f['pages_part%d' % i] = n(str(next((ROOT / PARTS).glob('the-theory-part-%d-*.pdf' % i)).relative_to(ROOT)))
    for k in ('reviews', 'works'):
        f[k + '_cap'] = f[k].capitalize()
    return {k: str(v) for k, v in f.items()}


def main(a):
    if '--pages' in a:
        count_pages()
    f, out, seen = figures(), [], 0
    for page in PAGES:
        s = (ROOT / page).read_text(encoding='utf-8')
        if s.count('<!--n:') != len(MARK.findall(s)) or s.count('<!--/n-->') != len(MARK.findall(s)):
            sys.exit(page + ': a mark is not closed')

        def put(m):
            if m.group(1) not in f:
                sys.exit('%s: no figure is called %s' % (page, m.group(1)))
            if m.group(2) != f[m.group(1)]:
                out.append('%s: %s is out of date' % (page, m.group(1)) if '\n' in f[m.group(1)] else
                           '%s: %s is %s and should be %s' % (page, m.group(1), m.group(2), f[m.group(1)]))
            return '<!--n:%s-->%s<!--/n-->' % (m.group(1), f[m.group(1)])
        new = MARK.sub(put, s)
        seen += len(MARK.findall(s))
        if ('--write' in a or '--pages' in a) and new != s:
            (ROOT / page).write_text(new, encoding='utf-8')
    print('\n'.join(out + ['%d figures on %d pages, %d %s' % (seen, len(PAGES), len(out), 'written' if '--write' in a or '--pages' in a else 'out of date')]))
    return 1 if out and '--write' not in a and '--pages' not in a else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
