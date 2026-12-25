#!/usr/bin/env python3
"""The pages of the chapters on the web site, and the menu and the edition on every page of it.

  docs/chapters/index.html      from monograph/README.md
  docs/chapters/CHAPTER.html    from monograph/CHAPTER/README.md; the page of Chapter 13 also shows the pages of its parts

  docs/take-part.html           from CONTRIBUTING.md

The text has one home, the README. Nobody writes in docs/chapters/ by hand. readme_figures.py calls this program:
with --write it writes the pages, with --check it fails if one of them is behind.

Of Markdown it knows what these READMEs use: headings, paragraphs, lists with "- ", tables, links, *emphasis*, **strong** and
`code`. At anything else, formulas too, it stops and names the line, so that nothing comes out wrong unseen.
A chapter whose state does not begin with "Written" gets no link to a PDF in its own folder. Only the standard library is used."""
import html, os.path, pathlib, re, sys

import release_times

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS, CONTENTS = ROOT / 'docs', 'monograph/README.md'
GITHUB, SITE = 'https://github.com/sebthedoc/the-price-of-being-right/', 'https://sebthedoc.github.io/the-price-of-being-right/'
MENU = (('index.html', 'Overview'), ('chapters/index.html', 'The monograph'), ('open-questions.html', 'Open questions'), ('checked.html', 'How it is checked'),
        ('open-science.html', 'Open science'), ('history.html', 'Releases'), ('take-part.html', 'Take part'), ('about.html', 'About'))
UNDER = {'method.html': 'checked.html', 'results-lean.html': 'checked.html', 'finding-5-verification.html': 'checked.html'}   # the other old pages have no mark in the menu; background.html lists them
REPO = '<a class="repo" href="%s">View on GitHub</a>' % GITHUB.rstrip('/')
NAV = re.compile(r'(?:<a class="repo"[^>]*>[^<]*</a>\s*)?<nav class="nav" aria-label="Main navigation">.*?</nav>', re.S)
EDITION = re.compile(r'Edition v\d+\.\d+, \d+ [A-Z][a-z]+ \d{4}\.')
ROW = re.compile(r'^\| (\d+) \| \[(.+?)\]\((.+?)/\) \| (.+?) \| (.+?) \| (.+?) \|$', re.M)
UNKNOWN = re.compile(r'\$|<|\\|!\[|^\s*(?:```|~~~|>|\d+[.)] |[*+] |---+$|===+$)|^\s+\S')
REPEATED = ('This is a part of Chapter 13,', 'This part is not yet written as one text.', 'To correct or extend this part,')   # said once, by the page of the chapter


def read(p):
    return (ROOT / p).read_text(encoding='utf-8')


def rows():
    """(number, title, folder, what it tells, how settled the answer is, state of the text) of each chapter, from the contents page."""
    r = ROW.findall(read(CONTENTS))
    if [int(x[0]) for x in r] != list(range(1, 15)):
        sys.exit(CONTENTS + ': the table does not have the chapters 1 to 14, one in each line')
    return r


def written(state):
    return state.startswith('Written')


def short(state):
    return 'Being rewritten.' if state.startswith('Being rewritten') else state


def pdf_of(row, pages):
    """The PDF of a written chapter: exactly one in its folder. None for the others."""
    number, _, folder, _, _, state = row
    if not written(state):
        return None
    found = [p for p in pages if str(pathlib.PurePosixPath(p).parent) == 'monograph/' + folder]
    if len(found) != 1:
        sys.exit('%s: chapter %s is called written, and monograph/%s/ has %d PDFs and not one' % (CONTENTS, number, folder, len(found)))
    return found[0]


def address(target, base):
    """Where a link of a README in the folder base leads, seen from docs/chapters/."""
    if re.match(r'(https?|mailto):', target):
        return target
    path, _, part = target.partition('#')
    p = os.path.normpath(os.path.join(base, path))
    if p.startswith('..') or not (ROOT / p).exists():
        sys.exit('%s/README.md: the link %s leads nowhere' % (base, target))
    if p == 'CONTRIBUTING.md':
        return '../take-part.html'
    if p in ('monograph', CONTENTS):
        return 'index.html'
    m = re.fullmatch(r'monograph/([\w-]+)(?:/README\.md)?', p)
    if m and (ROOT / p).is_dir() | p.endswith('README.md') and m[1] in FOLDERS:
        return m[1] + '.html'
    m = re.fullmatch(r'monograph/markets/([\w-]+)(?:/README\.md)?', p)
    if m and m[1] != 'background' and (ROOT / 'monograph/markets' / m[1] / 'README.md').exists():
        return 'markets.html#' + m[1]
    return GITHUB + ('tree' if (ROOT / p).is_dir() else 'blob') + '/main/' + p + ('#' + part if part else '')


def inline(text, base):
    def code(m):
        name = m[1]
        c = '<code>%s</code>' % html.escape(name, quote=False)
        there = re.fullmatch(r'[\w./-]+', name) and (ROOT / base / name).exists()
        return keep('<a href="%s">%s</a>' % (address(name, base), c) if there else c)
    kept = []

    def keep(s):
        kept.append(s)
        return '\0%d\0' % (len(kept) - 1)
    text = re.sub(r'`([^`]+)`', code, text)
    text = html.escape(text, quote=False)
    text = re.sub(r'\]\(([^)\s]+)\)', lambda m: '](' + keep(html.escape(address(html.unescape(m[1]), base))) + ')', text)
    text = re.sub(r'\*\*([^*]+)\*\*', r'<strong>\1</strong>', text)
    text = re.sub(r'\*([^*]+)\*', r'<em>\1</em>', text)
    text = re.sub(r'\[([^\[\]]+)\]\((\0\d+\0)\)', r'<a href="\2">\1</a>', text)
    if re.search(r'[*`\[\]]', text):
        sys.exit('%s/README.md: a mark is left over in: %s' % (base, text[:120]))
    while '\0' in text:
        text = re.sub(r'\0(\d+)\0', lambda m: kept[int(m[1])], text)
    return text


def table(lines, base):
    cells = [[c.strip() for c in l.strip().strip('|').split('|')] for l in lines]
    if len(cells) < 3 or not all(re.fullmatch(r':?-+:?', c) for c in cells[1]) or len({len(c) for c in cells}) != 1:
        sys.exit('%s/README.md: a table that is not even: %s' % (base, lines[0]))
    put = lambda tag, row: '<tr>%s</tr>' % ''.join('<%s>%s</%s>' % (tag, inline(c, base), tag) for c in row)
    return '<div class="table-wrap"><table class="stack">\n<thead>%s</thead>\n<tbody>\n%s\n</tbody>\n</table></div>' % (put('th', cells[0]), '\n'.join(put('td', c) for c in cells[2:]))


def blocks(path):
    text = read(path)
    for n, line in enumerate(text.split('\n'), 1):
        if UNKNOWN.search(re.sub(r'`[^`]+`', '', line)):   # what stands in `code` is shown as it is
            sys.exit('%s, line %d: verification/site_pages.py does not know how to show this on the site: %s' % (path, n, line[:80]))
    return [b for b in re.split(r'\n\s*\n', text.strip())]


def show(block, base, down=0):
    lines = block.split('\n')
    m = re.fullmatch(r'(#+) (.+)', lines[0])
    if m and len(lines) == 1:
        return '<h%d>%s</h%d>' % (len(m[1]) + down, inline(m[2], base), len(m[1]) + down)
    if lines[0].startswith('|'):
        return table(lines, base)
    if all(l.startswith('- ') for l in lines):
        return '<ul>\n%s\n</ul>' % '\n'.join('<li>%s</li>' % inline(l[2:], base) for l in lines)
    if any(l.startswith(('#', '|', '- ')) for l in lines):
        sys.exit('%s/README.md: an empty line is missing near: %s' % (base, lines[0][:80]))
    return '<p>%s</p>' % inline(' '.join(lines), base)


def menu(page):
    """The menu as seen from docs/PAGE."""
    here = page if page in dict(MENU) else 'chapters/index.html' if page.startswith('chapters/') else UNDER.get(page)
    up = '../' if page.startswith('chapters/') else ''
    return REPO + '\n      <nav class="nav" aria-label="Main navigation">\n%s\n      </nav>' % '\n'.join(
        '        <a %shref="%s">%s</a>' % ('class="active" ' if to == here else '', up + to, name) for to, name in MENU)


def take_part(edition):
    """docs/take-part.html, from CONTRIBUTING.md: each way and each ready task in a block of its own, with an address."""
    out, way = [], False
    for x in blocks('CONTRIBUTING.md'):
        h = re.match(r'(##+) (.+)', x)
        if h and way:
            out.append('</div>')
            way = False
        s = show(x, '.')
        if h:
            s = s.replace('>', ' id="%s">' % re.sub(r'[^a-z0-9]+', '-', h[2].lower()).strip('-'), 1)
            if h[1] == '###':
                out.append('<div class="way">')
                way = True
        out.append(s)
    body = '\n'.join(out + ['</div>'] * way)
    # address() speaks from docs/chapters/, and this page stands one step higher
    body = re.sub(r'href="(?!https?:|mailto:)', 'href="chapters/', body)
    s = page('', 'How to take part', 'Discussions, issues, pull requests, e-mail, ready tasks for your own agents, and computing time.', body, edition)
    s = s.replace('"../', '"').replace('from the README of the same subject under monograph/. Change the README, not this file.', 'from CONTRIBUTING.md. Change that file, not this one.')
    return NAV.sub(lambda m: menu('take-part.html'), s)


def page(name, title, tells, body, edition):
    return '''<!DOCTYPE html>
<html lang="en">
<!-- Made by verification/site_pages.py from the README of the same subject under monograph/. Change the README, not this file. -->
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>%s | The Price of Being Right</title>
  <meta name="description" content="%s">
  <link rel="stylesheet" href="../style.css">
</head>
<body>
  <header class="site-header">
    <div class="header-inner">
      <a class="brand" href="../index.html">The Price of Being Right</a>
      %s
    </div>
  </header>

  <main>
%s
  </main>

  <footer class="site-footer">
    <p>Sebastian Sonntag, Tampere University. %s Text CC BY 4.0; code Apache 2.0.
    No independent human referee has examined the results.</p>
  </footer>
</body>
</html>
''' % (html.escape(title), html.escape(tells), menu('chapters/' + name), body, edition)


def chapter(i, all_rows, pages, edition):
    row = all_rows[i]
    number, title, folder, tells, settled, state = row
    base, pdf = 'monograph/' + folder, pdf_of(row, pages)
    b = blocks(base + '/README.md')
    if b[0] != '# %s. %s' % (number, title) or b[2] != 'How settled is the answer? ' + settled or b[3] != 'Text: ' + state:
        sys.exit('%s/README.md: it does not begin with the title, the question, how settled the answer is and the state of the text, as they stand in %s' % (base, CONTENTS))
    out = ['<p class="breadcrumb"><a href="index.html">The monograph</a>, Chapter %s of %d</p>' % (number, len(all_rows)),
           show(b[0], base), '<p class="lead">%s</p>' % inline(b[1], base),
           '<div class="callout">%s%s</div>' % ('<p><a href="%sblob/main/%s">Read the chapter (PDF, %d pages)</a></p>' % (GITHUB, pdf, pages[pdf]['pages']) if pdf else '',
                                               '<p>How settled is the answer? %s</p>%s' % (inline(settled, base), '' if pdf else '<p>Text: %s</p>' % inline(short(state), base)))]
    own = re.compile(r'\]\([^)/]+\.pdf\)')
    out += [show(x, base) for x in b[4:] if pdf or not own.search(x)]
    if folder == 'markets':
        last = out.pop()   # how to take part stays at the end
        parts = list(dict.fromkeys(re.findall(r'\]\(([\w-]+)/\)', read(base + '/README.md'))))
        there = {p.parent.name for p in (ROOT / base).glob('*/README.md')}
        if set(parts) != there:
            sys.exit('%s/README.md: its table and the folders beside it do not name the same parts: %s' % (base, ', '.join(sorted(set(parts) ^ there))))
        out.append('<h2 id="one-by-one">One by one</h2>')
        for p in parts:
            sub = base + '/' + p
            c = blocks(sub + '/README.md')
            out.append(show(c[0], sub, 2).replace('<h3>', '<h3 id="%s">' % p, 1))
            # a part that is only a list of what to read needs no heading above the list
            out += [show(x, sub, 2) for x in c[1:] if not x.startswith(REPEATED) and x != '## What to read today']
        out.append(last)
    out.append('<p class="small-note">This page shows <a href="%stree/main/%s">the page of the chapter in the repository</a>.</p>' % (GITHUB, base))
    turn = lambda r, word, cls: '<a class="%s" href="%s.html"><span>%s</span> %s. %s</a>' % (cls, r[2], word, r[0], html.escape(r[1], quote=False))
    out.append('<nav class="turn" aria-label="Previous and next chapter">\n%s\n</nav>' % '\n'.join(
        ([turn(all_rows[i - 1], 'Previous', 'back')] if i else []) + ([turn(all_rows[i + 1], 'Next', 'on')] if i + 1 < len(all_rows) else [])))
    return page(folder + '.html', '%s. %s' % (number, title), tells, '\n'.join(out), edition)


def contents(all_rows, pages, edition):
    out = []
    for x in blocks(CONTENTS):
        if ROW.search(x):
            out.append('<div class="table-wrap"><table class="stack chapters">\n<thead><tr><th></th><th>Chapter</th><th>What it tells</th><th>How settled the answer is</th><th>Text</th></tr></thead>\n<tbody>%s</tbody>\n</table></div>' % site_rows(all_rows, pages, ''))
        else:
            out.append(show(x, 'monograph'))
    return page('index.html', 'The monograph', 'What drives market prices towards the right value, and why they can still stay wrong for a long time: one text in fourteen chapters.', '\n'.join(out), edition)


def site_rows(all_rows, pages, to):
    """The rows of the list of chapters. to: the way from the page to docs/chapters/."""
    out = []
    for r in all_rows:
        pdf, t = pdf_of(r, pages), [html.escape(r[1], quote=False), html.escape(r[3], quote=False), inline(r[4], 'monograph')]
        out.append('<tr><td class="num">%s</td><td><a href="%s%s.html">%s</a></td><td>%s</td><td>%s</td><td>%s</td></tr>' % (
            r[0], to, r[2], *t, '<a href="%sblob/main/%s">PDF</a>, %d pages' % (GITHUB, pdf, pages[pdf]['pages']) if pdf else html.escape(short(r[5]), quote=False)))
    return '\n' + '\n'.join(out) + '\n'


def front_table(all_rows):
    """The table of contents in README.md of the repository."""
    word = lambda s: 'written' if written(s) else 'being rewritten' if s.startswith('Being rewritten') else 'in preparation'
    return '\n\n| | Chapter | What it tells | How settled the answer is | Text |\n|---:|---|---|---|---|\n' + ''.join(
        '| %s | [%s](%schapters/%s.html) | %s | %s | %s |\n' % (n, title, SITE, folder, tells, re.match(r'\*(.+?)\.\*', settled)[1], word(state)) for n, title, folder, tells, settled, state in all_rows) + '\n'


FOLDERS = {r[2] for r in rows()}


def run(pages, edition, date, write):
    """Compare the site with the repository, or write it. Returns what was behind."""
    all_rows, line = rows(), 'Edition %s, %s.' % (edition, date)
    want = {'chapters/index.html': contents(all_rows, pages, line)}
    want['take-part.html'] = take_part(line)
    for i, r in enumerate(all_rows):
        want['chapters/%s.html' % r[2]] = chapter(i, all_rows, pages, line)
    heads = {path: new for path, _, new in release_times.headings()}
    for p in sorted(DOCS.glob('*.html')):
        s = p.read_text(encoding='utf-8')
        s = heads.get('docs/' + p.name, s)
        if p.name not in ('404.html', 'take-part.html'):
            if len(NAV.findall(s)) != 1:
                sys.exit('docs/%s: the menu is not there once' % p.name)
            want[p.name] = EDITION.sub(line, NAV.sub(lambda m: menu(p.name), s))
    behind = []
    for path, now, new in release_times.headings():   # the times of the releases in the change log; those of docs/history.html are in want
        if now != new and not path.startswith('docs/'):
            behind.append(path + ': a heading does not have the time of the release')
            if write:
                (ROOT / path).write_text(new, encoding='utf-8')
    for name, s in want.items():
        p = DOCS / name
        if not p.exists() or p.read_text(encoding='utf-8') != s:
            behind.append('docs/%s is behind the repository' % name)
            if write:
                p.parent.mkdir(exist_ok=True)
                p.write_text(s, encoding='utf-8')
    extra = sorted(p.name for p in (DOCS / 'chapters').glob('*.html') if 'chapters/' + p.name not in want)
    if extra:
        sys.exit('docs/chapters/ has pages without a chapter: %s. Leave a page there that leads on, outside this folder, or take them out by hand.' % ', '.join(extra))
    return behind
