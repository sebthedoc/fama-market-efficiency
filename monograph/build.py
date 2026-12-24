#!/usr/bin/env python3
# One command: python3 build.py            builds build/book/main.pdf and build/P1..P9/main.pdf from the one source in src/.
#              python3 build.py --parts 7  rebuilds only the listed parts against the last complete book.
# The complete book is built first; each part takes from it the numbers of what it cites in other parts, the cited
# bibliography entries, and nothing else. Front texts (front/pN.tex, pN_imports.tex, common_opening.tex,
# common_sheet.tex) are read when they exist. The complete book inputs front/pN.tex, the opening and the sheet
# itself (src/main.tex); the imports are input only in the part builds.
import re, os, sys, shutil, subprocess, tempfile, concurrent.futures as cf
from pathlib import Path
HERE = Path(__file__).resolve().parent
SRC, FRONT, PUB = HERE / 'src', HERE / 'front', HERE / 'build'
# Every run works in its own private directory and publishes the result into build/ at the end, so that two runs
# cannot write into each other's auxiliary files.
B = None  # set by main()
TITLES = {1: 'The four laws', 2: 'Strategic trade', 3: 'A market that pays all its bills', 4: 'Contracts for trading capacity',
          5: 'The cost of trading', 6: 'News that jumps', 7: 'The watched agent', 8: 'Audits and penalties', 9: 'Measurement'}
MAIN = (SRC / 'main.tex').read_text(encoding='utf-8')
PRE = MAIN[:MAIN.index('\\begin{document}')]
ENV = dict(os.environ, TEXINPUTS='.:%s:%s:' % (SRC, HERE))

def code(path):
    s = path.read_text(encoding='utf-8')
    return '\n'.join(re.sub(r'(?<!\\)%.*', '', l) for l in s.split('\n'))

def tree(path):
    """The text of a file and of everything it inputs."""
    s = code(path)
    def sub(m):
        for base in (SRC, HERE):
            p = base / (m.group(1) if m.group(1).endswith('.tex') else m.group(1) + '.tex')
            if p.exists(): return tree(p)
        return ''
    return re.sub(r'\\input\{([^}]+)\}', sub, s)

def latex(d, max_passes):
    for i in range(max_passes):
        aux = d / 'main.aux'
        before = aux.read_bytes() if aux.exists() else b''
        subprocess.run(['pdflatex', '-interaction=nonstopmode', 'main.tex'], cwd=d, env=ENV, capture_output=True)
        if i and aux.exists() and aux.read_bytes() == before: break
    return (d / 'main.log').read_text(errors='replace')

def report(name, log):
    flat = log.replace('\n', '')
    pages = re.findall(r'Output written on main\.pdf \((\d+) pages', flat)
    n = dict(errors=len(re.findall(r'(?m)^!', log)), undefined_refs=log.count('Warning: Reference'), undefined_cites=log.count('Warning: Citation'),
             multiply_defined=len(re.findall(r'Warning: Label .* multiply|multiply[- ]defined labels', log)),
             duplicate_anchors=log.count('destination with the same identifier'),
             overfull_20pt=sum(float(x) > 20 for x in re.findall(r'Overfull \\hbox \(([\d.]+)pt', log)))
    ok = bool(pages) and not any(v for k, v in n.items() if k != 'overfull_20pt')
    line = '%-5s %s pages  %s  %s' % (name, pages[-1] if pages else '?', ' '.join('%s=%d' % x for x in n.items()), 'OK' if ok else 'FAILED')
    for m in re.findall(r'(?m)^(?:! .*(?:\n.*){0,3}|LaTeX Warning: (?:Reference|Citation).*(?:\n.*)?)', log)[:6]:
        line += '\n      ' + m.replace('\n', ' | ')[:240]
    return ok, line

def aux_labels(path):
    out = {}
    for line in path.read_text(errors='replace').split('\n'):
        m = re.match(r'\\newlabel\{([^}]*)\}\{(.*)\}$', line)
        if not m: continue
        v = re.match(r'\{((?:[^{}]|\{[^{}]*\})*)\}\{([^}]*)\}', m.group(2))
        if v: out[m.group(1)] = (v.group(1), v.group(2))
    return out

def bibliography(keys):
    s = (SRC / 'main_v410.bbl').read_text(encoding='utf-8')
    i, j = s.index('\\bibitem'), s.index('\\end{thebibliography}')
    items = [x for x in re.split(r'(?m)^(?=\\bibitem)', s[i:j]) if x.strip()]
    key = lambda x: re.match(r'\\bibitem\[.*?\]\s*\{([^}]+)\}', x, re.S).group(1)
    use = [x for x in items if key(x) in keys]
    head = re.sub(r'(\\begin\{thebibliography\}\{)\d+', lambda m: m.group(1) + str(len(use)), s[:i])
    return head + ''.join(use) + s[j:], sorted(keys - {key(x) for x in use})

def part_main(n):
    opt = lambda f, wrap=False: ([] if not (FRONT / f).exists() else
                                 ['\\begin{frontnumbering}', '\\input{front/%s}' % f, '\\end{frontnumbering}'] if wrap else ['\\input{front/%s}' % f])
    title = TITLES[n]
    pre = re.sub(r'pdftitle=\{[^}]*\}', 'pdftitle={The Price of Being Right, Part %d: %s}' % (n, title), PRE)
    head = '\\markboth{\\MakeUppercase{Part %d. %s}}{}' % (n, title)
    # Order of a part: title, common opening, abstract and introduction, contents, common sheet (reference page),
    # imports, sections. Part 7 has its imports after the sections (P7 note).
    imports = opt('p%d_imports.tex' % n, True)
    if imports: imports = ['\\clearpage', '\\markboth{RESULTS USED FROM OTHER PARTS}{}'] + imports
    # front/pN_imports_after.tex: imports that no statement before the sections needs, printed after them.
    after = opt('p%d_imports_after.tex' % n, True)
    if after: after = ['\\clearpage', '\\markboth{RESULTS USED FROM OTHER PARTS}{}'] + after
    sheet = opt('common_sheet.tex', True)
    if sheet: sheet = ['\\clearpage', '\\markboth{COMMON SHEET}{}'] + sheet
    evidence = opt('p%d_evidence.tex' % n, True)
    if evidence: evidence = ['\\clearpage', '\\markboth{EVIDENCE}{}'] + evidence
    return ([pre, '\\begin{document}', '\\input{xref.tex}', '\\frontmatter', '\\setcounter{chapter}{%d}' % n, head,
             '\\begin{center}{\\large The Price of Being Right, Part %d}\\\\[6pt]{\\LARGE %s}\\\\[10pt]Sebastian Sonntag\\end{center}' % (n, title)]
            + opt('common_opening.tex', True) + opt('p%d.tex' % n, True)
            + ['\\clearpage', '\\setcounter{tocdepth}{1}', '\\tableofcontents'] + sheet + ([] if n == 7 else imports)
            + ['\\mainmatter', '\\setpart{%d}' % n, head, '\\input{parts/p%d}' % n]
            + (imports if n == 7 else []) + after + evidence + ['\\backmatter', '\\hypertarget{elsewhere}{}', '\\input{part.bbl}', '\\end{document}', ''])

def build_part(n, book):
    d = B / ('P%d' % n); d.mkdir(parents=True, exist_ok=True)
    (d / 'part.bbl').write_text('', encoding='utf-8')
    (d / 'xref.tex').write_text('', encoding='utf-8')
    (d / 'main.tex').write_text('\n'.join(part_main(n)), encoding='utf-8')
    text = tree(d / 'main.tex')
    body = text[text.index('\\begin{document}'):]
    own = set(re.findall(r'\\label\{([^}]*)\}', body))
    used = {l.strip() for m in re.finditer(r'\\(?:eq|page|name|auto)?ref\*?\{([^}]*)\}|\\hyperref\[([^\]]*)\]|\\begin\{imported\}\{[^}]*\}\{([^}]*)\}', body)
            for l in (m.group(1) or m.group(2) or m.group(3)).split(',')}
    ext = [l for l in sorted(used - own) if l in book]
    (d / 'xref.tex').write_text(''.join('\\expandafter\\gdef\\csname r@%s\\endcsname{{%s}{%s}{}{elsewhere}{}}\n' % (l, *book[l]) for l in ext), encoding='utf-8')
    keys = {k.strip() for m in re.finditer(r'\\cite[a-z]*\*?(?:\[[^\]]*\])*\{([^}]*)\}', body) for k in m.group(1).split(',')}
    bbl, nokey = bibliography(keys)
    (d / 'part.bbl').write_text(bbl, encoding='utf-8')
    for f in ('main.aux', 'main.toc', 'main.out'): (d / f).unlink(missing_ok=True)
    ok, line = report('P%d' % n, latex(d, 4))
    other = sorted({book[l][0].split('.')[0] for l in ext})
    return ok and not nokey, line + '  [cites %d results elsewhere, in %s]%s' % (len(ext), ' '.join(other), ('  MISSING BIB %s' % nokey) if nokey else '')

def publish(name):
    """Copy one finished build into build/<name>, each file replaced in one step."""
    to = PUB / name; to.mkdir(parents=True, exist_ok=True)
    for f in (B / name).iterdir():
        if f.is_file():
            t = to / ('.%s.%d' % (f.name, os.getpid())); shutil.copyfile(f, t); os.replace(t, to / f.name)

def main():
    global B
    B = Path(tempfile.mkdtemp(prefix='parts-build-'))
    only = [int(x) for x in sys.argv[sys.argv.index('--parts') + 1:]] if '--parts' in sys.argv else None
    d = B / 'book'; d.mkdir(parents=True, exist_ok=True)
    good = True
    if only is None:
        (d / 'main.tex').write_text(MAIN, encoding='utf-8')
        good, line = report('book', latex(d, 5)); print(line, flush=True)
        publish('book')
    else:
        shutil.copyfile(PUB / 'book' / 'main.aux', d / 'main.aux')
    book = aux_labels(d / 'main.aux')
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS', '4'))) as ex:
        ns = only or list(TITLES)
        for n, (ok, line) in zip(ns, ex.map(lambda n: build_part(n, book), ns)):
            print(line, flush=True); good &= ok
            publish('P%d' % n)
    if good: shutil.rmtree(B)
    else: print('private build directory kept:', B)
    sys.exit(0 if good else 1)

if __name__ == '__main__': main()
