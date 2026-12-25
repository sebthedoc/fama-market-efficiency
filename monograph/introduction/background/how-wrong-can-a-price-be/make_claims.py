#!/usr/bin/env python3
"""make_claims.py SRC_DIR [OUT.json]: the claims register of the text, read from its own marks.

Every mark [known: source], [ours: place], [argued: place] or [open] in ch*.tex becomes one entry: the sentence before the mark,
the section, and the source or place. Run again after any change of the text. The statements are cut from the
TeX by rule; read them before publishing."""
import json, pathlib, re, sys


LEANS = re.compile(r'(It|They|That|that|This|These|Then|And|While|By|In the same way|He|She|Some of them|Their|'
                   r'The formula|A finite|The other side)\b')
# entries whose words or source cannot be cut by rule: (opening of the statement, field, value)
BY_HAND = [
    ('The marks for all four are', 'statement', 'The four laws of the table in this section (how large the error must be '
     'to pay the bills, how much effort accuracy takes, who comes to do the work, how much can be earned) are proved in '
     'this work, at the places named in the table.'),
    ('It belongs to a contract', 'statement', 'The level 2k of the error under open competition belongs to a contract: '
     'if trading capacity is paid for in another way than by a rent, the constant changes.'),
    ('It means that in such markets', 'statement', 'Where a few patient traders can answer each other, knowing the costs is '
     'not enough: the error also depends on what the traders expect of each other. Which of the outcomes real markets '
     'choose is open.'),
    ('In most of the four counties', 'statement', 'In most of the four counties that were surveyed, house prices rose '
     'again in 2012.'),
    ('that cheap knowledge can drive', 'statement', 'That cheap knowledge can drive the uninformed out of a market is in '
     'Fishman and Parker 2015, and the circle of better information and thinner trade in Mendelson and Tunca 2004.'),
    ('They have the floor as well', 'statement', 'The approximate equilibria that exist under an upper limit on orders have '
     'the floor that news with jumps leaves as well, if the charge on an order is small, the view is long and the limit is '
     'not too low.'),
    ('This is the paradox of Grossman', 'source', 'Grossman and Stiglitz 1980; Kyle 1985'),
]


def braces(s, i):
    """content of the {...} that opens at s[i], and the index after it"""
    d = 0
    for j in range(i, len(s)):
        d += {'{': 1, '}': -1}.get(s[j], 0)
        if d == 0:
            return s[i + 1:j], j + 1
    raise ValueError('unbalanced: ' + s[i:i + 60])


def main():
    src = pathlib.Path(sys.argv[1])
    main_tex = (src / 'crystal.tex').read_text()
    order = re.findall(r'\\input\{(ch\w+)\}', main_tex)
    bib = {}
    for e in re.split(r'\n(?=@)', (src / 'crystal.bib').read_text()):
        k = re.match(r'@\w+\{([^,]+),', e)
        au = re.search(r'author\s*=\s*\{(.*?)\},?\s*(?=\w+\s*=|\}\s*$)', e, re.S)
        yr = re.search(r'year\s*=\s*\{?(\d{4})', e)
        if k:
            names = [a.split(',')[0].strip() for a in re.split(r'\s+and\s+', au.group(1))] if au else [k.group(1)]
            names = [re.sub(r'\{?\\[^a-zA-Z{]\{?(\w)\}?\}?', r'\1', n).replace('{', '').replace('}', '') for n in names]
            who = names[0] + ' and ' + names[1] if len(names) == 2 else names[0] + (' and others' if len(names) > 2 else '')
            bib[k.group(1)] = '%s %s' % (who, yr.group(1) if yr else '')
    texts = [(n, re.sub(r'(?<!\\)%.*', '', (src / (n + '.tex')).read_text())) for n in order]
    labels, sec, sub = {}, 0, 0
    for n, t in texts:
        for m in re.finditer(r'\\(section|subsection)\{|\\label\{([^}]*)\}', t):
            if m.group(1) == 'section':
                sec, sub = sec + 1, 0
            elif m.group(1):
                sub += 1
            else:
                labels[m.group(2)] = '%d.%d' % (sec, sub) if sub else str(sec)

    def plain(s):
        maths = []

        def keep(m):  # formulas stay as TeX, between dollar signs, untouched by what follows
            maths.append('$' + ' '.join(m.group(m.lastindex).split()) + '$')
            return ' \x00%d\x00 ' % (len(maths) - 1)
        s = re.sub(r'\\label\{[^}]*\}', '', s)
        s = re.sub(r'\\begin\{(equation\*?)\}(.*?)\\end\{\1\}|\\\[(.*?)\\\]|\$([^$]+)\$',
                   lambda m: keep(m), s, flags=re.S)
        cite = lambda m: ', '.join(bib.get(k.strip(), k.strip()) for k in m.group(3).split(','))
        names = cite
        # \citeyear and \citeyearpar follow a name in the sentence: give the year only
        cite = lambda m: names(m) if m.group(1) not in ('year', 'yearpar') else \
            ('(%s)' if m.group(1) == 'yearpar' else '%s') % ', '.join(bib.get(k.strip(), k.strip()).split()[-1] for k in m.group(3).split(','))
        s = re.sub(r'\\cite(alt|alp|t|p|author|yearpar|year)?\*?((?:\[[^\]]*\])*)\{([^}]*)\}', cite, s)
        s = re.sub(r'\\(?:eq)?ref\{([^}]*)\}', lambda m: labels.get(m.group(1), '?'), s)
        s = re.sub(r'\\(label|vspace|setlength)\{[^}]*\}', '', s)
        s = re.sub(r'\\(begin|end)\{[^}]*\}(\[[^\]]*\]|\{[^}]*\})*', ' ', s)
        s = re.sub(r'\\(emph|textit|textsf|textbf|footnote|text|mathrm|textsc)\{', '{', s)
        s = s.replace('\\%', '%').replace('\\&', '&').replace('~', ' ').replace('``', '"').replace("''", '"')
        s = re.sub(r'\\(midrule|toprule|bottomrule|item|noindent|smallskip|medskip|endhead|centering|small)\b', ' ', s)
        s = s.replace(' & ', ': ').replace('\\\\', ' ')
        s = s.replace('{', '').replace('}', '')
        s = re.sub(r'\s+', ' ', s).strip(' .;:,')
        return re.sub(r'\x00(\d+)\x00', lambda m: maths[int(m.group(1))], s) + '.'

    recs, sec, sub, title = [], 0, 0, ''
    for n, t in texts:
        prev = 0
        for m in re.finditer(r'\\(section|subsection)\{|\\(known|ours|argued|openw)\{|\\open\b', t):
            if m.group(1):
                title, prev = braces(t, m.end() - 1)
                sec, sub = (sec + 1, 0) if m.group(1) == 'section' else (sec, sub + 1)
                continue
            mark = {'known': 'known', 'ours': 'ours', 'argued': 'argued', 'openw': 'open', None: 'open'}[m.group(2)]
            note, end = braces(t, m.end() - 1) if m.group(2) else ('', m.end())
            before = t[prev:m.start()]
            prev = end
            # the row, item or paragraph that the mark closes; a short piece is joined to the one before it
            parts = [p for p in re.split(r'\n\s*\n|\\\\|\\item\b|\\midrule|\\toprule|\\endhead', before) if p.strip()]
            piece = parts[-1] if parts else before
            sents = [x for x in re.split(r'(?<=[.?!])\s+(?=[A-Z\\])', piece.strip()) if plain(x) != '.']
            st = ''
            while sents and (len(st) < 60 or LEANS.match(st)):  # not to open on a word with nothing to point at
                st = (sents.pop() + ' ' + st).strip()
            if len(st) < 25:  # several marks on one statement
                st = ' '.join(x for x in (recs[-1]['statement'] if recs else '', st) if x)
            r = {'id': '%s-%03d' % (mark, sum(x['mark'] == mark for x in recs) + 1), 'mark': mark,
                 'section': '%d.%d' % (sec, sub) if sub else str(sec), 'section_title': plain(title).rstrip('.'),
                 'statement': plain(st)}
            if re.match(r'(same|both)\b', note):  # "same" points back; "both" at the works cited just before
                cited = [k.strip() for g in re.findall(r'\\cite\w*\*?(?:\[[^\]]*\])*\{([^}]*)\}', piece) for k in g.split(',')]
                earlier = next((x['source'] for x in reversed(recs) if x['mark'] == 'known' and 'source' in x), '')
                n = 2 if note.startswith('both') else 1
                who = '; '.join(dict.fromkeys(bib.get(k, k) for k in cited[-n:])) if cited else earlier
                note = re.sub(r'^(same|both)', who.replace('\\', ''), note) if who else note
            if note:
                r['source' if mark == 'known' else 'place' if mark in ('ours', 'argued') else 'note'] = plain(note).rstrip('.')
            for start, field, value in BY_HAND:
                if r['statement'].startswith(start) or (field == 'source' and start in r['statement']):
                    r[field] = value
            recs.append(r)
    out = {'edition': 'v42.0', 'document': 'How wrong can a price be?',
           'scope': 'The statements of the text that carry a mark, chapter by chapter. The appendices and the books have '
                    'their own numbered statements. "documented" and "guess" in the text are not claims of this register.',
           'marks': {'known': 'found in print by others', 'ours': 'proved in this work, at the place named; checked by '
                     'AI readers, not by human referees', 'argued': 'a reasoned step that is not a proof and not an observation', 'open': 'not shown by anybody, as far as we know from the '
                     'works that we could read'},
           'counts': {k: sum(x['mark'] == k for x in recs) for k in ('known', 'ours', 'argued', 'open')}, 'records': recs}
    s = json.dumps(out, indent=1, ensure_ascii=False) + '\n'
    (pathlib.Path(sys.argv[2]).write_text(s) if len(sys.argv) > 2 else sys.stdout.write(s))
    bad = [r['id'] for r in recs if len(r['statement']) < 25 or '\\' in re.sub(r'\$[^$]*\$', '', r['statement']) or '?.' in r['statement']]
    print('claims', out['counts'], 'to look at:', bad, file=sys.stderr)


if __name__ == '__main__':
    main()
