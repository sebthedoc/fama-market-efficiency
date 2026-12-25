#!/usr/bin/env python3
"""make_work_claims.py: writes ../claims_works.json, the register of the numbered statements of works 7 and 8.

Everything is read from the sources: the statements word for word, the numbers from common/labels.tex (a statement without a
label gets the number after the one before it), and the evidence from the marks. In work 7 it is the first mark in the
statement or in the text right after it. In work 8 the word `Computed result' stands before what was computed, and
theorems, propositions, lemmas and corollaries have a proof. Run it again after a change of the text."""
import json, pathlib, re
here = pathlib.Path(__file__).resolve().parent
num = dict(((m[1], m[2]), m[3]) for m in re.finditer(r'lab@(W\d)@([^\\]+)\\endcsname\{([^}]*)\}', (here / 'common/labels.tex').read_text()))
WORKS = [('W7', 'w7-visible', 'How long can a mistake last that everybody sees?', 'how-long-can-a-mistake-last-v43.0.pdf'),
         ('W8', 'w8-kept', 'Results kept from the workshop', 'results-kept-from-the-workshop-v43.0.pdf')]
KIND = dict(theorem='theorem', proposition='proposition', lemma='lemma', corollary='corollary', definition='definition', note='remark', numres='computed result')
MARK = {'proved': 'proved', 'derived': 'derived, convergence not proved', 'computed': 'computed', 'argued': 'argued'}
recs = []
for w, d, title, pdf in WORKS:
    main = re.sub(r'(?<!\\)%.*', '', (here / d / 'main.tex').read_text())
    sec, count, app = 0, 0, False
    for cmd in re.finditer(r'\\appendix|\\input\{(sections/[^}]*)\}', main):
        if cmd[1] is None: sec, app = 0, True; continue
        t = (here / d / (cmd[1] + '.tex')).read_text()
        for m in re.finditer(r'\\section\{|\\begin\{(%s)\}(?:\[((?:[^\[\]]|\[[^\]]*\])*)\])?' % '|'.join(KIND), t):
            if not m[1]:
                sec, count = sec + 1, 0
                i, n = m.end(), 1
                while n: n += (t[i] == '{') - (t[i] == '}'); i += 1
                name = re.sub(r'\s+', ' ', t[m.end():i - 1]); continue
            count += 1
            end = t.index('\\end{%s}' % m[1], m.end())
            body = t[m.end():end]
            lab = re.search(r'\\label\{([^}]*)\}', body)
            first = re.match(r'\s*\\label\{([^}]*)\}', body)
            here_no = '%s.%d' % (chr(64 + sec) if app else sec, count)
            if first and num[w, first[1]] != here_no: raise SystemExit('%s %s is %s and not %s' % (w, first[1], num[w, first[1]], here_no))
            if w == 'W8': ev = {'numres': 'computed', 'note': 'remark', 'definition': 'definition'}.get(m[1], 'proved')
            elif m[1] == 'definition': ev = 'definition'
            else:
                after = t[end + len(m[1]) + 6:]
                proof = re.match(r'\s*\\begin\{proof\}', after)
                near = re.search(r'\\(proved|derived|computed|argued)\b', body) or re.match(r'\s*\\(proved|derived|computed|argued)\b', after)
                ev = MARK[near[1]] if near else 'proved' if proof else None
                if ev is None: raise SystemExit('no mark and no proof: %s %s' % (w, here_no))
            body = body[first.end():] if first else body
            recs.append(dict(id=first[1] if first else '%s-%s' % (w, here_no), work=int(w[1]), number=here_no, kind=KIND[m[1]], title=re.sub(r'\s+', ' ', m[2] or ''),
                             section=name, evidence=ev, statement_latex=re.sub(r'\s+', ' ', body).strip()))
out = {'edition': 'v43.0', 'works': {str(int(w[1])): dict(title=t, file='how-wrong/' + p, source='how-wrong/works/' + d) for w, d, t, p in WORKS},
       'scope': 'The numbered statements of works 7 and 8, word for word in LaTeX. The other companion works and the record have no register.',
       'evidence_classes': {'proved': 'a proof is given in the work, checked by an AI reader that had not written it; not human peer review and not checked in Lean',
                            'computed': 'found by a program for the cases named; not a theorem', 'definition': 'a definition', 'remark': 'a remark; what it rests on is said in it'},
       'counts': {}, 'records': recs}
for r in recs: out['counts'].setdefault(str(r['work']), {}).setdefault(r['evidence'], 0); out['counts'][str(r['work'])][r['evidence']] += 1
(here.parent / 'claims_works.json').write_text(json.dumps(out, indent=1, ensure_ascii=False) + '\n')
print('claims_works.json:', len(recs), out['counts'])
