#!/usr/bin/env python3
"""Formulas for the web site: TeX, as GitHub shows it between dollar signs, into MathML, which browsers show without any script.

  python3 verification/tex_mathml.py 'V=2k'       show the MathML of one formula
  python3 verification/tex_mathml.py              run its own test

It knows the part of TeX that is listed in this file and stops at everything else, so that no formula comes out wrong unseen.
It also stops at what GitHub shows wrongly between single dollar signs: a backslash before a mark (\\, \\; \\{ \\| \\\\) and the
signs < > &. Write \\thinspace, \\quad, \\lbrace, \\rbrace, \\lVert, \\lt and \\gt. Only the standard library is used."""
import html, re, sys


class Unknown(Exception):
    pass


GREEK = dict(zip('alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa varkappa lambda mu nu xi pi rho sigma tau upsilon phi varphi chi psi omega '
                 'Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega'.split(), 'αβγδϵεζηθϑικϰλμνξπρστυϕφχψωΓΔΘΛΞΠΣΥΦΨΩ'))
SIGN = dict(cdot='⋅', times='×', pm='±', mp='∓', le='≤', leq='≤', ge='≥', geq='≥', lt='<', gt='>', ne='≠', neq='≠', approx='≈', sim='∼', simeq='≃', equiv='≡',
            propto='∝', to='→', rightarrow='→', mapsto='↦', Rightarrow='⇒', Leftrightarrow='⇔', iff='⟺', implies='⟹', ll='≪', gg='≫', cap='∩', cup='∪', subset='⊂', subseteq='⊆',
            notin='∉', mid='∣', ldots='…', cdots='⋯', dots='…', colon=':', ast='∗', star='⋆', circ='∘', uparrow='↑', downarrow='↓', wedge='∧', vee='∨', perp='⊥', setminus='∖')
SIGN['in'] = '∈'
LETTER = dict(infty='∞', partial='∂', nabla='∇', ell='ℓ', emptyset='∅', forall='∀', exists='∃', prime='′')
LARGE = dict(sum='∑', prod='∏', int='∫', bigcup='⋃', bigcap='⋂')
NAME = 'exp log ln max min sup inf lim limsup liminf sin cos tan tanh sinh cosh arctan det Pr arg sgn'.split()
UNDER = ('max', 'min', 'sup', 'inf', 'lim', 'limsup', 'liminf', 'Pr')   # in a formula on its own line the limits stand below
FENCE = {'(': '(', ')': ')', '[': '[', ']': ']', '|': '|', '.': '', 'lbrace': '{', 'rbrace': '}', 'langle': '⟨', 'rangle': '⟩', 'lvert': '|', 'rvert': '|', 'lVert': '‖', 'rVert': '‖',
         'lfloor': '⌊', 'rfloor': '⌋', 'lceil': '⌈', 'rceil': '⌉'}
SPACE = dict(thinspace='0.17em', enspace='0.5em', quad='1em', qquad='2em')
ACCENT = dict(hat='^', widehat='^', bar='¯', overline='¯', tilde='~', widetilde='~', dot='˙', ddot='¨')
BIG = {'big': '1.2em', 'Big': '1.8em', 'bigl': '1.2em', 'bigr': '1.2em', 'Bigl': '1.8em', 'Bigr': '1.8em', 'biggl': '2.4em', 'biggr': '2.4em'}
DOUBLE = dict(zip('EPRNZQ', '𝔼ℙℝℕℤℚ'))
SCRIPT = dict(zip('ABCDEFGHIJKLMNOPQRSTUVWXYZ', '𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵'))
TOKEN = re.compile(r'\s+|\\[A-Za-z]+|\d+(?:\.\d+)?|[A-Za-z]|[-+=()\[\]|,.;:!/^_{}\']')


def tokens(tex):
    out, at = [], 0
    while at < len(tex):
        m = TOKEN.match(tex, at)
        if not m:
            raise Unknown('cannot show "%s" in the formula: %s' % (tex[at:at + 2], tex))
        out.append(m[0])
        at = m.end()
    return out


class Parser:
    def __init__(self, tex, display):
        self.tex, self.t, self.i, self.display = tex, tokens(tex), 0, display

    def stop(self, what):
        raise Unknown('%s in the formula: %s' % (what, self.tex))

    def look(self):
        while self.i < len(self.t) and self.t[self.i].isspace():
            self.i += 1
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        x = self.look()
        if x is None:
            self.stop('something is missing at the end')
        self.i += 1
        return x

    def raw(self):
        """The text of a {group}, with its spaces, for \\text and the letters of other alphabets."""
        if self.take() != '{':
            self.stop('a { is missing')
        out = ''
        while self.i < len(self.t) and self.t[self.i] != '}':
            if self.t[self.i][0] in '\\{^_':
                self.stop('only plain words can stand in \\text or \\mathrm')
            out += self.t[self.i]
            self.i += 1
        self.take()
        if not out.strip():
            self.stop('an empty group')
        return out

    def row(self, end):
        out = []
        while self.look() != end:
            if self.look() is None or self.look() in ('}', '\\right'):
                self.stop('"%s" is not where it should be' % (self.look() or end))
            x, before = self.look(), self.t[self.i - 1] if out else None
            if x[1:] in NAME + ['operatorname'] and before and (before.isalnum() or before in (')', ']', '}') or before[1:] in GREEK):
                out.append('<mspace width="0.17em"></mspace>')
            if x in '+-' and (before is None or before in ('(', '[', '=', ',') or before[1:] in SIGN or before[1:] in FENCE):   # a sign and no sum
                self.take()
                out.append('<mo form="prefix">%s</mo>' % {'-': '−'}.get(x, x))
                continue
            out.append(self.scripts())
        if end:
            self.take()
        return out[0] if len(out) == 1 else '<mrow>%s</mrow>' % ''.join(out)

    def group(self):
        if self.look() != '{':
            self.stop('a { is missing')
        self.take()
        if self.look() == '}':
            self.stop('an empty group')
        return self.row('}')

    def script(self):
        x = self.look()
        if x == '{':
            return self.group()
        if x is None or x in ('^', '_', '}', '\\frac', '\\sqrt') or len(x) > 1 and x[0].isdigit():
            self.stop('put braces round what stands after ^ or _')
        return self.atom()[0]

    def scripts(self):
        base, limits = self.atom()
        low = high = None
        while self.look() in ('^', '_', "'"):
            x = self.take()
            if x == '_':
                low = self.script() if low is None else self.stop('two lower marks')
            elif high is not None:
                self.stop('two upper marks')
            elif x == '^':
                high = self.script()
            else:
                n = 1
                while self.look() == "'":
                    n += bool(self.take())
                high = '<mo>%s</mo>' % ('′' * n)
        if low is None and high is None:
            return base
        kind = ('munder', 'mover', 'munderover') if limits and self.display else ('msub', 'msup', 'msubsup')
        tag = kind[2] if low and high else kind[0] if low else kind[1]
        return '<%s>%s%s%s</%s>' % (tag, base, low or '', high or '', tag)

    def fence(self):
        x = self.take().lstrip('\\')
        if x not in FENCE:
            self.stop('"%s" is no bracket' % x)
        return FENCE[x]

    def atom(self):
        """(MathML, whether limits stand below and above it)"""
        x = self.take()
        if x == '{':
            self.i -= 1
            return self.group(), False
        if x[0].isdigit():
            return '<mn>%s</mn>' % x, False
        if x.isalpha():
            return '<mi>%s</mi>' % x, False
        if x in '()[]|':
            return '<mo stretchy="false">%s</mo>' % x, False
        if x[0] != '\\':
            if x in '^_}':
                self.stop('"%s" is not where it should be' % x)
            return '<mo>%s</mo>' % {'-': '−'}.get(x, x), False
        n = x[1:]
        if n in GREEK:
            return '<mi%s>%s</mi>' % (' mathvariant="normal"' if n[0].isupper() else '', GREEK[n]), False
        if n in LETTER:
            return '<mi mathvariant="normal">%s</mi>' % LETTER[n], False
        if n in SIGN:
            return '<mo>%s</mo>' % html.escape(SIGN[n]), False
        if n in LARGE:
            return '<mo%s>%s</mo>' % (' largeop="true"' if self.display else '', LARGE[n]), n != 'int'
        if n in NAME:
            return self.name(n), n in UNDER
        if n in SPACE:
            return '<mspace width="%s"></mspace>' % SPACE[n], False
        if n in FENCE:
            return '<mo stretchy="false" lspace="0" rspace="0">%s</mo>' % FENCE[n], False
        if n in BIG:
            return '<mo stretchy="true" minsize="%s" maxsize="%s">%s</mo>' % (BIG[n], BIG[n], self.fence()), False
        if n == 'left':
            a = self.fence()
            inner = self.row('\\right')
            return '<mrow><mo stretchy="true">%s</mo>%s<mo stretchy="true">%s</mo></mrow>' % (a, inner, self.fence()), False
        if n in ('frac', 'tfrac', 'dfrac'):
            a = self.group()
            return '<mfrac%s>%s%s</mfrac>' % (dict(frac='', tfrac=' displaystyle="false"', dfrac=' displaystyle="true"')[n], a, self.group()), False
        if n == 'sqrt':
            return '<msqrt>%s</msqrt>' % self.group(), False
        if n in ACCENT:
            return '<mover accent="true">%s<mo stretchy="%s">%s</mo></mover>' % (self.group(), 'true' if n in ('overline', 'widehat', 'widetilde') else 'false', ACCENT[n]), False
        if n == 'text':
            return '<mtext>%s</mtext>' % self.raw().replace(' ', '\u00a0'), False
        if n == 'operatorname':
            return self.name(self.raw()), False
        if n == 'mathrm':
            return '<mi mathvariant="normal">%s</mi>' % self.raw(), False
        if n in ('mathbb', 'mathcal'):
            letter = self.raw()
            table = DOUBLE if n == 'mathbb' else SCRIPT
            return ('<mi mathvariant="normal">%s</mi>' % table[letter], False) if letter in table else self.stop('no such letter in \\' + n)
        self.stop('\\%s is not known' % n)

    def name(self, n):
        n = {'limsup': 'lim sup', 'liminf': 'lim inf'}.get(n, n)
        near = self.look()
        space = '<mspace width="0.17em"></mspace>' if near and (near.isalnum() or near[1:] in GREEK or near in ('\\frac', '\\mathbb')) else ''
        return ('<mrow><mi mathvariant="normal">%s</mi>%s</mrow>' if space else '<mi mathvariant="normal">%s</mi>%s') % (n, space)


def mathml(tex, display=False):
    p = Parser(tex.strip(), display)
    if not p.t:
        raise Unknown('an empty formula')
    body = p.row(None)
    return '<math%s alttext="%s">%s</math>' % (' display="block"' if display else '', html.escape(' '.join(tex.split())), body)


def test():
    x = re.sub(r'<math[^>]*>|</math>', '', mathml(r'V=2k'))
    assert x == '<mrow><mi>V</mi><mo>=</mo><mn>2</mn><mi>k</mi></mrow>', x
    x = re.sub(r'<math[^>]*>|</math>', '', mathml(r'\frac{\sigma_z^{2}}{2}'))
    assert x == '<mfrac><msubsup><mi>σ</mi><mi>z</mi><mn>2</mn></msubsup><mn>2</mn></mfrac>', x
    assert '<munder>' in mathml(r'\max_{t} x', True) and '<msub>' in mathml(r'\max_{t} x')
    for bad in (r'a\,b', r'\{a\}', 'a<b', r'\foo', '{a', 'a}', r'\frac{1}', 'x^', 'x^^2', 'x_1_2', '', r'\left( a', 'x^12', r'a & b', r'\text{}', 'é', r'\sqrt 2', r'\right)'):
        try:
            mathml(bad)
        except Unknown:
            continue
        sys.exit('should have stopped at: ' + bad)
    print('tex_mathml: test passed')


if __name__ == '__main__':
    print(mathml(sys.argv[1])) if len(sys.argv) > 1 else test()
