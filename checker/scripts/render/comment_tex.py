"""A non-expanding mathematical TeX grammar for comments exported to print.

TeX's file-access settings do not constrain every engine (openin_any is a no-op
in TeX Live 2026), and Lua can read files too. Only fixed mathematical commands
are admitted here: no definitions, token construction, catcode changes or Lua.
The generated preamble and installed TeX packages remain trusted code.
"""

from __future__ import annotations

import re
from typing import Final, NoReturn


class CommentMathError(ValueError):
    """A comment's TeX is outside the mathematical grammar allowed in print."""


# These commands typeset their arguments; none executes them as another language,
# constructs control sequences, defines macros, changes catcodes or opens files.
# Unknown commands fail closed, including commands added by future TeX packages.
# ensuremath also wraps Unicode scripts and mathematical symbols positioned in text.
_COMMANDS: Final = frozenset("""
    alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa
    varkappa lambda mu nu xi pi varpi rho varrho sigma varsigma tau upsilon phi
    varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega
    aleph beth gimel daleth ell hbar imath jmath wp Re Im partial nabla infty
    forall exists nexists neg lnot land wedge lor vee top bot emptyset varnothing
    in notin ni owns subset subseteq supset supseteq subsetneq supsetneq
    nsubseteq nsupseteq cap cup setminus smallsetminus complement
    lt gt le leq ge geq neq ne equiv sim simeq approx asymp cong propto
    ll gg prec preceq succ succeq parallel nparallel perp mid nmid models vdash
    dashv Vdash Vvdash colon coloneqq doteq triangleq trianglelefteq trianglerighteq
    to mapsto gets rightarrow leftarrow leftrightarrow Rightarrow Leftarrow
    Leftrightarrow longrightarrow longleftarrow longleftrightarrow Longrightarrow
    Longleftarrow Longleftrightarrow implies impliedby iff hookrightarrow
    hookleftarrow twoheadrightarrow twoheadleftarrow uparrow downarrow updownarrow
    Uparrow Downarrow Updownarrow nearrow searrow swarrow nwarrow
    cdot times div ast star circ bullet oplus ominus otimes oslash odot
    pm mp circledast bigcirc diamond triangle bigtriangleup bigtriangledown
    sum prod coprod int iint iiint oint bigcup bigcap bigoplus bigotimes
    bigvee bigwedge biguplus bigsqcup uplus sqcup sqcap
    frac dfrac tfrac binom dbinom tbinom sqrt overline underline
    hat widehat tilde widetilde bar vec dot ddot dddot breve check acute grave
    overbrace underbrace overset underset stackrel substack
    mathrm mathit mathbf mathbb mathcal mathscr mathfrak mathsf mathtt mathnormal
    boldsymbol text textnormal textrm textit textbf textsf texttt emph ensuremath
    operatorname mathop mathord mathbin mathrel mathopen mathclose mathpunct
    sin cos tan cot sec csc arcsin arccos arctan sinh cosh tanh coth
    log ln exp lim limsup liminf sup inf max min det dim ker hom gcd Pr arg deg
    mod bmod pmod pod
    left right middle big Big bigg Bigg bigl bigr Bigl Bigr biggl biggr Biggl Biggr
    langle rangle lvert rvert lVert rVert vert Vert lceil rceil lfloor rfloor
    lbrace rbrace backslash prime ldots cdots vdots ddots dots dotsc dotsb dotsm
    dotsi dotso surd angle measuredangle sphericalangle triangle square Box
    quad qquad enspace thinspace medspace thickspace negthinspace
    displaystyle textstyle scriptstyle scriptscriptstyle limits nolimits
    phantom hphantom vphantom smash hline
""".split())
_SYMBOLS: Final = frozenset(" ,;:!\\{}|_%#$&")
_ENVIRONMENTS: Final = frozenset({
    "aligned", "alignedat", "gathered", "cases", "matrix", "pmatrix", "bmatrix",
    "Bmatrix", "vmatrix", "Vmatrix", "smallmatrix", "array",
})
_CONTROL: Final = re.compile(r"\\([A-Za-z]+|[^\n])")
_ENVIRONMENT: Final = re.compile(r"\s*\{([A-Za-z]+)\}")


def validate_comment_math(tex: str) -> None:
    """Accept fixed math tokens, balanced groups and paired math environments.

    Scan every argument without expansion, including text and array preambles.
    Reject control words continued by Unicode letters and TeX's ^^ character
    decoding before emitting TeX. Callers check both the written formula and its
    positioned scripts, so transformations cannot introduce unchecked tokens.
    """
    def refuse(reason: str) -> NoReturn:
        raise CommentMathError(f"comment math is outside the permitted TeX grammar: {reason}")

    if "^^" in tex:
        refuse("^^ character decoding")
    depth = 0
    environments: list[tuple[str, int]] = []
    index = 0
    while index < len(tex):
        char = tex[index]
        if char == "\\":
            control = _CONTROL.match(tex, index)
            if control is None:
                refuse("incomplete control sequence")
            command = control[1]
            index = control.end()
            # LuaLaTeX can read Unicode letters as part of the same control word. Its letters
            # (catcode 11) include combining marks and code points newer than Python's Unicode
            # database, which str.isalpha() misses, so refuse any non-ASCII character here.
            if command.isalpha() and index < len(tex) and not tex[index].isascii():
                refuse("control word followed directly by a Unicode letter")
            if command in {"begin", "end"}:
                environment = _ENVIRONMENT.match(tex, index)
                if environment is None or environment[1] not in _ENVIRONMENTS:
                    refuse("only mathematical environments are allowed")
                name = environment[1]
                index = environment.end()
                if command == "begin":
                    environments.append((name, depth))
                elif not environments or environments.pop() != (name, depth):
                    refuse("mismatched mathematical environments")
            elif command not in _COMMANDS and command not in _SYMBOLS:
                refuse(f"unsupported command \\{command}")
        else:
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
                if depth < 0:
                    refuse("unmatched closing brace")
            elif char in "$%#" or (ord(char) < 32 and char not in "\n\r\t") or ord(char) == 127:
                refuse(f"unexpected character {char!r}")
            index += 1
    if depth or environments:
        refuse("unclosed group or mathematical environment")
