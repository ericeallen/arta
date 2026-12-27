"""A non-expanding mathematical TeX grammar for what an author exports to print: comments and a table's rows.

TeX's file-access settings do not constrain every engine (openin_any is a no-op
in TeX Live 2026, and an older LuaLaTeX does not start with its strictest value),
and Lua can read files too. Only fixed mathematical commands are admitted here:
no definitions, token construction, catcode changes or Lua.
The generated preamble and installed TeX packages remain trusted code.
"""

from __future__ import annotations

import re
from typing import Final


class CommentMathError(ValueError):
    """An author's TeX is outside the mathematical grammar allowed in print."""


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
# What a row of a table may print besides. To TeX each of the signs is a character, so none of them reads a file. They are
# all that both typesetters know by a name; any other sign can be written as itself.
_ROW_SIGNS: Final = frozenset("""
    amalg Angstrom approxeq arceq astrosun backcong backdprime backprime backsim backsimeq backtrprime barcap barcup
    barvee barwedge Bbbk because between bigcupdot bigodot bigsqcap bigstar bigtimes blackhourglass blacktriangle
    blacktriangledown blacktriangleleft blacktriangleright bowtie boxast boxbox boxcircle boxdot boxminus boxplus
    boxtimes Bumpeq bumpeq Cap capbarcup capdot capovercup cdotp checkmark circeq circledcirc circleddash
    circledequal circledparallel circledvert circlehbar closedvarcap closedvarcup clubsuit Coloneq coloneq
    concavediamond concavediamondtickleft concavediamondtickright Cup cupovercap curlyeqprec curlyeqsucc curlyvee
    curlywedge curvearrowleft curvearrowright dagger ddagger diagdown diagup diameter diamondsuit divideontimes
    Doteq dotminus dotplus doublebarvee doublebarwedge downdownarrows downharpoonleft downharpoonright dprime eqcirc
    eqcolon eqdef eqeq eqeqeq eqsim eqslantgtr eqslantless equal euro fallingdotseq female fint Finv flat frown
    fullouterjoin Game geqq geqslant ggg gnapprox gneq gneqq gnsim gtrapprox gtrdot gtreqless gtreqqless gtrless
    gtrsim heartsuit hourglass hslash iiiint imageof intBar intbar intcap intclockwise intcup intercal interleave
    intlarhk intop intx invlazys Join ldotp leftarrowtail leftharpoondown leftharpoonup leftleftarrows leftmoon
    leftouterjoin leftrightarrows leftrightharpoons leftrightsquigarrow leftthreetimes leqq leqslant lessapprox
    lessdot lesseqgtr lesseqqgtr lessgtr lesssim Lleftarrow lll lnapprox lneq lneqq lnsim longmapsto looparrowleft
    looparrowright lozengeminus Lsh ltimes male maltese mapsfrom mathsterling measeq mho minusdot minusfdots
    minusrdots multimap multimapinv natural ncong ngeq ngtr nLeftarrow nleftarrow nLeftrightarrow nleftrightarrow
    nleq nless nprec nRightarrow nrightarrow nsim nsubset nsucc nsupset ntrianglelefteq ntrianglerighteq nVDash
    nVdash nvDash nvdash obar obslash odiv ogreaterthan oiiint oiint olessthan operp origof Otimes otimeshat
    pitchfork pointint precapprox preccurlyeq precnapprox precneqq precnsim precsim QED qprime questeq
    rightarrowtail rightharpoondown rightharpoonup rightleftarrows rightleftharpoons rightmoon rightouterjoin
    rightrightarrows rightsquigarrow rightthreetimes risingdotseq rppolint Rrightarrow Rsh rtimes scpolint sharp
    shuffle smashtimes smile spadesuit Sqcap Sqcup sqint sqsubset sqsubseteq sqsupset sqsupseteq sslash stareq
    Subset subseteqq subsetneqq succapprox succcurlyeq succnapprox succneqq succnsim succsim sun Supset supseteqq
    supsetneqq therefore threedotcolon triangledown triangleleft triangleminus triangleplus triangleright
    triangletimes trprime twocaps twocups typecolon upand upharpoonleft upharpoonright upuparrows varclubsuit
    varDelta vardiamondsuit varGamma varheartsuit varLambda varointclockwise varOmega varPhi varPi varPsi varSigma
    varspadesuit vartriangle vartriangleleft vartriangleright varUpsilon varXi VDash vDash Vee veebar veedot
    veedoublebar veeeq veeonvee Wedge wedgebar wedgedot wedgedoublebar wedgeonwedge wedgeq whitesquaretickleft
    whitesquaretickright wr
""".split())
# The forms and letters among them, and the places where a page may part a line (`source_math.PRINT_MARKS`).
_ROW_COMMANDS: Final = _ROW_SIGNS | frozenset("""
    mathring widecheck ddddot overleftarrow overrightarrow overleftrightarrow overleftharpoon overrightharpoon
    underleftarrow underrightarrow underleftrightarrow overparen underparen overbracket underbracket xleftarrow
    xrightarrow boxed cfrac mathinner mathstrut atop choose injlim projlim varinjlim varliminf varlimsup varprojlim
    operatornamewithlimits smallint idotsint lbrack rbrack lparen rparen lBrace rBrace lAngle rAngle llangle rrangle
    llparenthesis rrparenthesis lgroup rgroup lmoustache rmoustache ulcorner urcorner llcorner lrcorner lhd rhd
    unlhd unrhd leadsto Diamond backepsilon digamma varTheta Alpha Beta Epsilon Zeta Eta Iota Kappa Mu Nu Omicron
    Rho Tau Chi omicron upalpha upbeta upchi updelta upepsilon upeta upgamma upiota upkappa uplambda upmu upnu
    upomega upomicron upphi uppi uppsi uprho upsigma uptau uptheta upupsilon upxi upzeta not mbox pmb
    artanobreak artabreak artabreakbetween artabreakinside artabreakname
""".split())
_SYMBOLS: Final = frozenset(" ,;:!\\{}|_%#$&")
_ENVIRONMENTS: Final = frozenset({
    "aligned", "alignedat", "gathered", "cases", "matrix", "pmatrix", "bmatrix",
    "Bmatrix", "vmatrix", "Vmatrix", "smallmatrix", "array",
})
_CONTROL: Final = re.compile(r"\\([A-Za-z]+|[^\n])")
_ENVIRONMENT: Final = re.compile(r"\s*\{([A-Za-z]+)\}")


def validate_comment_math(tex: str) -> None:
    """Accept what `_fault` finds nothing wrong with. Callers check both the written formula and its
    positioned scripts, so transformations cannot introduce unchecked tokens."""
    if fault := _fault(tex, _COMMANDS, "$%#"):
        raise CommentMathError(f"comment math is outside the permitted TeX grammar: {fault}")


def row_fault(template: str) -> str | None:
    """Why print refuses the TeX of a table's row, in which a space stands for each hole; None if it only sets
    mathematics. Its words may hold a formula, `\\text{the sum of $ $}`."""
    return _fault(template, _COMMANDS | _ROW_COMMANDS, "%#")


def _fault(tex: str, commands: frozenset[str], refused: str) -> str | None:
    """What stands in `tex` besides fixed math tokens of `commands`, balanced groups and paired math environments,
    such as a character of `refused`.

    Scan every argument without expansion, including text and array preambles.
    Reject control words continued by Unicode letters and TeX's ^^ character
    decoding before emitting TeX.
    """
    if "^^" in tex:
        return "^^ character decoding"
    depth = 0
    environments: list[tuple[str, int]] = []
    index = 0
    while index < len(tex):
        char = tex[index]
        if char == "\\":
            control = _CONTROL.match(tex, index)
            if control is None:
                return "incomplete control sequence"
            command = control[1]
            index = control.end()
            # LuaLaTeX can read Unicode letters as part of the same control word. Its letters
            # (catcode 11) include combining marks and code points newer than Python's Unicode
            # database, which str.isalpha() misses, so refuse any non-ASCII character here.
            if command.isalpha() and index < len(tex) and not tex[index].isascii():
                return "control word followed directly by a Unicode letter"
            if command in {"begin", "end"}:
                environment = _ENVIRONMENT.match(tex, index)
                if environment is None or environment[1] not in _ENVIRONMENTS:
                    return "only mathematical environments are allowed"
                name = environment[1]
                index = environment.end()
                if command == "begin":
                    environments.append((name, depth))
                elif not environments or environments.pop() != (name, depth):
                    return "mismatched mathematical environments"
            elif command not in commands and command not in _SYMBOLS:
                return f"unsupported command \\{command}"
        else:
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
                if depth < 0:
                    return "unmatched closing brace"
            elif char in refused or (ord(char) < 32 and char not in "\n\r\t") or ord(char) == 127:
                return f"unexpected character {char!r}"
            index += 1
    if depth or environments:
        return "unclosed group or mathematical environment"
    return None
