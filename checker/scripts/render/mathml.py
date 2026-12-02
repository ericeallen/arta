"""TeX to MathML, by Temml under node, every formula of a page in one call.

MathML, not KaTeX's HTML, because the page must read with no script and no web font: a sandboxed
document host serves a page under `Content-Security-Policy: sandbox; default-src 'none'`, and a VS
Code webview is as strict. Safari, WebKit on the iPhone, and Chromium (VS Code) lay MathML out
natively with the system's math font. Temml is installed beside this file by `npm ci`.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final

BRIDGE: Final = Path(__file__).with_name("mathml")
SCRIPT: Final = BRIDGE / "tex_to_mathml.mjs"
TEMML_CSS: Final = BRIDGE / "node_modules" / "temml" / "dist" / "Temml-Local.css"


# Temml keeps an upright run of letters as one word, but with an underscore in it sets every letter
# apart, tighter than the camelCase name beside it. LaTeX has no such fault.
_UPRIGHT_WITH_UNDERSCORE: Final = re.compile(r"\\mathrm\{([^{}]*\\_[^{}]*)\}")


def _temml_names(tex: str) -> str:
    """`tex` with each part of a snake_case name its own upright run, Temml then setting it whole."""
    return _UPRIGHT_WITH_UNDERSCORE.sub(
        lambda name: r"\_".join(r"\mathrm{" + part + "}" if part else "" for part in name[1].split(r"\_")),
        tex)


@dataclass(frozen=True)
class Request:
    tex: str
    display: bool


@dataclass(frozen=True)
class Converted:
    """A formula's MathML, or why Temml could not read its TeX."""
    mathml: str | None
    error: str | None


class BridgeMissing(RuntimeError):
    pass


def _check_bridge() -> str:
    node = shutil.which("node")
    if node is None:
        raise BridgeMissing("the renderer needs node (https://nodejs.org) for Temml")
    if not (BRIDGE / "node_modules" / "temml").is_dir():
        raise BridgeMissing(f"Temml is not installed: run `npm ci` in {BRIDGE}")
    return node


def to_mathml(requests: Sequence[Request]) -> list[Converted]:
    """Each request's MathML, in order; a formula Temml cannot read gets its error."""
    if not requests:
        return []
    node = _check_bridge()
    payload = json.dumps([{"tex": _temml_names(r.tex), "display": r.display} for r in requests])
    result = subprocess.run([node, str(SCRIPT)], input=payload, capture_output=True, text=True,
                            cwd=BRIDGE, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"Temml failed: {result.stderr.strip()}")
    answers = json.loads(result.stdout)
    if not isinstance(answers, list) or len(answers) != len(requests):
        raise RuntimeError("Temml answered a different number of formulas than it was given")
    return [Converted(a.get("mathml"), a.get("error")) for a in answers]


def temml_css() -> str:
    """Temml's stylesheet for the system's math fonts, without its `@font-face`, which a page
    with no web fonts cannot load."""
    _check_bridge()
    css = TEMML_CSS.read_text(encoding="utf-8")
    return "/* Temml-Local.css, the Temml stylesheet, is distributed under the MIT license. */\n" + re.sub(r"@font-face\s*\{[^}]*\}", "", css)
