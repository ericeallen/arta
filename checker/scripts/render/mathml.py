"""TeX to MathML, by vendored Temml 0.14.0 under Node.js, every formula of a page in one call.

MathML, not KaTeX's HTML, because the page must read with no script and no web font: a sandboxed
document host serves a page under `Content-Security-Policy: sandbox; default-src 'none'`, and a VS
Code webview is as strict. Safari, WebKit on the iPhone, and Chromium (VS Code) lay MathML out
natively with the system's math font. Temml 0.14.0 is vendored beside this file (no npm needed).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from typing import Final

TEMML_VERSION: Final = "0.14.0"
TEMML_TARBALL_SHA512: Final = (
    "sha512-tz1LW/5IZpThK8c7ZpdTSH/n56eAj+ThirLieErtKxYC3EKCIiB4sKdRUehAgH+fQmvIKqMfP3gqTLBdLpy9zw=="
)
MIN_NODE_VERSION: Final = (18, 13, 0)

BRIDGE: Final = Path(__file__).with_name("mathml")
SCRIPT: Final = BRIDGE / "tex_to_mathml.mjs"
VENDOR_TEMML = BRIDGE / "vendor" / "temml"

VENDOR_DIGESTS: Final[dict[str, str]] = {
    "temml.mjs": "09e55a0c364d35b8ef66be49486b90884240a7e66c463a825e096faf27b0d59d",
    "Temml-Local.css": "544f4e3fee4c36f4568e4f145fa626dc9573c5f4c96c523aadcc433c3989a239",
    "LICENSE": "12b4e5592a12baaf50637881f2cb9d66667b26b8d51a73cd8f0d6bcefe176ab6",
}


# Temml keeps an upright run of letters as one word, but with an underscore in it sets every letter
# apart, tighter than the camelCase name beside it. LaTeX has no such fault.
_UPRIGHT_WITH_UNDERSCORE: Final = re.compile(r"\\mathrm\{([^{}]*\\_[^{}]*)\}")
_NODE_VERSION_RE: Final = re.compile(r"^v?(\d+)\.(\d+)\.(\d+)\b")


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


def verify_vendored_temml() -> None:
    """Verify the vendored Temml files exist and match their pinned SHA-256 digests."""
    if not SCRIPT.is_file():
        raise BridgeMissing(f"Temml bridge script is missing: {SCRIPT}")
    for filename, expected_sha256 in VENDOR_DIGESTS.items():
        path = VENDOR_TEMML / filename
        if not path.is_file():
            raise BridgeMissing(f"vendored Temml {TEMML_VERSION} is missing: {path}")
        try:
            actual = hashlib.sha256(path.read_bytes()).hexdigest()
        except OSError as error:
            raise BridgeMissing(f"cannot read vendored Temml {TEMML_VERSION} file {path}: {error}") from error
        if actual != expected_sha256:
            raise BridgeMissing(
                f"vendored Temml {TEMML_VERSION} digest mismatch (corrupt): {path} "
                f"(expected {expected_sha256}, got {actual})"
            )


def _parse_node_version(raw: str) -> tuple[int, int, int] | None:
    match = _NODE_VERSION_RE.match(raw.strip())
    if match is None:
        return None
    return int(match.group(1)), int(match.group(2)), int(match.group(3))


def check_node() -> tuple[str, str]:
    """Return `(node_path, version_string)` for Node.js >= 18.13.0, or raise `BridgeMissing`."""
    node = shutil.which("node")
    if node is None:
        raise BridgeMissing("the renderer needs Node.js >= 18.13.0 (https://nodejs.org) for Temml")
    try:
        raw = subprocess.check_output([node, "--version"], text=True, timeout=30).strip()
    except (OSError, subprocess.SubprocessError) as error:
        raise BridgeMissing(f"cannot run node ({node}): {error}") from error
    parsed = _parse_node_version(raw)
    if parsed is None or parsed < MIN_NODE_VERSION:
        raise BridgeMissing(
            f"the renderer needs Node.js >= 18.13.0 (https://nodejs.org) for Temml; found {raw!r} at {node}"
        )
    return node, raw


def _check_bridge() -> str:
    verify_vendored_temml()
    node, _ = check_node()
    return node


def to_mathml(requests: Sequence[Request], *, timeout: int | float = 120) -> list[Converted]:
    """Each request's MathML, in order; a formula Temml cannot read gets its error."""
    if not requests:
        return []
    node = _check_bridge()
    payload = json.dumps([{"tex": _temml_names(r.tex), "display": r.display} for r in requests])
    try:
        result = subprocess.run([node, str(SCRIPT)], input=payload, capture_output=True, text=True,
                                cwd=BRIDGE, timeout=timeout, check=False)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f"Node.js did not set the formulas in {timeout} s") from error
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
    css = (VENDOR_TEMML / "Temml-Local.css").read_text(encoding="utf-8")
    return "/* Temml-Local.css, the Temml stylesheet, is distributed under the MIT license. */\n" + re.sub(r"@font-face\s*\{[^}]*\}", "", css)
