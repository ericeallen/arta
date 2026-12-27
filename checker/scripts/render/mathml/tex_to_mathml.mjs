// TeX to MathML, for scripts/render/mathml.py: reads a JSON array of {tex, display} on stdin and
// writes a JSON array of {mathml} or {error} in the same order. A formula Temml cannot read is an
// error here, never a red message in the page: the renderer then shows the formula's source.
import temml from "./vendor/temml/temml.mjs";

// source_math.NOBREAK forbids a line break in print, and BREAK, BREAK_BETWEEN, BREAK_INSIDE and
// BREAK_NAME allow one. MathML breaks no line inside a formula. A character literal's quote
// (source_math.char_tex) stays straight: Temml's text mode would curl it.
// Built-in macros are frozen and copied into a fresh null-prototype object for every formula so a
// \gdef or \global\def in one formula or comment cannot mutate later formulas.
const BUILTIN_MACROS = Object.freeze({
  "\\artanobreak": "",
  "\\artabreak": "",
  "\\artabreakbetween": "",
  "\\artabreakinside": "",
  "\\artabreakname": "",
  "\\artaquote": "\\char39",
});

const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const requests = JSON.parse(Buffer.concat(chunks).toString("utf8"));
const results = requests.map(({ tex, display }) => {
  try {
    const macros = Object.assign(Object.create(null), BUILTIN_MACROS);
    return {
      mathml: temml.renderToString(tex, {
        displayMode: display,
        throwOnError: true,
        xml: false,
        trust: false,
        maxExpand: 200,
        macros,
      }),
    };
  } catch (error) {
    return { error: String(error && error.message ? error.message : error) };
  }
});
process.stdout.write(JSON.stringify(results));
