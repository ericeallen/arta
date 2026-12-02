// TeX to MathML, for scripts/render/mathml.py: reads a JSON array of {tex, display} on stdin and
// writes a JSON array of {mathml} or {error} in the same order. A formula Temml cannot read is an
// error here, never a red message in the page: the renderer then shows the formula's source.
import temml from "temml";

// source_math.NOBREAK forbids a line break in print, and BREAK, BREAK_BETWEEN, BREAK_INSIDE and
// BREAK_NAME allow one. MathML breaks no line inside a formula. A character literal's quote
// (source_math.char_tex) stays straight: Temml's text mode would curl it.
const macros = { "\\artanobreak": "", "\\artabreak": "", "\\artabreakbetween": "",
  "\\artabreakinside": "", "\\artabreakname": "", "\\artaquote": "\\char39" };

const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const requests = JSON.parse(Buffer.concat(chunks).toString("utf8"));
const results = requests.map(({ tex, display }) => {
  try {
    return { mathml: temml.renderToString(tex, { displayMode: display, throwOnError: true, xml: false, macros }) };
  } catch (error) {
    return { error: String(error && error.message ? error.message : error) };
  }
});
process.stdout.write(JSON.stringify(results));
