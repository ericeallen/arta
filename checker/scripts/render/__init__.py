"""Rendering a checked file as mathematics: the document the checker writes of it (`document`), its
formulas as TeX (`source_math`), with traditional notation if a table asks for it (`notation`), the
bridge to MathML (`mathml`), the two formats (`markup`), and the page (`page`). `arta_render.py` is
the command. None of them reads Lean: only `source_comments` does, for the tools that rewrite a text.
"""
