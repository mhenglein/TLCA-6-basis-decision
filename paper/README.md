# TLCA 6 manuscript sources

**Basis undecidability when only the first argument repeats** ([slot-first.tex](slot-first.tex)) varies a single block in one fixed position. It proves undecidability of both the basis test and representation of the identity under closed β-conversion.

**Undecidability of the basis problem with one repeated parameter** ([one-repeat.tex](one-repeat.tex)). With K fixed, a ternary rule can encode halting even when the first and last parameters occur once each. Only the number of copies of one fixed block varies. Deciding whether the two rules represent the identity alone is also impossible.

**Basis undecidability when only the last argument repeats** ([slot-last.tex](slot-last.tex)) uses a different target. Every pair in the construction represents the identity. Representing λa b c.a detects halting. The paper also proves a sharp bound on the gain of a closed computation for the negative members of this family.

**Undecidability for K and one ternary proper combinator** ([ternary.tex](ternary.tex)) gives the original two-rule construction and the matching lower bounds. The other articles preserve the six-argument construction ([two-rules.tex](two-rules.tex)), the thirteen-rule proof ([undecidability.tex](undecidability.tex)), the NP-hardness reduction ([lower-bound.tex](lower-bound.tex)) and the two-target criterion ([two-targets.tex](two-targets.tex)).

Each article is a self-contained LaTeX source with an embedded bibliography. No external figures, private style files, shell escape, Git checkout or Lean installation are needed to typeset it.

From this directory, with Python 3.12 and Tectonic 0.17.0 on the path, run

```sh
python3.12 build.py --out ../output
```

This builds the PDFs one at a time in `../output/pdf/` and writes the same source distribution to `../output/TLCA-6-LaTeX.zip`. The first run may fetch TeX packages. Once the TeX bundle is cached, add `--cached` for an offline rebuild. The build uses UTC and `SOURCE_DATE_EPOCH=1797120000`. For one paper use `TZ=UTC SOURCE_DATE_EPOCH=1797120000 tectonic slot-last.tex`. The articles use the standard article class with Latin Modern and the AMS packages. The [repository](https://github.com/mhenglein/TLCA-6-basis-decision) has the proof sources, reproduction instructions and research record.

Marcus Henglein directed the project. OpenAI Codex developed the arguments, formalized them and drafted the papers. The internal AI reviews do not constitute external peer review.
