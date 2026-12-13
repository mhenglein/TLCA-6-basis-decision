# TLCA 6 manuscript sources

Start with **Undecidability for K and one ternary proper combinator** (`ternary.tex`). The other articles preserve the six-argument construction (`two-rules.tex`), the thirteen-rule proof (`undecidability.tex`), the NP-hardness reduction (`lower-bound.tex`) and the two-target criterion (`two-targets.tex`).

Each article is a self-contained LaTeX source with an embedded bibliography. No external figures, private style files, shell escape, Git checkout or Lean installation are needed to typeset it.

From this directory, with Python 3.12 and Tectonic 0.17.0 on the path, run

```sh
python3.12 build.py --out ../output
```

This builds the PDFs one at a time in `../output/pdf/` and writes the same source distribution to `../output/TLCA-6-LaTeX.zip`. The first run may fetch TeX packages. Once the TeX bundle is cached, add `--cached` for an offline rebuild. The build uses UTC and `SOURCE_DATE_EPOCH=1797120000`. For one paper use `TZ=UTC SOURCE_DATE_EPOCH=1797120000 tectonic ternary.tex`. The articles use the standard article class with Latin Modern and the AMS packages. The [repository](https://github.com/mhenglein/TLCA-6-basis-decision) has the proof sources, reproduction instructions and research record.

Marcus Henglein directed the project. OpenAI Codex developed the arguments, formalized them and drafted the papers. The internal AI reviews do not constitute external peer review.
