# Source concordance

Brice Pouly, [An inverse theorem for affine correlations of multiplicative functions](https://doi.org/10.5281/zenodo.25210647). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 27 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `elliott.pdf`


### `opening.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 60–73 | `Simultaneous inverse theorem` |
| Corollary 1.2 | 2 | 91–102 | `Varying functions` |
| Corollary 1.3 | 3 | 127–138 | `Corrected Elliott conjecture` |
| Theorem 1.4 | 3 | 165–176 | `Separate observations` |

### `sampling.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 5 | 6–32 | `One array` |
| Proposition 2.2 | 5 | 40–51 | `One distinguished site` |

### `subtraction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 7 | 16–25 | `Prime sums` |
| Lemma 3.2 | 8 | 86–90 | `Subtraction` |

### `formula.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 4.1 | 11 | 29–45 | `Asymptotic formula` |

### `necessity.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 5.1 | 14 | 39–42 | `lem:conductor` |

### `observations.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Corollary 6.1 | 18 | 124–130 | `cor:pd` |
| Theorem 6.2 | 20 | 250–260 | `Local cancellation` |

### `gowers.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 7.1 | 21 | 19–33 | `thm:gowers` |

### `profiles.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 7.2 | 22 | 35–69 | `Local inverse theorem and profile` |

### `gowers.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Corollary 7.3 | 27 | 118–130 | `cor:poly` |
| Corollary 7.4 | 28 | 208–216 | `cor:localpoly` |

### `slow.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 8.1 | 29 | 17–31 | `thm:free` |
| Lemma 8.2 | 30 | 72–83 | `lem:katacube` |
| Lemma 8.3 | 30 | 129–134 | `lem:fhdisk` |
| Proposition 8.4 | 31 | 216–228 | `prop:single` |
| Corollary 8.5 | 35 | 506–517 | `cor:neighbors` |

### `directions.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 9.1 | 36 | 46–83 | `thm:directions` |

### `blocks.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 10.1 | 38 | 12–23 | `thm:localr` |
| Lemma 10.2 | 40 | 198–210 | `lem:terminal` |

### `laws.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 11.1 | 45 | 62–68 | `lem:ext` |
| Lemma 11.2 | 45 | 110–118 | `Recovery` |
| Lemma 11.3 | 47 | 246–253 | `lem:markedlaw` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
