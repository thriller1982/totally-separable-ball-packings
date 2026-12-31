# Counterexamples to Bezdek’s cube bound for totally separable ball packings

**Qingyong Liu** · [ORCID](https://orcid.org/0009-0005-9968-512X) · Preprint v1.0.0 · 31 December 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex)

For every dimension d ≥ 1024, we construct a totally separable packing of N unit balls in a cube Q of side 9/4 with 2^d N / vol(Q) > (256/243)^(d/4). Each ball can be separated from all the others by a single hyperplane. The construction disproves the finite cube bound in Conjecture 1 of Bezdek and gives a negative answer to Problem 7 of Bezdek and Lángi on successive cuts. The density question for infinite totally separable packings remains separate.

## Construction

Choose a maximal binary sign code with Hamming distance at least $d/4$. Its size exceeds $(27/16)^{d/4}$ by Gilbert's covering argument. Place a unit ball at $c/8$ for every codeword $c$. In direction $c/\sqrt d$, the projection of this centre exceeds the projections of all other centres by at least $\sqrt d/16$. For $d\ge1024$ this gap is at least two, enough to isolate the entire ball. Cutting one ball off at a time gives the successive partition.

## Reproduction

The proof is self-contained and requires no enumeration. Run `pdflatex paper.tex` twice to rebuild the PDF.

The paper and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). AI assistance was used in finding the construction, checking the argument and preparing the note.
