# Avoiding rainbow four-cycles in graphs of maximum degree at most four with one exceptional vertex

最大度至多四且恰有一个例外顶点时的六色界与九点判据

Consider a finite simple graph of maximum degree at most four in which exactly one vertex has no other vertex sharing at least three neighbours with it. We seek a proper edge colouring with no rainbow four-cycle, including cycles with chords. Such a colouring exists if and only if one exists with at most six colours, and equivalently if and only if every induced subgraph on at most nine vertices separately admits such a colouring with unrestricted palette size. A 13-vertex graph in this class needs exactly six colours. A nine-vertex graph in the class admits no such colouring, although each of its proper induced subgraphs does. The two bounds are therefore sharp. We leave the general palette bound without the exceptional-vertex hypothesis open.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

Compare [Gilboa and Hefetz, Proposition 1.5](https://arxiv.org/pdf/1507.07381#page=8) on the minimum maximum degree of a forcing graph. The separate note on several exceptional vertices is a paper argument outside the Lean verification.

[数学报告](研究结论.md) · [复现和验收](复现说明.md) · [Previous archive](https://zenodo.org/records/25139983)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
