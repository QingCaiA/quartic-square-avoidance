# Avoiding rainbow four-cycles at maximum degree four

[中文](README.zh-CN.md)

A finite simple graph is feasible if it has a proper edge colouring avoiding rainbow four-cycles, including those with chords. A vertex is exceptional if it shares at most two neighbours with each other vertex. The main results concern maximum degree at most four. A uniform bound on the finite palette minima in this class remains open.

| Study | Result and scope |
| --- | --- |
| [Structural criteria](#base-results) | The original paper gives palette bounds and forbidden subgraph tests under specified structural assumptions. |
| [No K₂,₃ subgraph](NineColours/README.md) | Nine colours suffice for every feasible graph in this class. The proof uses finite certificates and Lean-checked reductions. |
| [Separated exceptions](SeparatedExceptions/README.md) | For exceptional vertices at pairwise distance at least five, a written proof gives six colours when feasible and a nine-vertex feasibility test. If deleting all exceptional vertices leaves no exceptional vertices in the remaining graph, Lean verifies the six-colour bound and a seven-vertex test. |
| [One exceptional vertex](SixColours/README.md) | With exactly one exceptional vertex, feasibility is equivalent to colourability under the same restrictions with at most six colours and to feasibility of each induced subgraph on at most nine vertices, tested separately. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [Nine colours suffice for feasible proper edge colourings avoiding rainbow four-cycles in K₂,₃-free graphs of maximum degree at most four](NineColours/README.md)

无 K₂,₃ 子图且最大度至多四的图若存在无彩虹四环的正常边染色，则九色足够

Suppose a finite simple graph has maximum degree at most four, has no K₂,₃ subgraph and admits a proper edge colouring without a rainbow four-cycle. We show that such a colouring exists with at most nine colours. Given a feasible colouring, the construction produces a feasible colouring using at most nine colours in polynomial time. Four-cycles may have chords. The computer-assisted proof uses finite certificates and Lean-checked reductions. We do not claim optimality, a recognition algorithm without a witness or a result allowing arbitrary K₂,₃ subgraphs.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](NineColours/README.md) · [Previous snapshot](https://github.com/QingCaiA/quartic-square-avoidance/tree/df07cb67bc5947b057147cfc1d0f497d60fcff39)

---

## [Avoiding rainbow four-cycles with separated exceptional vertices](SeparatedExceptions/README.md)

最大度至多四且例外点两两相距至少五时，能规避彩虹四环的图可用六色

Call a finite simple graph feasible if it has a proper edge-colouring avoiding every rainbow four-cycle, including cycles with chords. A vertex is exceptional if it shares at most two neighbours with every other vertex. Assume maximum degree at most four and pairwise distance at least five between exceptional vertices. A paper proof shows that every feasible graph admits such a colouring with at most six colours, and feasibility is equivalent to feasibility of every induced subgraph on at most nine vertices. If deleting all exceptional vertices leaves no exceptional vertices in the remaining graph, Lean verifies the six-colour bound and a seven-vertex test.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](SeparatedExceptions/README.md) · [Previous snapshot](https://github.com/QingCaiA/quartic-square-avoidance/tree/d5cef5c0a7755ab8bc246d327d46bcff9aae7e7e)

---

## [Avoiding rainbow four-cycles in graphs of maximum degree at most four with one exceptional vertex](SixColours/README.md)

最大度至多四且恰有一个例外顶点时的六色界与九点判据

Consider a finite simple graph of maximum degree at most four in which exactly one vertex has no other vertex sharing at least three neighbours with it. We seek a proper edge colouring with no rainbow four-cycle, including cycles with chords. Such a colouring exists if and only if one exists with at most six colours, and equivalently if and only if every induced subgraph on at most nine vertices separately admits such a colouring with unrestricted palette size. A 13-vertex graph in this class needs exactly six colours. A nine-vertex graph in the class admits no such colouring, although each of its proper induced subgraphs does. The two bounds are therefore sharp. We leave the general palette bound without the exceptional-vertex hypothesis open.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](SixColours/研究结论.md) · [Verification](SixColours/复现说明.md) · [Previous snapshot](https://github.com/QingCaiA/quartic-square-avoidance/tree/3fc8c16a45a90d5f384d84790efe12fc446f4e24)

</details>

## Base results

**Avoiding rainbow squares at maximum degree four**

[中文成果说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Lean index](CLAIMS.md) · [Literature review](PRIORITY.md) · [Verification](verification/check.txt)

Write $p(G)$ for the smallest palette admitting a proper edge-colouring with no rainbow four-cycle. Colours may go unused. A graph with no avoiding colouring has $p(G)=\infty$. Squares may have chords.

**The general degree-four problem remains open here.** The question asks for a uniform bound on the **finite** values at maximum degree at most four. [Prior work](https://github.com/QingCaiA/square-palette-threshold/tree/528bb918a1a362f15bdf359455253a77ea50c405) gives an unbounded family at degree five and a six-colour lower example at degree four.

## Results

* At maximum degree at most four, if every square passes through a vertex of degree two, [avoidance is equivalent to excluding $K_{2,4}$](Quartic/Classification.lean#L55). The finite values in this class are at most **13**. The proof uses one cyclic order to resolve competing assignments around triangles. Both endpoints of each copied edge count against a six-vertex budget.
* If each edge lies in at most two squares and no vertex is joined to all vertices of a four-vertex path disjoint from it, [15 colours suffice](Quartic/Thin.lean#L70) at maximum degree at most four. The edge-load cut-off for universal existence is sharp even in triangle-free graphs. There is also a [local common-list theorem](Quartic/Thin.lean#L51) for general degree.
* [Prescribed colourings extend](Quartic/Reduction.lean#L24) through any number of certified deletions with the same palette of at least 15 labels. A [structural deletion rule](Quartic/Layers.lean#L87) allows edge-disjoint layers to share vertices. At maximum degree at most four, when every square of the remainder meets a degree-two vertex in the remainder, the only [minimal forcing graph](Quartic/Reduction.lean#L72) on its support is $K_{2,4}$.
* A [seven-vertex obstruction](Quartic/Obstruction.lean#L79) shows why a common-neighbour test alone fails. [Critical subgraphs](Quartic/Critical.lean#L37) for a finite minimum above 15 must have a square on large vertices and resist the deletions.

The paper separates these statements from the prior selection theorem of Haxell, Szabó and Tardos, the older forcing examples and the earlier degree-five constructions. The constants 13 and 15 are upper bounds, without a claim of optimality.

## Reproduction

Use Python 3.10 or newer, Git and Lean 4.19.0 (commit prefix `6caaee842e94`). The [manifest](lake-manifest.json) pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and locks eight further packages. To reuse matching, already built package checkouts, run

```sh
python verify.py --packages /path/to/pinned/.lake/packages
python experiments.py
```

On a separate fresh checkout with Lean and Lake installed, obtain the corresponding packages and caches before checking.

```sh
lake exe cache get
python verify.py
python experiments.py
```

Keep the supplied manifest unchanged. The verifier checks the exact revisions and tracked changes of each dependency, serially compiles all local modules in a fresh temporary directory with warnings promoted to errors and checks the theorem inventory. [Audit.lean](Audit.lean) prints the types and transitive axioms of all named public theorems, prints selected declarations and audits every project declaration. [Replay.lean](Replay.lean) imports external dependencies into a new kernel environment and replays all project declarations. The toolchain and external cached dependencies are not recompiled. Use `--record` with the verification command to rewrite the log upon success.

[Recorded result](verification/check.txt) — 26 modules, 136 named public theorems and lemmas, 436 declarations replayed including 285 theorem declarations. The count includes auxiliary declarations and the credited Hall proof. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.

[Experiments](experiments.py) separately enumerate all labelled graphs of orders four through six with the degree cut-off, test a fixed-seed sample and compute the minimum palette on four examples. The solver branches over opposite pairs, discards merged classes that are not matchings and, for palette tests, colours the resulting intersection graph by backtracking. [Output](verification/examples.txt) is not used by Lean.

QingCaiA · 13 December 2026 · Research with OpenAI Codex. [MIT code, CC BY 4.0 text and third-party terms](NOTICE.md). Priority and independent peer review have not been established.
