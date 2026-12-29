# Avoiding rainbow four-cycles with separated exceptional vertices

最大度至多四且例外点两两相距至少五时，能规避彩虹四环的图可用六色

Call a finite simple graph feasible if it has a proper edge-colouring avoiding every rainbow four-cycle, including cycles with chords. A vertex is exceptional if it shares at most two neighbours with every other vertex. Assume maximum degree at most four and pairwise distance at least five between exceptional vertices. A paper proof shows that every feasible graph admits such a colouring with at most six colours, and feasibility is equivalent to feasibility of every induced subgraph on at most nine vertices. If deleting all exceptional vertices leaves no exceptional vertices in the remaining graph, Lean verifies the six-colour bound and a seven-vertex test.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25711326)

## Reading guide

The general distance-five proof and the stable case have different verification scopes. The seven-vertex assertion is restricted to the stable case. The more general reduction in [the supplement](一般图归约.md) is a written argument.

### 相距至少五的例外点

[Report](研究结论.md) · [Lean](Lean/Quartic/PackResult.lean) · [Verification or companion evidence](核验说明.md)

From the release directory with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 verify.py
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
