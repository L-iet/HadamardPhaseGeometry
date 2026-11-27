# Build, provenance, and formalization guide

This document contains the reproducibility and submission details for the mathematics introduced in the [README](README.md) and [further results](RESULTS.md).

## What the formalization covers

The public Lean development covers **29 of 29 principal manuscript results**. A principal result is one of the statements tracked in the paper-to-code correspondence, rather than a count of all supporting lemmas. The complete correspondence is in [paper/ALIGNMENT.json](paper/ALIGNMENT.json); [submission/SCOPE.json](submission/SCOPE.json) specifies which results are included in the prepared submission.

The labels in those files are bookkeeping identifiers. The prefixes refer to the projects: TS means tensor stability, PG phase geometry, CT completion theory, and E entropy designs. RH means the Riemann hypothesis; GRH means its generalized version. These hypotheses occur only in statements explicitly identified as conditional. They distinguish statements and their proof status; they are not additional mathematical hypotheses. The final table below explains each label by its theorem title. Proof development is currently paused.

Every principal result listed for this paper has a public Lean proof.

## Build the proofs

Install Lean through elan, then run from this repository:

```sh
lake exe cache get
lake build
```

The toolchain is Lean **4.35.0**, with mathlib and its dependencies pinned in `lean-toolchain` and `lake-manifest.json`. Lake is Lean's build tool; mathlib is the community mathematics library. Downloading its cache avoids recompiling the library.

For a complete build and recorded axiom audit:

```sh
python scripts/record_verified_sources.py
python scripts/audit_mathlib_licenses.py
python -m pip install -r scripts/requirements-submission.txt
python scripts/validate_metadata.py
python scripts/check_submission.py
python scripts/check_submission_preparation.py
```

The recorder checks all configured proof and independent specification entry points. It records source hashes only after the ordinary builds and declaration audits succeed without input changes. An axiom audit checks every logical assumption on which a theorem depends. Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are allowed; they express propositional extensionality, classical choice, and soundness of quotients. No additional mathematical axioms or unfinished proofs are permitted in solution code.

The structure/scanner tests run before Lean setup in CI. Tests that use `.lake/` create their fixture parent themselves; they do not assume a downloaded cache or a previous build. No README, technical-guide, paper-disclosure wording, or abstract prefix is enforced by the theorem-coverage check. The guide above lists unfinished results for readers.

## Routine GitHub checks and official verification

The ordinary push/pull-request workflow runs structure/scanner tests, builds the Lean proofs, audits target axioms and pinned licenses, and validates metadata. It does not run Comparator, install its sandbox, or require a sandboxed comparison report. A standard GitHub runner may not provide the `nanoda_bin` executable that Comparator needs.

Full Challenge/Solution comparison remains available through the separate manually triggered **Official Palomar mechanical preflight** workflow and the comparison scripts below. Palomar registration still requires its official mechanical verification, including both Lean and NanoDa acceptance. A routine CI pass is not that verification.

### Independent statements and proof checking

Comparator is Lean's tool for comparing a submitted proof against an independently written statement. A `Challenge` module specifies statements using mathlib and core Lean; a `Solution` module supplies their proofs. Intentional placeholders occur only in the independent specification, which the solution must not import. They are not accepted proof dependencies.

The configurations below select groups of theorem statements and definitions. One configuration corresponds to one proposed Palomar entry, not automatically to every result in this paper. NanoDa is an independent proof checker; both it and Lean's own kernel must accept each group.

| Group | Configuration |
|---|---|
| Main statements | [comparator.json](comparator.json) |

For local diagnostics of a selected group:

```sh
python scripts/run_local_comparator.py --config comparator.json
```

Local reports are in `submission/local-comparator*-result.json`. A documentation-only rebinding may update the source inventory after a disclosure-check script changes; it records the previous published report, checks that all Lean sources, build inputs, and exported proof bytes are unchanged, and does not claim another kernel run. They record actual kernel acceptance, or explicitly identified reuse of earlier acceptance for byte-identical exports. Such reports do not establish sandboxed registry verification. Earlier tensor-stability and phase-geometry receipts do not record original checker-binary digests; that limitation remains disclosed in their evidence.

For sandboxed checks on a compatible Linux host with bubblewrap and the configured Lean/NanoDa checker executables installed:

```sh
python scripts/run_comparator.py
python scripts/check_submission_preparation.py --require-sandbox
```

Bubblewrap isolates the source build. The preparation check also validates source bindings, complete target audits, paper/PDF bindings, licenses, and metadata. `python scripts/check_submission.py --ready` is the stricter whole-paper gate: it additionally requires complete principal-result coverage, so it fails while any principal manuscript result remains unformalized.

## Paper and publication

The [current paper](paper/main.pdf), [LaTeX source](paper/main.tex), and [standalone source bundle](paper/source.tar.gz) accompany the proofs. Rebuild them with:

```sh
python scripts/build_paper.py
python scripts/refresh_paper_bundle.py
```

On Windows, set `HADAMARD_NATIVE_TEX=1` to use the installed native TeX engine. Paper and proof-source hashes are recorded separately. Text files use LF line endings; `.gitattributes` keeps Git's text representation consistent. Historical artifacts retain their original bytes.

The repository is published on GitHub on `main`. Use the full immutable commit hash when requesting verification. The manual **Official Palomar mechanical preflight** GitHub workflow invokes a pinned official verifier for a chosen configuration; it does not register or submit the project. [submission/PALOMAR_ENTRIES.txt](submission/PALOMAR_ENTRIES.txt) lists the available entries. Local preparation, official mechanical verification, editorial review, and registry acceptance are distinct steps. The prepared CI does not globally disable AppArmor restrictions.

## Dependencies, licenses, and historical material

The nine pinned dependency revisions and their permissive license evidence are recorded in [submission/mathlib-licenses.json](submission/mathlib-licenses.json). See [DEPENDENCIES.txt](DEPENDENCIES.txt) and [LICENSE](LICENSE). Public papers are cited as mathematical sources; access to a paper is not treated as permission to redistribute its code.

Original project code is Apache-2.0.

The `artifacts/` directory preserves earlier research proofs, experiments, data, and PDFs. It overlaps companion projects and is historical reference material, not an expansion of the current formalized claims. Its notice and snapshot describe that distinction. Generated `.lake/` files are disposable local build state and are excluded from Git.

## Theorem labels and public coverage

Each identifier below refers to a principal manuscript result. “Public proof” means its named Lean declarations are included in the configured public proof set; “Excluded” means the whole result is outside that set. Supporting lemmas do not change an excluded result’s status.

| Identifier | Mathematical statement | Coverage |
|---|---|---|
| `PG001` | Complete energy quantization at rank two | Public proof |
| `PG002` | Energy-only one-entry repair certificate | Public proof |
| `PG003` | Rectangular flips explain, but do not classify, rank two | Public proof |
| `PG004` | Rank two does not ensure a one-row or one-column repair | Public proof |
| `PG005` | Exact one- and two-entry changes | Public proof |
| `PG006` | An exact small trap and its optimal escape barrier | Public proof |
| `PG007` | Infinite strict two-flip traps | Public proof |
| `PG008` | Strict phase saddle at every nonorthogonal sign matrix | Public proof |
| `PG009` | A signed complex-structure criterion | Public proof |
| `PG010` | Exact criterion and quantitative separation | Public proof |
| `PG011` | Finite dephasing and exact quaternary rounding | Public proof |
| `PG012` | Separation in the absence of a quaternary matrix | Public proof |
| `PG013` | Two-objective certificate | Public proof |
| `PG014` | An exact sum of independent row-layer energies | Public proof |
| `PG015` | Exact escape barrier for strip moves | Public proof |
| `PG016` | Four improving block-row updates repair the whole family | Public proof |
| `PG-ESC` | Constructive bilinear zero-direction escape | Public proof |
| `PG-PSD` | Positive-semidefinite zero directions | Public proof |
| `PG-CAYLEY` | Exact Cayley unit-circle identity | Public proof |
| `PG-QUANT` | Quantized bottom energy | Public proof |
| `PG-GAP` | Gaussian-integrality gap | Public proof |
| `PG-A01` | Bipartite factorization of a symmetric rank-two zero-diagonal defect | Public proof |
| `PG-A02` | Weighted defect-graph repair lower bound | Public proof |
| `PG-A03` | Exact fourth-power Fourier rank and orbit invariant | Public proof |
| `PG-A04` | Uniform Fourier-Dita block obstruction | Public proof |
| `PG-A05` | Integer strict-phase escape direction algorithm | Public proof |
| `PG-A06` | Finite rational-Cayley backtracking escape | Public proof |
| `PG-A07` | Integer rectangle formula for the phase Hessian | Public proof |
| `PG-A08` | Order-four exhaustive local-minimum classification | Public proof |
