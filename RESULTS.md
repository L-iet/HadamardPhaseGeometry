# Further results

The [README](README.md) highlights three leading theorems. The leading results are the paper’s theorems “Strict phase saddle at every nonorthogonal sign matrix,” “Energy-only one-entry repair certificate,” and “Infinite strict two-flip traps.”

## Exact quantization of rank-two defects

Suppose $`n`$ is divisible by four and $`E=HH^{\mathsf T}-nI_n`$ is nonzero of real rank two. There is an integer $`1\le a\le n/2`$ such that

$$
\|E\|_F^2=8a(n-a),\qquad |\det H|=n^{(n-2)/2}(n-2a).
$$

Its two nonzero eigenvalues are $`\pm2\sqrt{a(n-a)}`$. Whenever an order-$`n`$ Hadamard matrix exists, flipping $`a`$ signs in one row attains each listed value.

## Additional proved results

- Complete quantization of rank-two Gram defects, including their energies, determinants, eigenvalues, and attained examples.
- An exact rational algorithm producing negative-curvature phase directions.
- Quantitative rounding from sufficiently small phase and correlation deficits to matrices whose entries are fourth roots of unity.
- Orbit invariants obstructing certain Fourier-based searches and an exact criterion relating real Hadamard matrices to paired complex phases.
- Structured row and layer replacements that repair the explicit discrete traps.

The [paper](paper/main.pdf) supplies the definitions, hypotheses, proofs, and prior-work references. The following list names the additional principal results covered by the public Lean proofs; the [technical guide](TECHNICAL.md) explains the correspondence and separately identifies unfinished formalizations.

- Complete energy quantization at rank two.
- Energy-only one-entry repair certificate.
- Rectangular flips explain, but do not classify, rank two.
- Rank two does not ensure a one-row or one-column repair.
- Exact one- and two-entry changes.
- An exact small trap and its optimal escape barrier.
- Infinite strict two-flip traps.
- Strict phase saddle at every nonorthogonal sign matrix.
- A signed complex-structure criterion.
- Exact criterion and quantitative separation.
- Finite dephasing and exact quaternary rounding.
- Separation in the absence of a quaternary matrix.
- Two-objective certificate.
- An exact sum of independent row-layer energies.
- Exact escape barrier for strip moves.
- Four improving block-row updates repair the whole family.
- Constructive bilinear zero-direction escape.
- Positive-semidefinite zero directions.
- Exact Cayley unit-circle identity.
- Quantized bottom energy.
- Gaussian-integrality gap.
- Bipartite factorization of a symmetric rank-two zero-diagonal defect.
- Weighted defect-graph repair lower bound.
- Exact fourth-power Fourier rank and orbit invariant.
- Uniform Fourier-Dita block obstruction.
- Integer strict-phase escape direction algorithm.
- Finite rational-Cayley backtracking escape.
- Integer rectangle formula for the phase Hessian.
- Order-four exhaustive local-minimum classification.
