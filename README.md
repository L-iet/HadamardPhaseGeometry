# Phase geometry and exact Hadamard repair

This project compares discrete sign changes with continuous changes of complex phase, and proves when small defects can be repaired exactly.

For a sign matrix $`H`$ (entries $`+1`$ or $`-1`$) of order $`n`$, define its Gram-defect energy by $`E(H)=\|HH^{\mathsf T}-nI_n\|_F^2`$, the sum of the squared entries of the Gram defect. It is zero exactly when $`H`$ is Hadamard.

## Main results

### 1. Every non-Hadamard sign matrix has a complex-phase escape direction

For $`n\ge2`$, replace each entry $`h_{ij}`$ by $`h_{ij}e^{i\theta_{ij}}`$ and use the energy $`\|FF^{\ast}-nI_n\|_F^2`$, where $`F^{\ast}`$ is the conjugate transpose. At a real sign matrix, the phase Hessian (the matrix of second derivatives) is positive semidefinite if and only if the matrix is Hadamard. Otherwise an explicit direction has strictly negative second derivative, even if sign-flip searches are trapped.

### 2. An energy-only certificate for unique one-entry repair

If $`n`$ is divisible by four and $`E(H)=8(n-1)`$, changing exactly one entry produces a Hadamard matrix, and this one-entry neighbor is unique. No assumption on the rank of the defect is needed.

### 3. Infinitely many strict traps for one- and two-entry searches

There is an explicit $`8\times8`$ sign matrix $`A`$ such that, for every Hadamard matrix $`B`$ of order $`m\ge2`$, $`A\otimes B`$ is not Hadamard but every one- or two-entry sign change strictly increases its defect energy. Its energy is $`152m^3`$; the smallest increases are exactly $`16m-8`$ and $`32(m-1)`$, respectively.

Read the [paper](paper/main.pdf) for proofs and citations, or [further results](RESULTS.md) for the rest of the mathematical development. The [technical guide](TECHNICAL.md) covers building the Lean proofs, dependencies, formalization coverage, and submission checks.

Joshua Mark · [ORCID](https://orcid.org/0009-0003-5905-2382)
