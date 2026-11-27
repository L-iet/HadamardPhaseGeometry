"""Assemble original project proofs with a complete, honest claim ledger."""
from pathlib import Path
import re,json
root=Path(__file__).resolve().parent
workspace=root.parents[2]
sources=[
 ('rank_defects','round13/spectral/rank_two.tex'),
 ('discrete_traps','round14/spectral/spectral.tex'),
 ('phase_escape','round15/phase/main.tex'),
 ('quaternary','round13/quaternary/quaternary.tex'),
 ('phase_rounding','round14/rounding/rounding.tex'),
 ('layer_repairs','round15/exchanges/main.tex')]
sections=root/'sections';sections.mkdir(exist_ok=True)
claims=[];counter=0
for short,path in sources:
    text=(workspace/'research/full_conjecture'/path).read_text(encoding='utf-8')
    def mark(match):
        global counter
        counter+=1;ident=f'PG{counter:03d}'
        claims.append(dict(id=ident,source=path,environment=match[1],title=match[2] or '',
             leanStatus='pending',leanDeclarations=[],
             note='Full original statement and mathematical proof retained; not yet a Lean theorem.'))
        return match[0]+f'\\label{{{ident}}}'
    text=re.sub(r'\\begin\{(theorem|proposition|lemma|corollary)\}(?:\[([^\]]*)\])?',mark,text)
    (sections/f'{short}.tex').write_text(text,encoding='utf-8')
intro=r'''\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newcommand{\R}{\mathbb R}
\newcommand{\tr}{\operatorname{tr}}
\setlength{\emergencystretch}{3em}
\title{Phase geometry, discrete traps, and exact rounding for Hadamard matrices}
\author{Joshua Mark\thanks{ORCID: \url{https://orcid.org/0009-0003-5905-2382}. AI tools assisted research, derivation, exposition, checking and formalization.}}
\date{21 November 2026 --- consolidated research paper; priority not established}
\begin{document}\maketitle
\begin{abstract}
We study exact Gram-defect repair and the relation between discrete sign
searches and continuous complex-phase searches. A minimal nonzero Gram
energy certifies unique one-entry repair, while explicit tensor families
trap every one- and two-entry move. Every non-Hadamard sign matrix is,
nevertheless, a strict saddle in the phase landscape, with an exact
rational escape algorithm. Four-phase orbit invariants obstruct some
Fourier searches, and a constructive rounding certificate converts
sufficiently small correlation and phase deficits to exact quaternary
Hadamard matrices. Structured layer updates repair the explicit traps.
These results do not prove all-order Hadamard existence.
\end{abstract}
\section{Scope and proof accounting}
The problem has two distinct constraints: orthogonality and the allowed
entry alphabet. The paper keeps these separate. Gram repair exploits
integer rigidity, continuous phase escape defeats discrete traps, and
phase rounding supplies an explicit alphabet certificate when its
quantitative hypotheses can actually be reached. No convergence to
that certificate at arbitrary orders is claimed. All mathematical
statements and proofs from the assigned research branches are retained
below, including finite examples and their limitations.

The companion Lean project uses mathlib and records exact theorem-level
status in \texttt{ALIGNMENT.json}. A mathematical proof in this paper
must not be read as a claim of Lean verification. In particular the
general strict-phase-saddle, rank-two classification, unique repair,
and phase-rounding theorems remain explicitly pending until their full
matrix and analytic arguments are discharged. Formalized algebraic
lemmas and finite certificates are identified separately, without
substituting a weaker result for a principal theorem.
'''
body='\n'.join(r'\input{sections/'+short+'}' for short,_ in sources)
ending=r'''
\section{A formally checked algebraic component}
\begin{theorem}[Constructive bilinear zero-direction escape]\label{PG-ESC}
Let $B$ be a real bilinear form and let $v,w$ satisfy
$B(v,v)=0$, $B(w,v)=B(v,w)=a>0$, and $B(w,w)\le ba$ with $b\ge0$.
Then $y=(b+1)v-w$ obeys
$B(y,y)\le-(b+2)a<0$.
\end{theorem}
\begin{proof}
Bilinearity gives $B(cv-w,cv-w)=B(w,w)-2ca$.
Set $c=b+1$ and apply the stated inequalities. This complete algebraic
lemma is checked in \texttt{PhaseGeometry/Escape.lean}. Establishing its
matrix-Hessian hypotheses and the differentiable phase realization is
additional work, explicitly pending for the principal saddle theorem.
\end{proof}
\begin{lemma}[Positive-semidefinite zero directions]\label{PG-PSD}
For a symmetric positive-semidefinite real bilinear form $B$,
$B(v,v)=0$ implies $B(v,w)=0$ for every $w$.
\end{lemma}
\begin{proof}
Put $a=B(v,w)$ and $b=B(w,w)\ge0$. The vector
$(b+1)v-aw$ has quadratic value $-(b+2)a^2$, so positive
semidefiniteness forces $a=0$. This argument is fully checked in Lean.
\end{proof}
\begin{lemma}[Exact Cayley unit-circle identity]\label{PG-CAYLEY}
For every real $t$, the numbers
$a=(1-t^2)/(1+t^2)$ and $b=2t/(1+t^2)$ satisfy $a^2+b^2=1$.
\end{lemma}
\begin{proof}
The denominator is positive and the numerator identity is
$(1-t^2)^2+4t^2=(1+t^2)^2$. This is checked algebraically in Lean;
it does not alone prove termination of the phase-escape algorithm.
\end{proof}
\begin{lemma}[Quantized bottom energy]\label{PG-QUANT}
For integers $n\ge2$, $1\le A$ and $2A\le n$,
$8A(n-A)\ge8(n-1)$, with equality only when $A=1$.
\end{lemma}
\begin{proof}
Subtract and factor as $8(A-1)(n-A-1)$. Both factors are
nonnegative, and if $A>1$ both are positive. The integer arithmetic
is fully checked in Lean, independently of the pending rank classification.
\end{proof}
\begin{lemma}[Gaussian-integrality gap]\label{PG-GAP}
If integers $a,b$ satisfy $a^2+b^2<1$, both vanish. If $a+b$ is even,
the stronger condition $a^2+b^2<2$ also forces both to vanish.
\end{lemma}
\begin{proof}
In the second case $a,b\in\{-1,0,1\}$; nonzero squares and parity
exclude every case other than zero. Both statements are checked in Lean.
\end{proof}
\paragraph{Kernel-checked finite components.}
The Lean project directly checks the actual integer Gram energies
of the order-eight trap, every one-entry flip, its three-entry
escape path, all four row-repair energy values, and the final
Hadamard Gram matrix. These are finite kernel proofs using
\texttt{decide}, without native evaluation. The universal one- and two-entry change formulas, the optimal base-trap
escape distance and path barrier, and the full row-layer decomposition
(including the mathlib Hadamard predicate and exact changed-entry count)
are now proved in Lean. Other tensor and analytic principal results
retain their explicit outstanding status.
\end{document}
'''
(root/'main.tex').write_text(intro+body+ending,encoding='utf-8')
claims.append(dict(id='PG-ESC',title='Constructive bilinear zero-direction escape',
 leanStatus='proved',leanDeclarations=['PhaseGeometry.constructive_bilinear_escape',
 'PhaseGeometry.constructive_bilinear_escape_margin'],
 note='Complete abstract bilinear lemma; principal phase-Hessian realization is not claimed.'))
for ident,title,names in [
 ('PG-PSD','Positive-semidefinite zero directions',['positive_semidefinite_zero_orthogonal']),
 ('PG-CAYLEY','Exact Cayley unit-circle identity',['cayley_unit_circle']),
 ('PG-QUANT','Quantized bottom energy',['quantized_energy_minimum','quantized_threshold_parameter']),
 ('PG-GAP','Gaussian-integrality gap',['gaussian_gap','even_gaussian_gap'])]:
    claims.append(dict(id=ident,title=title,leanStatus='proved',
       leanDeclarations=['PhaseGeometry.'+x for x in names],note='Complete supporting lemma, not a replacement for a principal claim.'))
parts={
 'PG001':['quantized_energy_minimum','quantized_threshold_parameter'],
 'PG008':['constructive_bilinear_escape','positive_semidefinite_zero_orthogonal','cayley_unit_circle'],
 'PG016':['trap8_four_row_repair_energies','repaired8_gram']}
for item in claims:
    if item['id'] in parts:
        item['leanStatus']='partial'
        item['leanDeclarations']=['PhaseGeometry.'+x for x in parts[item['id']]]
        item['note']='Listed components are proved; the FULL principal statement remains pending and is not weakened.'
proved_principals={
 'PG005':['single_flip_energy_change','two_flip_same_row','two_flip_same_column','two_flip_distinct_row_column','single_flip_change_eight_times_odd','single_flip_nonzero'],
 'PG006':['trap8_energy','trap8_every_one_flip_ge160','trap8_every_two_flips_nonnegative','trap8_minimum_escape_distance','trap8_minimum_escape_barrier'],
 'PG015':['trap_tensor_energy','trap_one_strip_energy_lower','trap_two_strip_energy_lower','strip_escape_energy_path','trap_strip_minimum_steps','trap_strip_minimum_barrier','strip_escape_changes_three_m','strip_escape_changes_only_one_row'],
 'PG014':['layered_gram','layered_energy','layered_hadamard_iff','layered_flip_is_strip','layered_strip_changed_card','layered_strip_energy_change','layered_row_replacement']}
for item in claims:
    if item['id'] in proved_principals:
        item['leanStatus']='proved'
        item['leanDeclarations']=['PhaseGeometry.'+x for x in proved_principals[item['id']]]
        item['note']='Full principal statement checked in Lean, including universal matrix hypotheses and finite-path lower bounds where applicable.'
for ident,title,source in [
 ('PG-A01','Bipartite factorization of a symmetric rank-two zero-diagonal defect','round13/spectral/rank_two.tex'),
 ('PG-A02','Weighted defect-graph repair lower bound','round13/spectral/rank_two.tex'),
 ('PG-A03','Exact fourth-power Fourier rank and orbit invariant','round13/quaternary/quaternary.tex'),
 ('PG-A04','Uniform Fourier-Dita block obstruction','round13/quaternary/quaternary.tex'),
 ('PG-A05','Integer strict-phase escape direction algorithm','round15/phase/main.tex'),
 ('PG-A06','Finite rational-Cayley backtracking escape','round15/phase/main.tex'),
 ('PG-A07','Integer rectangle formula for the phase Hessian','round15/phase/main.tex'),
 ('PG-A08','Order-four exhaustive local-minimum classification','round14/spectral/spectral.tex')]:
    claims.append(dict(id=ident,title=title,source=source,environment='unnumbered claim',
       leanStatus='pending',leanDeclarations=[],note='Full statement and proof retained in the indicated section; not yet formalized.'))
(root/'ALIGNMENT.json').write_text(json.dumps(dict(project='phase-geometry',
 status='partial formalization; principal results pending',claims=claims),indent=2)+'\n',encoding='utf-8')
print('Retained',counter,'original theorem statements; exact Lean status in ALIGNMENT.json.')
