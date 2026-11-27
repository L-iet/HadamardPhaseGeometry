/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.PairEscape
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
open Filter
open scoped Topology

theorem dyadic_decrease_of_negative_second (f fp : ℝ → ℝ) (q : ℝ)
    (hf : ∀ t,HasDerivAt f (fp t) t) (hf2 : HasDerivAt fp q 0)
    (hstationary : fp 0=0) (hq : q<0) :
    ∃ k : ℕ,f ((1/2 : ℝ)^k)<f 0 := by
  let a := -q/4
  let g := fun t : ℝ => f t+a*t^2
  have ha : 0<a := by dsimp [a]; linarith
  have hg (t : ℝ) : HasDerivAt g (fp t+2*a*t) t := by
    convert! (hf t).add (((hasDerivAt_id t).pow 2).const_mul a) using 1 <;> dsimp [g] <;> ring
  have hgd : deriv g=(fun t : ℝ => fp t+2*a*t) := funext (fun t => (hg t).deriv)
  have hg2 : deriv (deriv g) 0=q+2*a := by
    rw [hgd]
    convert! (hf2.add ((hasDerivAt_id 0).const_mul (2*a))).deriv using 1 <;> ring
  have hgs : deriv g 0=0 := by rw [hgd]; simp [hstationary]
  have hgn : deriv (deriv g) 0<0 := by rw [hg2]; dsimp [a]; linarith
  have hloc := isLocalMax_of_deriv_deriv_neg hgn hgs (hg 0).continuousAt
  have he : ∀ᶠ t : ℝ in 𝓝 0,t ≠ 0 → f t<f 0 := by
    filter_upwards [hloc] with t ht hne
    dsimp [g] at ht
    have hp := mul_pos ha (sq_pos_of_ne_zero hne)
    nlinarith
  have ht : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (ht.eventually he).exists
  exact ⟨k,hk (pow_ne_zero _ (by norm_num))⟩

noncomputable def cayleyAngle (s t : ℝ) : ℝ := 2*Real.arctan (t*s/2)
noncomputable def cayleyAngleVelocity (s t : ℝ) : ℝ := s/(1+(t*s/2)^2)

theorem cayleyAngle_hasDeriv (s t : ℝ) :
    HasDerivAt (cayleyAngle s) (cayleyAngleVelocity s t) t := by
  have h := ((Real.hasDerivAt_arctan (t*s/2)).comp t
    (((hasDerivAt_id t).mul_const s).div_const 2)).const_mul 2
  convert! h using 1 <;> dsimp [cayleyAngle, cayleyAngleVelocity] <;> ring

theorem cayleyAngle_zero (s : ℝ) : cayleyAngle s 0=0 := by simp [cayleyAngle]

theorem cayleyAngleVelocity_zero (s : ℝ) : cayleyAngleVelocity s 0=s := by simp [cayleyAngleVelocity]

noncomputable def cayleyPhase {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i a => cayleyAngle (u i a) t

noncomputable def cayleyPhaseVelocity {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i a => cayleyAngleVelocity (u i a) t

theorem cayleyRectangle_hasDeriv {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (i j a b : Fin n) (t : ℝ) :
    HasDerivAt (fun s => rectangleAngle (cayleyPhase u s) i j a b)
      (rectangleAngle (cayleyPhaseVelocity u t) i j a b) t :=
  ((cayleyAngle_hasDeriv (u i a) t).sub (cayleyAngle_hasDeriv (u j a) t)).sub
    ((cayleyAngle_hasDeriv (u i b) t).sub (cayleyAngle_hasDeriv (u j b) t))

theorem cayleyAngleVelocity_hasDeriv_zero (s : ℝ) :
    HasDerivAt (cayleyAngleVelocity s) 0 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1+(t*s/2)^2) 0 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((((hasDerivAt_id (0 : ℝ)).mul_const s).div_const 2).pow 2) using 1 <;> simp only [id_eq, zero_mul, zero_div, pow_one, mul_zero] <;> ring
  have h := (hasDerivAt_const (0 : ℝ) s).div hd (by norm_num)
  convert! h using 1 <;> simp [cayleyAngleVelocity]

theorem cayleyRectangleVelocity_hasDeriv_zero {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (i j a b : Fin n) :
    HasDerivAt (fun t => rectangleAngle (cayleyPhaseVelocity u t) i j a b) 0 0 := by
  convert! ((cayleyAngleVelocity_hasDeriv_zero (u i a)).sub
    (cayleyAngleVelocity_hasDeriv_zero (u j a))).sub
    ((cayleyAngleVelocity_hasDeriv_zero (u i b)).sub
      (cayleyAngleVelocity_hasDeriv_zero (u j b))) using 1 <;> ring

theorem cayleyPhase_zero {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) : cayleyPhase u 0=0 := by
  ext i a
  exact cayleyAngle_zero _

theorem cayleyPhaseVelocity_zero {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) :
    cayleyPhaseVelocity u 0=u := by
  ext i a
  exact cayleyAngleVelocity_zero _

noncomputable def cayleyEnergyVelocity {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑ i,∑ j,∑ a,∑ b,-rectangleWeight H i j a b*
    rectangleAngle (cayleyPhaseVelocity u t) i j a b*Real.sin (rectangleAngle (cayleyPhase u t) i j a b)

theorem cayleyEnergy_hasDeriv {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s => phaseEnergy H (cayleyPhase u s)) (cayleyEnergyVelocity H u t) t := by
  have hd : HasDerivAt (fun s : ℝ => ∑ i,∑ j,∑ a,∑ b,
      rectangleWeight H i j a b*Real.cos (rectangleAngle (cayleyPhase u s) i j a b))
      (cayleyEnergyVelocity H u t) t := by
    unfold cayleyEnergyVelocity
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.fun_sum
    intro b _
    convert! ((cayleyRectangle_hasDeriv u i j a b t).cos).const_mul
      (rectangleWeight H i j a b) using 1 <;> ring
  convert! hd.sub_const ((n : ℝ)^3) using 1
  funext s
  exact phaseEnergy_eq_rectangles H hH (cayleyPhase u s)

theorem cayleyEnergyVelocity_hasDeriv_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (cayleyEnergyVelocity H u) (phaseBilinearForm H u u) 0 := by
  rw [phaseBilinearForm_value]
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  unfold cayleyEnergyVelocity
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  have hd := cayleyRectangleVelocity_hasDeriv_zero u i j a b
  have ha := (cayleyRectangle_hasDeriv u i j a b 0).sin
  convert! (hd.const_mul (-rectangleWeight H i j a b)).mul ha using 1 <;>
    simp only [cayleyPhase_zero, cayleyPhaseVelocity_zero, rectangleAngle, Matrix.zero_apply,
      sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, zero_add, one_mul] <;> ring

theorem cayleyPhase_dyadic_decrease {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u : Matrix (Fin n) (Fin n) ℝ)
    (hu : phaseBilinearForm H u u<0) :
    ∃ k : ℕ,phaseEnergy H (cayleyPhase u ((1/2 : ℝ)^k))<phaseEnergy H 0 := by
  have hs : cayleyEnergyVelocity H u 0=0 := by
    simp [cayleyEnergyVelocity, cayleyPhase_zero, rectangleAngle]
  have he := dyadic_decrease_of_negative_second
    (fun t => phaseEnergy H (cayleyPhase u t)) (cayleyEnergyVelocity H u)
    (phaseBilinearForm H u u) (cayleyEnergy_hasDeriv H hH u)
    (cayleyEnergyVelocity_hasDeriv_zero H u) hs hu
  simpa only [cayleyPhase_zero] using he

theorem cos_two_arctan_rational (x : ℝ) :
    Real.cos (2*Real.arctan x)=(1-x^2)/(1+x^2) := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  have hx : 1+x^2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem sin_two_arctan_rational (x : ℝ) :
    Real.sin (2*Real.arctan x)=2*x/(1+x^2) := by
  have hsc : Real.sin (Real.arctan x)=x*Real.cos (Real.arctan x) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  calc
    _ = 2*x*(Real.cos (Real.arctan x))^2 := by rw [Real.sin_two_mul,hsc]; ring
    _ = _ := by rw [Real.cos_sq_arctan]; ring

local instance (priority := 3000) cayleyTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩

noncomputable def realCayleyEntry (h s t : ℝ) : ℂ :=
  (h : ℂ)*(((1-(t*s/2)^2)/(1+(t*s/2)^2) : ℝ)+
    ((2*(t*s/2)/(1+(t*s/2)^2) : ℝ) : ℂ)*Complex.I)

theorem phaseEntry_cayleyAngle (h s t : ℝ) :
    phaseEntry h (cayleyAngle s t)=realCayleyEntry h s t := by
  simp only [phaseEntry, cayleyAngle, Complex.exp_ofReal_mul_I,
    cos_two_arctan_rational, sin_two_arctan_rational, realCayleyEntry]

def rationalCayleyRe {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i a =>
  (H i a : ℚ)*(1-(t*s i a/2)^2)/(1+(t*s i a/2)^2)

def rationalCayleyIm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i a =>
  (H i a : ℚ)*(2*(t*s i a/2))/(1+(t*s i a/2)^2)

def rationalGramRe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : ℚ :=
  ∑ a,(A i a*A j a+B i a*B j a)

def rationalGramIm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : ℚ :=
  ∑ a,(B i a*A j a-A i a*B j a)

def rationalGramEnergy {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ i,∑ j,((rationalGramRe A B i j-(if i=j then (n : ℚ) else 0))^2+(rationalGramIm A B i j)^2)

noncomputable def rationalComplexMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℂ := fun i a => (A i a : ℂ)+(B i a : ℂ)*Complex.I

noncomputable def complexGramEnergy {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i,∑ j,Complex.normSq ((F*F.conjTranspose) i j-(if i=j then (n : ℂ) else 0))

theorem rationalGramEnergy_complex {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (rationalGramEnergy A B : ℝ)=complexGramEnergy (rationalComplexMatrix A B) := by
  have hre (i j : Fin n) :
      ((rationalComplexMatrix A B*(rationalComplexMatrix A B).conjTranspose) i j).re =
      (rationalGramRe A B i j : ℝ) := by
    simp [rationalComplexMatrix, rationalGramRe, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.re_sum]
  have him (i j : Fin n) :
      ((rationalComplexMatrix A B*(rationalComplexMatrix A B).conjTranspose) i j).im =
      (rationalGramIm A B i j : ℝ) := by
    simp [rationalComplexMatrix, rationalGramIm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.im_sum, neg_add_eq_sub, Finset.sum_sub_distrib]
  unfold rationalGramEnergy complexGramEnergy
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]
  split_ifs <;> simp [pow_two]

def rationalPhaseCast {n : ℕ} (s : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i a => (s i a : ℝ)

theorem rationalCayleyMatrix_phase {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) :
    rationalComplexMatrix (rationalCayleyRe H s t) (rationalCayleyIm H s t)=
      phaseMatrix H (cayleyPhase (rationalPhaseCast s) (t : ℝ)) := by
  ext i a
  simp only [rationalComplexMatrix, rationalCayleyRe, rationalCayleyIm, phaseMatrix,
    cayleyPhase, rationalPhaseCast]
  rw [phaseEntry_cayleyAngle]
  unfold realCayleyEntry
  push_cast
  ring

def rationalCayleyEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : ℚ :=
  rationalGramEnergy (rationalCayleyRe H s t) (rationalCayleyIm H s t)

theorem rationalCayleyEnergy_cast {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) :
    (rationalCayleyEnergy H s t : ℝ)=phaseEnergy H (cayleyPhase (rationalPhaseCast s) (t : ℝ)) := by
  unfold rationalCayleyEnergy
  rw [rationalGramEnergy_complex, rationalCayleyMatrix_phase]
  rfl

theorem rationalCayleyEnergy_dyadic_decrease {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (s : Matrix (Fin n) (Fin n) ℚ)
    (hs : phaseBilinearForm H (rationalPhaseCast s) (rationalPhaseCast s)<0) :
    ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0 := by
  obtain ⟨k,hk⟩ := cayleyPhase_dyadic_decrease H hH (rationalPhaseCast s) hs
  refine ⟨k,?_⟩
  have he : (rationalCayleyEnergy H s ((1/2 : ℚ)^k) : ℝ)<
      (rationalCayleyEnergy H s 0 : ℝ) := by
    rw [rationalCayleyEnergy_cast, rationalCayleyEnergy_cast]
    push_cast
    simpa only [cayleyPhase_zero] using hk
  exact_mod_cast he

def rationalBacktrackingIndex {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ)
    (h : ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0) : ℕ :=
  Nat.find h

def BacktrackingCertificate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Prop :=
  rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0 ∧
  (∀ j<k,rationalCayleyEnergy H s 0 ≤ rationalCayleyEnergy H s ((1/2 : ℚ)^j)) ∧
  (∀ i a,‖rationalComplexMatrix (rationalCayleyRe H s ((1/2 : ℚ)^k))
      (rationalCayleyIm H s ((1/2 : ℚ)^k)) i a‖=1) ∧
  complexGramEnergy (rationalComplexMatrix (rationalCayleyRe H s ((1/2 : ℚ)^k))
      (rationalCayleyIm H s ((1/2 : ℚ)^k)))<phaseEnergy H 0

theorem rational_cayley_backtracking {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (s : Matrix (Fin n) (Fin n) ℚ)
    (hs : deriv (deriv (fun t : ℝ => phaseEnergy H (t • rationalPhaseCast s))) 0<0) :
    ∃ h : ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0,
      BacktrackingCertificate H s (rationalBacktrackingIndex H s h) := by
  rw [phaseBilinearForm_actual_second H hH] at hs
  let h := rationalCayleyEnergy_dyadic_decrease H hH s hs
  refine ⟨h,Nat.find_spec h,?_,?_,?_⟩
  · intro j hj
    exact le_of_not_gt (Nat.find_min h hj)
  · intro i a
    rw [rationalCayleyMatrix_phase]
    exact phaseMatrix_unit_modulus H hH _ i a
  · have he : (rationalCayleyEnergy H s ((1/2 : ℚ)^(Nat.find h)) : ℝ)<
        (rationalCayleyEnergy H s 0 : ℝ) := by exact_mod_cast Nat.find_spec h
    change complexGramEnergy (rationalComplexMatrix
      (rationalCayleyRe H s ((1/2 : ℚ)^(Nat.find h)))
      (rationalCayleyIm H s ((1/2 : ℚ)^(Nat.find h))))<phaseEnergy H 0
    rw [← rationalGramEnergy_complex]
    rw [rationalCayleyEnergy_cast H s 0] at he
    simpa only [rationalCayleyEnergy, Rat.cast_zero, cayleyPhase_zero] using he

theorem nonhadamard_rational_backtracking {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ s : Matrix (Fin n) (Fin n) ℚ,
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • rationalPhaseCast s))) 0<0 ∧
      ∃ h : ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0,
        BacktrackingCertificate H s (rationalBacktrackingIndex H s h) := by
  obtain ⟨z,_,hz⟩ := integer_phase_direction_exists hn H hH hnot
  let s : Matrix (Fin n) (Fin n) ℚ := fun i a => (z i a : ℚ)
  have he : rationalPhaseCast s=integerPhaseCast z := by
    ext i a
    simp [rationalPhaseCast, integerPhaseCast, s]
  have hs : deriv (deriv (fun t : ℝ => phaseEnergy H (t • rationalPhaseCast s))) 0<0 := by
    rw [he]
    exact hz
  exact ⟨s,hs,rational_cayley_backtracking H hH s hs⟩

theorem realCayleyEntry_quotient (h s t : ℝ) :
    realCayleyEntry h s t = (h : ℂ)*
      ((1+((t*s/2 : ℝ) : ℂ)*Complex.I)/(1-((t*s/2 : ℝ) : ℂ)*Complex.I)) := by
  let x : ℝ := t*s/2
  have hxR : 1+x^2 ≠ 0 := ne_of_gt (by positivity)
  have hx : 1+(x : ℂ)^2 ≠ 0 := by exact_mod_cast hxR
  have hz : 1-(x : ℂ)*Complex.I ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
  change (h : ℂ)*(((1-x^2)/(1+x^2) : ℝ)+
    ((2*x/(1+x^2) : ℝ) : ℂ)*Complex.I) = _
  push_cast
  have hxc : (x : ℂ)=(t : ℂ)*(s : ℂ)/2 := by dsimp [x]; push_cast; rfl
  rw [← hxc]
  change (h : ℂ)*((1-(x : ℂ)^2)/(1+(x : ℂ)^2)+
    (2*(x : ℂ)/(1+(x : ℂ)^2))*Complex.I) =
    (h : ℂ)*((1+(x : ℂ)*Complex.I)/(1-(x : ℂ)*Complex.I))
  field_simp [hx,hz]
  ring_nf
  simp only [Complex.I_sq]
  ring

end PhaseGeometry
