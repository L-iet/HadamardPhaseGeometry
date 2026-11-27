/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.PhaseRigidity
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.RingTheory.Localization.Integer
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise

theorem integer_negative_quadratic_of_real {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (x : K → ℝ)
    (hx : (∑ i,∑ j,(L i j : ℝ)*x i*x j)<0) :
    ∃ z : K → ℤ, (∑ i,∑ j,L i j*z i*z j)<0 := by
  classical
  let Q := fun y : K → ℝ => ∑ i,∑ j,(L i j : ℝ)*y i*y j
  have hcont : Continuous Q := by dsimp [Q]; fun_prop
  have hd : DenseRange (fun q : K → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hd.exists_mem_open (isOpen_lt hcont continuous_const) ⟨x, hx⟩
  change Q (fun i => (q i : ℝ))<0 at hq
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) q
  choose z hz using hd
  have hzreal (i : K) : (z i : ℝ)=(d.val : ℝ)*(q i : ℝ) := by
    have he : (z i : ℚ)=(d.val : ℚ)*q i := by
      simpa [Algebra.smul_def] using hz i
    exact_mod_cast he
  have hdint : d.val ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hdreal : (d.val : ℝ) ≠ 0 := by exact_mod_cast hdint
  have he : Q (fun i => (z i : ℝ))=(d.val : ℝ)^2*Q (fun i => (q i : ℝ)) := by
    dsimp [Q]
    simp_rw [hzreal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hzneg : Q (fun i => (z i : ℝ))<0 := by
    rw [he]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hdreal) hq
  refine ⟨z, ?_⟩
  dsimp [Q] at hzneg
  exact_mod_cast hzneg

def integerQuadratic {K : Type*} [Fintype K] (L : Matrix K K ℤ) (z : K → ℤ) : ℤ :=
  ∑ i,∑ j,L i j*z i*z j

def integerPhaseCast {n : ℕ} (z : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ := fun i a => (z i a : ℝ)

theorem phase_integer_direction_second {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (z : Matrix (Fin n) (Fin n) ℤ) :
    deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast z))) 0 =
      (integerQuadratic (integerPhaseHessian H) (fun p => z p.1 p.2) : ℝ) := by
  rw [phase_hessian_quadratic_identification H hH]
  unfold integerQuadratic
  push_cast
  simp only [integerPhaseCast]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integer_phase_direction_exists {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ z : Matrix (Fin n) (Fin n) ℤ,
      integerQuadratic (integerPhaseHessian H) (fun p => z p.1 p.2)<0 ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast z))) 0<0 := by
  obtain ⟨u,hu⟩ := (phase_strict_saddle_classification hn H hH).2 hnot
  rw [phase_hessian_quadratic_identification H hH] at hu
  have he : (∑ i : Fin n × Fin n,∑ j : Fin n × Fin n,
      (integerPhaseHessian H i j : ℝ)*u i.1 i.2*u j.1 j.2) =
      ∑ i : Fin n × Fin n,u i.1 i.2*(∑ j : Fin n × Fin n,
        (integerPhaseHessian H i j : ℝ)*u j.1 j.2) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨z,hz⟩ := integer_negative_quadratic_of_real (integerPhaseHessian H)
    (fun p => u p.1 p.2) (he.trans_lt hu)
  refine ⟨fun i a => z (i,a),hz,?_⟩
  rw [phase_integer_direction_second H hH]
  exact_mod_cast hz

def negativeQuadraticCode {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (k : ℕ) : Prop :=
  match Encodable.decode (α := K → ℤ) k with
  | none => False
  | some z => integerQuadratic L z < 0

instance negativeQuadraticCode_decidable {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (k : ℕ) : Decidable (negativeQuadraticCode L k) := by
  unfold negativeQuadraticCode
  split <;> infer_instance

theorem negativeQuadraticCode_exists {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (h : ∃ z : K → ℤ, integerQuadratic L z < 0) :
    ∃ k, negativeQuadraticCode L k := by
  obtain ⟨z,hz⟩ := h
  refine ⟨Encodable.encode z, ?_⟩
  simpa only [negativeQuadraticCode, Encodable.encodek] using hz

def firstNegativeQuadraticVector {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (h : ∃ k, negativeQuadraticCode L k) : K → ℤ :=
  (Encodable.decode (α := K → ℤ) (Nat.find h)).getD (fun _ => 0)

theorem firstNegativeQuadraticVector_spec {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (h : ∃ k, negativeQuadraticCode L k) :
    integerQuadratic L (firstNegativeQuadraticVector L h)<0 ∧
      ∀ k < Nat.find h, ¬negativeQuadraticCode L k := by
  constructor
  · have hs := Nat.find_spec h
    unfold negativeQuadraticCode at hs
    unfold firstNegativeQuadraticVector
    cases hd : Encodable.decode (α := K → ℤ) (Nat.find h) with
    | none => simp only [hd] at hs
    | some z => simpa only [hd, Option.getD_some] using hs
  · intro k hk
    exact Nat.find_min h hk

theorem integer_phase_escape_search {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ h : ∃ k, negativeQuadraticCode (integerPhaseHessian H) k,
      integerQuadratic (integerPhaseHessian H)
        (firstNegativeQuadraticVector (integerPhaseHessian H) h)<0 ∧
      (∀ k < Nat.find h, ¬negativeQuadraticCode (integerPhaseHessian H) k) ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast
        (fun i a => firstNegativeQuadraticVector (integerPhaseHessian H) h (i,a))))) 0<0 := by
  obtain ⟨z,hz,_⟩ := integer_phase_direction_exists hn H hH hnot
  let h := negativeQuadraticCode_exists (integerPhaseHessian H) ⟨fun p => z p.1 p.2,hz⟩
  refine ⟨h,(firstNegativeQuadraticVector_spec _ h).1,
    (firstNegativeQuadraticVector_spec _ h).2,?_⟩
  rw [phase_integer_direction_second H hH]
  exact_mod_cast (firstNegativeQuadraticVector_spec (integerPhaseHessian H) h).1

end PhaseGeometry
