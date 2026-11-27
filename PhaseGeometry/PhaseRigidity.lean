/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.PhasePairs
public import PhaseGeometry.HadamardBridge
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
@[expose] public section
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise

def realSignMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i a => (H i a : ℝ)

noncomputable def realGramMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  realRowGram H

theorem realRowGram_diagonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (i : Fin n) : realRowGram H i i = (n : ℝ) := by
  unfold realRowGram
  simp_rw [← sq, sign_real_square H hH]
  simp

theorem realRowGram_matrix_product {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    realRowGram H = realSignMatrix H*(realSignMatrix H).transpose := rfl

theorem rowCubic_matrix_product {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    rowCubic H = realGramMatrix H*realSignMatrix H := rfl

theorem phase_psd_invertible_orthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hpos : ∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u)
    (hdet : IsUnit (realSignMatrix H).det) (o : Fin n) :
    ∀ i j, realRowGram H i j = if i=j then (n : ℝ) else 0 := by
  obtain ⟨l, hl⟩ := phase_psd_uniform_cubic H hH hpos o
  have he : realGramMatrix H*realSignMatrix H =
      (l • (1 : Matrix (Fin n) (Fin n) ℝ))*realSignMatrix H := by
    rw [Matrix.smul_mul, Matrix.one_mul, ← rowCubic_matrix_product]
    ext i a
    exact hl i a
  have hg : realGramMatrix H = l • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hx := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M*(realSignMatrix H)⁻¹) he
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] using hx
  have hd := congrFun (congrFun hg o) o
  have hn : (n : ℝ)=l := by
    simpa only [realGramMatrix, realRowGram_diagonal H hH, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hd
  intro i j
  change realGramMatrix H i j = _
  rw [hg, ← hn]
  simp [Matrix.one_apply]

theorem uniform_cubic_gram_square {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (l : ℝ) (hl : ∀ i a, rowCubic H i a = l*(H i a : ℝ)) :
    realGramMatrix H*realGramMatrix H = l • realGramMatrix H := by
  have hc : realGramMatrix H*realSignMatrix H = l • realSignMatrix H := by
    rw [← rowCubic_matrix_product]
    ext i a
    exact hl i a
  have hg : realGramMatrix H = realSignMatrix H*(realSignMatrix H).transpose := rfl
  calc
    realGramMatrix H*realGramMatrix H =
        (realGramMatrix H*realSignMatrix H)*(realSignMatrix H).transpose := by
      simp only [hg, Matrix.mul_assoc]
    _ = (l • realSignMatrix H)*(realSignMatrix H).transpose := by rw [hc]
    _ = l • realGramMatrix H := by rw [Matrix.smul_mul, ← hg]

theorem uniform_cubic_scalar_lower_bound {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (l : ℝ)
    (hl : ∀ i a, rowCubic H i a = l*(H i a : ℝ)) (o : Fin n) : (n : ℝ) ≤ l := by
  have he := congrFun (congrFun (uniform_cubic_gram_square H l hl) o) o
  change (∑ j, realRowGram H o j*realRowGram H j o)=l*realRowGram H o o at he
  simp_rw [realRowGram_symmetric H _ o] at he
  rw [realRowGram_diagonal H hH] at he
  have hb : realRowGram H o o*realRowGram H o o ≤ ∑ j, realRowGram H o j*realRowGram H o j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ o)
  rw [realRowGram_diagonal H hH] at hb
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt o.isLt
  nlinarith

noncomputable def signedPhase {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i a => (H i a : ℝ)*X i a

theorem signedPhase_kernel_basis {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (l : ℝ)
    (hl : ∀ i a, rowCubic H i a = l*(H i a : ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hfirst : ∀ i j, phaseFirstGram H (signedPhase H X) i j=0)
    (hker : ∀ i c, (∑ j,realRowGram H i j*X j c)=0) (i c : Fin n) :
    phaseBilinearForm H (signedPhase H X) (Matrix.single i c (1 : ℝ)) =
      -4*l*signedPhase H X i c := by
  rw [phaseBilinearForm_single]
  simp_rw [hfirst]
  have he (j : Fin n) : (H i c : ℝ)*(H j c : ℝ)*
      (0-realRowGram H i j*(signedPhase H X i c-signedPhase H X j c)) =
      (-X i c)*(realRowGram H i j*(H j c : ℝ)) +
      (H i c : ℝ)*(realRowGram H i j*X j c) := by
    dsimp [signedPhase]
    have hi := sign_real_square H hH i c
    have hj := sign_real_square H hH j c
    linear_combination -(realRowGram H i j*(H j c : ℝ)*X i c)*hi +
      ((H i c : ℝ)*realRowGram H i j*X j c)*hj
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  change 4*((-X i c)*rowCubic H i c+(H i c : ℝ)*(∑ j,realRowGram H i j*X j c)) = _
  rw [hl, hker]
  dsimp [signedPhase]
  ring

theorem signedPhase_kernel_quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (l : ℝ)
    (hl : ∀ i a, rowCubic H i a = l*(H i a : ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hfirst : ∀ i j, phaseFirstGram H (signedPhase H X) i j=0)
    (hker : ∀ i c, (∑ j,realRowGram H i j*X j c)=0) :
    phaseBilinearForm H (signedPhase H X) (signedPhase H X) =
      -4*l*(∑ p : Fin n × Fin n,(signedPhase H X p.1 p.2)^2) := by
  rw [bilinear_right_coordinate_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [signedPhase_kernel_basis H hH l hl X hfirst hker]
  ring

theorem realGram_left_null {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ℝ) (hu : ∀ a, (∑ j,(H j a : ℝ)*u j)=0) (i : Fin n) :
    (∑ j,realRowGram H i j*u j)=0 := by
  calc
    _ = ∑ a,(H i a : ℝ)*(∑ j,(H j a : ℝ)*u j) := by
      unfold realRowGram
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp_rw [hu]; simp

theorem signed_outer_firstGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u v : Fin n → ℝ)
    (hv : ∀ i, (∑ a,(H i a : ℝ)*v a)=0) (i j : Fin n) :
    phaseFirstGram H (signedPhase H (fun i a => u i*v a)) i j=0 := by
  have he (a : Fin n) : (H i a : ℝ)*(H j a : ℝ)*
      (signedPhase H (fun i a => u i*v a) i a-signedPhase H (fun i a => u i*v a) j a) =
      u i*((H j a : ℝ)*v a)-u j*((H i a : ℝ)*v a) := by
    dsimp [signedPhase]
    have hi := sign_real_square H hH i a
    have hj := sign_real_square H hH j a
    linear_combination (u i*(H j a : ℝ)*v a)*hi - (u j*(H i a : ℝ)*v a)*hj
  unfold phaseFirstGram
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hv]
  ring

theorem signed_outer_negative {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (l : ℝ) (hlpos : 0 < l)
    (hl : ∀ i a, rowCubic H i a = l*(H i a : ℝ))
    (u v : Fin n → ℝ) (hu : ∀ a, (∑ j,(H j a : ℝ)*u j)=0)
    (hv : ∀ i, (∑ a,(H i a : ℝ)*v a)=0) (i a : Fin n)
    (hui : u i ≠ 0) (hva : v a ≠ 0) :
    phaseBilinearForm H (signedPhase H (fun i a => u i*v a))
      (signedPhase H (fun i a => u i*v a)) < 0 := by
  have hker (i c : Fin n) : (∑ j,realRowGram H i j*(u j*v c))=0 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, realGram_left_null H u hu, zero_mul]
  rw [signedPhase_kernel_quadratic H hH l hl _ (signed_outer_firstGram H hH u v hv) hker]
  have hs : (H i a : ℝ) ≠ 0 := by
    have hh := sign_real_square H hH i a
    intro hz
    rw [hz] at hh
    norm_num at hh
  have hentry : signedPhase H (fun i a => u i*v a) i a ≠ 0 :=
    mul_ne_zero hs (mul_ne_zero hui hva)
  have hsum : 0 < ∑ p : Fin n × Fin n,(signedPhase H (fun i a => u i*v a) p.1 p.2)^2 := by
    apply Finset.sum_pos'
    · intro p _; exact sq_nonneg _
    · exact ⟨(i,a), Finset.mem_univ _, sq_pos_of_ne_zero hentry⟩
  exact mul_neg_of_neg_of_pos (by linarith) hsum

theorem phase_psd_iff_orthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (o : Fin n) :
    (∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u) ↔
      ∀ i j, realRowGram H i j = if i=j then (n : ℝ) else 0 := by
  constructor
  · intro hpos
    by_cases hdet : IsUnit (realSignMatrix H).det
    · exact phase_psd_invertible_orthogonal H hH hpos hdet o
    · have hd : (realSignMatrix H).det=0 := by
        by_contra hn
        exact hdet (isUnit_iff_ne_zero.mpr hn)
      obtain ⟨v, hv, hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := realSignMatrix H)).mpr hd
      have hdt : (realSignMatrix H).transpose.det=0 := by
        simpa only [Matrix.det_transpose] using hd
      obtain ⟨u, hu, hAu⟩ :=
        (Matrix.exists_mulVec_eq_zero_iff (M := (realSignMatrix H).transpose)).mpr hdt
      obtain ⟨i, hui⟩ := Function.ne_iff.mp hu
      obtain ⟨a, hva⟩ := Function.ne_iff.mp hv
      have hu' (c : Fin n) : (∑ j,(H j c : ℝ)*u j)=0 := by
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, realSignMatrix, Pi.zero_apply]
          using congrFun hAu c
      have hv' (j : Fin n) : (∑ c,(H j c : ℝ)*v c)=0 := by
        simpa only [Matrix.mulVec, dotProduct, realSignMatrix, Pi.zero_apply] using congrFun hAv j
      obtain ⟨l, hl⟩ := phase_psd_uniform_cubic H hH hpos o
      have hb := uniform_cubic_scalar_lower_bound H hH l hl o
      have hn : (0 : ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt o.isLt
      have hlpos : 0<l := lt_of_lt_of_le hn hb
      have hneg := signed_outer_negative H hH l hlpos hl u v hu' hv' i a hui hva
      exact False.elim (not_lt_of_ge (hpos _) hneg)
  · intro horth u
    exact phaseBilinearForm_nonneg_of_orthogonal H horth u

theorem phase_strict_saddle {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (o : Fin n)
    (hnot : ¬∀ i j, realRowGram H i j = if i=j then (n : ℝ) else 0) :
    ∃ u : Matrix (Fin n) (Fin n) ℝ,
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0 < 0 := by
  have hp : ¬∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u :=
    fun h => hnot ((phase_psd_iff_orthogonal H hH o).mp h)
  push Not at hp
  obtain ⟨u, hu⟩ := hp
  refine ⟨u, ?_⟩
  rw [phaseBilinearForm_actual_second H hH]
  exact hu

theorem realGram_orthogonal_iff_hadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (o : Fin n) :
    (∀ i j, realRowGram H i j = if i=j then (n : ℝ) else 0) ↔ Matrix.IsHadamard H := by
  letI : Nonempty (Fin n) := ⟨o⟩
  rw [integer_hadamard_iff_rows]
  constructor
  · intro hg
    refine ⟨hH, ?_⟩
    intro i j
    have hij := hg i j
    unfold realRowGram at hij
    change (∑ a,H i a*H j a) = _
    simpa only [Fintype.card_fin] using (by exact_mod_cast hij :
      (∑ a,H i a*H j a) = if i=j then (n : ℤ) else 0)
  · rintro ⟨_, hg⟩ i j
    have hij := hg i j
    simp only [Fintype.card_fin] at hij
    unfold gramOn at hij
    unfold realRowGram
    exact_mod_cast hij

theorem phase_strict_saddle_classification {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) :
    ((∀ u : Matrix (Fin n) (Fin n) ℝ,
      0 ≤ deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0) ↔ Matrix.IsHadamard H) ∧
    (¬Matrix.IsHadamard H → ∃ u : Matrix (Fin n) (Fin n) ℝ,
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0 < 0) := by
  let o : Fin n := ⟨0, by omega⟩
  constructor
  · simp_rw [phaseBilinearForm_actual_second H hH]
    exact (phase_psd_iff_orthogonal H hH o).trans (realGram_orthogonal_iff_hadamard H hH o)
  · intro hnot
    apply phase_strict_saddle H hH o
    intro horth
    exact hnot ((realGram_orthogonal_iff_hadamard H hH o).mp horth)

end PhaseGeometry
