/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.PhaseSaddle
@[expose] public section
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise

theorem realRowGram_symmetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    realRowGram H i j = realRowGram H j i := by
  unfold realRowGram
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem phaseFirstGram_antisymmetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    phaseFirstGram H u i j = -phaseFirstGram H u j i := by
  unfold phaseFirstGram
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem phaseFirstGram_single {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (p c i j : Fin n) :
    phaseFirstGram H (Matrix.single p c (1 : ℝ)) i j =
      (if i = p then (H i c : ℝ)*(H j c : ℝ) else 0) -
      (if j = p then (H i c : ℝ)*(H j c : ℝ) else 0) := by
  by_cases hi : i = p <;> by_cases hj : j = p
  all_goals try have hpi := Ne.symm hi
  all_goals try have hpj := Ne.symm hj
  all_goals simp_all [phaseFirstGram, Matrix.single_apply, mul_ite, mul_sub, Finset.sum_sub_distrib]

theorem phaseRowSecond_single {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) (p c i j : Fin n) :
    phaseRowSecond H u (Matrix.single p c (1 : ℝ)) i j =
      (if i = p then (H i c : ℝ)*(H j c : ℝ)*(u i c-u j c) else 0) -
      (if j = p then (H i c : ℝ)*(H j c : ℝ)*(u i c-u j c) else 0) := by
  by_cases hi : i = p <;> by_cases hj : j = p
  all_goals try have hpi := Ne.symm hi
  all_goals try have hpj := Ne.symm hj
  all_goals simp_all [phaseRowSecond, Matrix.single_apply, mul_ite, mul_sub, Finset.sum_sub_distrib]

theorem phaseBilinearForm_single {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) (p c : Fin n) :
    phaseBilinearForm H u (Matrix.single p c (1 : ℝ)) =
      4 * ∑ j, (H p c : ℝ)*(H j c : ℝ)*
        (phaseFirstGram H u p j-realRowGram H p j*(u p c-u j c)) := by
  let f := fun i j : Fin n => phaseFirstGram H u i j*(H i c : ℝ)*(H j c : ℝ)-
    realRowGram H i j*(H i c : ℝ)*(H j c : ℝ)*(u i c-u j c)
  have he (i j : Fin n) : phaseFirstGram H u i j*
      phaseFirstGram H (Matrix.single p c (1 : ℝ)) i j-
      realRowGram H i j*phaseRowSecond H u (Matrix.single p c (1 : ℝ)) i j =
      (if i=p then f i j else 0)-(if j=p then f i j else 0) := by
    rw [phaseFirstGram_single, phaseRowSecond_single]
    dsimp [f]
    split_ifs <;> ring
  have hf (i j : Fin n) : f i j = -f j i := by
    dsimp [f]
    rw [phaseFirstGram_antisymmetric H u i j, realRowGram_symmetric H i j]
    ring
  rw [phaseBilinearForm_row_value]
  simp_rw [he, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : (∑ i, f i p) = -(∑ j, f p j) := by
    simp_rw [hf _ p]
    rw [Finset.sum_neg_distrib]
  have hterm : (∑ j, (H p c : ℝ)*(H j c : ℝ)*
      (phaseFirstGram H u p j-realRowGram H p j*(u p c-u j c))) = ∑ j, f p j := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    ring
  rw [hsum, hterm]
  ring


noncomputable def rowCubic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (i a : Fin n) : ℝ := ∑ j, realRowGram H i j*(H j a : ℝ)

theorem columnPairDirection_basis_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b) (i : Fin n) :
    phaseBilinearForm H (columnPairDirection H a b) (Matrix.single i a (1 : ℝ)) =
      4*((H i a : ℝ)*rowCubic H i b-(H i b : ℝ)*rowCubic H i a) := by
  rw [phaseBilinearForm_single]
  simp_rw [columnPairDirection_firstGram H hH]
  congr 1
  unfold rowCubic
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [columnPairDirection, ite_true, ite_eq_right hab, add_zero, zero_sub]
  have hi := sign_real_square H hH i a
  have hj := sign_real_square H hH j a
  linear_combination -(realRowGram H i j*(H i b : ℝ)*(H j a : ℝ))*hi +
    (realRowGram H i j*(H i a : ℝ)*(H j b : ℝ))*hj

theorem columnPairDirection_swap {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : columnPairDirection H a b = columnPairDirection H b a := by
  ext i c
  simp only [columnPairDirection]
  split_ifs <;> ring

theorem columnPairDirection_basis {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b) (i c : Fin n) :
    phaseBilinearForm H (columnPairDirection H a b) (Matrix.single i c (1 : ℝ)) =
      (if c=a then 4*((H i a : ℝ)*rowCubic H i b-(H i b : ℝ)*rowCubic H i a) else 0) +
      (if c=b then 4*((H i b : ℝ)*rowCubic H i a-(H i a : ℝ)*rowCubic H i b) else 0) := by
  by_cases hca : c=a
  · subst c
    simpa [hab] using columnPairDirection_basis_left H hH a b hab i
  · by_cases hcb : c=b
    · subst c
      rw [columnPairDirection_swap H a b]
      simpa [hca] using columnPairDirection_basis_left H hH b a hab.symm i
    · rw [phaseBilinearForm_single]
      simp [columnPairDirection_firstGram H hH, columnPairDirection, hca, hcb]

theorem bilinear_right_coordinate_expansion {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    B u v = ∑ p : Fin n × Fin n, v p.1 p.2*B u (Matrix.single p.1 p.2 (1 : ℝ)) := by
  conv_lhs => rw [matrix_single_expansion v]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem columnPairDirection_quadratic_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b) :
    phaseBilinearForm H (columnPairDirection H a b) (columnPairDirection H a b) = 0 := by
  rw [bilinear_right_coordinate_expansion]
  simp_rw [columnPairDirection_basis H hH a b hab]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [columnPairDirection, ite_true, ite_eq_right hab, ite_eq_right hab.symm, add_zero, zero_add]
  ring

theorem phase_psd_column_cubic_relation {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hpos : ∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u)
    (i a b : Fin n) : (H i a : ℝ)*rowCubic H i b = (H i b : ℝ)*rowCubic H i a := by
  by_cases hab : a=b
  · subst b; rfl
  · have hz := positive_semidefinite_zero_orthogonal (phaseBilinearForm H)
      (phaseBilinearForm_symmetric H) hpos (columnPairDirection H a b)
      (columnPairDirection_quadratic_zero H hH a b hab) (Matrix.single i a (1 : ℝ))
    rw [columnPairDirection_basis_left H hH a b hab i] at hz
    linarith

theorem phaseBilinearForm_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    phaseBilinearForm H.transpose u.transpose v.transpose = phaseBilinearForm H u v := by
  rw [phaseBilinearForm_value, phaseBilinearForm_value]
  congr 1
  have he (i j a b : Fin n) : rectangleWeight H.transpose i j a b*
      rectangleAngle u.transpose i j a b*rectangleAngle v.transpose i j a b =
      rectangleWeight H a b i j*rectangleAngle u a b i j*rectangleAngle v a b i j := by
    simp only [rectangleWeight, rectangleAngle, Matrix.transpose_apply]
    ring
  simp_rw [he]
  let f := fun (p q : Fin n × Fin n) => rectangleWeight H p.1 p.2 q.1 q.2*
    rectangleAngle u p.1 p.2 q.1 q.2*rectangleAngle v p.1 p.2 q.1 q.2
  have hs : (∑ p, ∑ q, f q p) = ∑ q, ∑ p, f q p := Finset.sum_comm
  simpa only [f, Fintype.sum_prod_type] using hs

theorem rowCubic_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i a : Fin n) :
    rowCubic H.transpose a i = rowCubic H i a := by
  unfold rowCubic realRowGram
  simp only [Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem phase_psd_row_cubic_relation {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hpos : ∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u)
    (i j a : Fin n) : (H i a : ℝ)*rowCubic H j a = (H j a : ℝ)*rowCubic H i a := by
  have ht : Indexed.IsSign H.transpose := fun a i => hH i a
  have hp : ∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H.transpose u u := by
    intro u
    have he := phaseBilinearForm_transpose H u.transpose u.transpose
    simp only [Matrix.transpose_transpose] at he
    rw [he]
    exact hpos u.transpose
  have hr := phase_psd_column_cubic_relation H.transpose ht hp a i j
  simpa only [Matrix.transpose_apply, rowCubic_transpose] using hr

theorem phase_psd_uniform_cubic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hpos : ∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u)
    (o : Fin n) : ∃ l : ℝ, ∀ i a, rowCubic H i a = l*(H i a : ℝ) := by
  refine ⟨(H o o : ℝ)*rowCubic H o o, ?_⟩
  intro i a
  have hc := phase_psd_column_cubic_relation H hH hpos i a o
  have hr := phase_psd_row_cubic_relation H hH hpos i o o
  have hi := sign_real_square H hH i o
  have ho := sign_real_square H hH o o
  have hci : rowCubic H i a = (H i o : ℝ)*(H i a : ℝ)*rowCubic H i o := by
    linear_combination -(H i o : ℝ)*hc - rowCubic H i a*hi
  have hio : rowCubic H i o = (H o o : ℝ)*(H i o : ℝ)*rowCubic H o o := by
    linear_combination -(H o o : ℝ)*hr - rowCubic H i o*ho
  rw [hci, hio]
  linear_combination ((H i a : ℝ)*(H o o : ℝ)*rowCubic H o o)*hi

end PhaseGeometry
