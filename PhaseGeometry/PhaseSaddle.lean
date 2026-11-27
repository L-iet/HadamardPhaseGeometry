/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.PhaseHessian
public import PhaseGeometry.Escape
@[expose] public section
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise

noncomputable def rectangleAngleLinear {n : ℕ} (i j a b : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun θ := rectangleAngle θ i j a b
  map_add' u v := rectangleAngle_add u v i j a b
  map_smul' c u := by
    simpa only [RingHom.id_apply,smul_eq_mul] using rectangleAngle_smul u c i j a b

noncomputable def phaseBilinearForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
  -(∑ r : RectangleIndex n,rectangleWeight H r.1.1 r.1.2 r.2.1 r.2.2 •
    (rectangleAngleLinear r.1.1 r.1.2 r.2.1 r.2.2).smulRight
      (rectangleAngleLinear r.1.1 r.1.2 r.2.1 r.2.2))

theorem phaseBilinearForm_value {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    phaseBilinearForm H u v= -(∑ i,∑ j,∑ a,∑ b,rectangleWeight H i j a b*
      rectangleAngle u i j a b*rectangleAngle v i j a b) := by
  simp [phaseBilinearForm,rectangleAngleLinear,
    Fintype.sum_prod_type,smul_eq_mul,mul_assoc]

theorem phaseBilinearForm_actual_mixed {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u v : Matrix (Fin n) (Fin n) ℝ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => phaseEnergy H (s • u+t • v)) 0) 0=
      phaseBilinearForm H u v := by
  rw [phaseEnergy_mixed_derivative_ordered H hH,phaseBilinearForm_value]

theorem phaseBilinearForm_actual_second {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u : Matrix (Fin n) (Fin n) ℝ) :
    deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0=phaseBilinearForm H u u := by
  rw [phaseEnergy_line_second_derivative H hH,phaseBilinearForm_value]
  simp only [pow_two,mul_assoc]

theorem phaseBilinearForm_symmetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) : phaseBilinearForm H u v=phaseBilinearForm H v u := by
  rw [phaseBilinearForm_value,phaseBilinearForm_value]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem matrix_single_expansion {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) :
    u=∑ p : Fin n × Fin n,u p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  have hr (a : Fin n) : (∑ b : Fin n,u a b*(Matrix.single a b (1 : ℝ)) i j)=
      if a=i then u i j else 0 := by
    by_cases ha : a=i
    · subst a
      simp [Matrix.single_apply,mul_ite]
    · simp [Matrix.single_apply,mul_ite,ha]
  simp_rw [hr]
  simp

theorem bilinear_coordinate_expansion {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    B u v=∑ p : Fin n × Fin n,u p.1 p.2*(∑ q : Fin n × Fin n,
      B (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single q.1 q.2 (1 : ℝ))*v q.1 q.2) := by
  calc
    _ = B (∑ p : Fin n × Fin n,u p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ))
        (∑ q : Fin n × Fin n,v q.1 q.2 • Matrix.single q.1 q.2 (1 : ℝ)) := by
      rw [← matrix_single_expansion u,← matrix_single_expansion v]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring

theorem phaseBilinearForm_basis {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (p q : Fin n × Fin n) :
    phaseBilinearForm H (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single q.1 q.2 (1 : ℝ))=
      (integerPhaseHessian H p q : ℝ) := by
  exact (phaseBilinearForm_actual_mixed H hH _ _).symm.trans
    (integerPhaseHessian_actual_mixed H hH p q)

theorem phase_hessian_quadratic_identification {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u : Matrix (Fin n) (Fin n) ℝ) :
    deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0=
      ∑ p : Fin n × Fin n,u p.1 p.2*(∑ q : Fin n × Fin n,(integerPhaseHessian H p q : ℝ)*u q.1 q.2) := by
  rw [phaseBilinearForm_actual_second H hH,bilinear_coordinate_expansion]
  simp_rw [phaseBilinearForm_basis H hH]

theorem weighted_cross_variance {α : Type*} [Fintype α] (c x y : α → ℝ) :
    (∑ a,∑ b,c a*c b*(x a-x b)*(y a-y b))=
      2*((∑ a,c a)*(∑ a,c a*x a*y a)-(∑ a,c a*x a)*(∑ a,c a*y a)) := by
  have he (a b : α) : c a*c b*(x a-x b)*(y a-y b)=
      (c a*x a*y a)*c b+c a*(c b*x b*y b)-(c a*x a)*(c b*y b)-(c a*y a)*(c b*x b) := by ring
  calc
    _ = ∑ a,∑ b,((c a*x a*y a)*c b+c a*(c b*x b*y b)-
        (c a*x a)*(c b*y b)-(c a*y a)*(c b*x b)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact he a b
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
      ring

noncomputable def realRowGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℝ :=
  ∑ a,(H i a : ℝ)*(H j a : ℝ)

noncomputable def phaseFirstGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ a,(H i a : ℝ)*(H j a : ℝ)*(u i a-u j a)

noncomputable def phaseRowSecond {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ a,(H i a : ℝ)*(H j a : ℝ)*(u i a-u j a)*(v i a-v j a)

theorem phaseBilinearForm_row_value {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    phaseBilinearForm H u v=2*(∑ i : Fin n,∑ j : Fin n,(phaseFirstGram H u i j*phaseFirstGram H v i j - 
      realRowGram H i j*phaseRowSecond H u v i j)) := by
  have hs (i j : Fin n) : (∑ a,∑ b,rectangleWeight H i j a b*
      rectangleAngle u i j a b*rectangleAngle v i j a b)=
      2*(realRowGram H i j*phaseRowSecond H u v i j - phaseFirstGram H u i j*phaseFirstGram H v i j) :=
    weighted_cross_variance (fun a => (H i a : ℝ)*(H j a : ℝ))
      (fun a => u i a-u j a) (fun a => v i a-v j a)
  rw [phaseBilinearForm_value]
  simp_rw [hs,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem phaseBilinearForm_nonneg_of_orthogonal {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ)
    (horth : ∀ i j, realRowGram H i j = if i = j then (n : ℝ) else 0)
    (u : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ phaseBilinearForm H u u := by
  rw [phaseBilinearForm_row_value]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases hij : i = j
  · subst j
    simp [phaseFirstGram, phaseRowSecond]
  · rw [horth i j, ite_eq_right hij, zero_mul, sub_zero]
    exact mul_self_nonneg _

theorem phase_energy_second_nonnegative_of_orthogonal {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (horth : ∀ i j, realRowGram H i j = if i = j then (n : ℝ) else 0)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0 := by
  rw [phaseBilinearForm_actual_second H hH]
  exact phaseBilinearForm_nonneg_of_orthogonal H horth u

noncomputable def columnPairDirection {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := fun i c =>
  (if c = a then (H i a : ℝ) * (H i b : ℝ) else 0) +
  (if c = b then (H i a : ℝ) * (H i b : ℝ) else 0)

theorem sign_real_square {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (i a : Fin n) : (H i a : ℝ)^2 = 1 := by
  rcases hH i a with h | h <;> simp [h]

theorem columnPairDirection_firstGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b i j : Fin n) :
    phaseFirstGram H (columnPairDirection H a b) i j = 0 := by
  have he (c : Fin n) :
      (H i c : ℝ)*(H j c : ℝ)*
        (columnPairDirection H a b i c-columnPairDirection H a b j c) =
      (if c = a then (H j a : ℝ)*(H i b : ℝ)-(H i a : ℝ)*(H j b : ℝ) else 0) +
      (if c = b then (H i a : ℝ)*(H j b : ℝ)-(H j a : ℝ)*(H i b : ℝ) else 0) := by
    have hia := sign_real_square H hH i a
    have hja := sign_real_square H hH j a
    have hib := sign_real_square H hH i b
    have hjb := sign_real_square H hH j b
    by_cases hca : c = a <;> by_cases hcb : c = b
    · subst c; have hab : a = b := hcb; subst b
      simp only [columnPairDirection, ite_true]
      have hz : (H i a : ℝ)*(H i a : ℝ)+(H i a : ℝ)*(H i a : ℝ)-
          ((H j a : ℝ)*(H j a : ℝ)+(H j a : ℝ)*(H j a : ℝ))=0 := by nlinarith
      rw [hz]; ring
    · subst c
      simp only [columnPairDirection, ite_true, ite_eq_right hcb, add_zero]
      linear_combination ((H j a : ℝ)*(H i b : ℝ))*hia - ((H i a : ℝ)*(H j b : ℝ))*hja
    · subst c
      simp only [columnPairDirection, ite_eq_right hca, ite_true, zero_add]
      linear_combination ((H i a : ℝ)*(H j b : ℝ))*hib - ((H j a : ℝ)*(H i b : ℝ))*hjb
    · simp [columnPairDirection, hca, hcb]
  unfold phaseFirstGram
  simp_rw [he, Finset.sum_add_distrib]
  simp

end PhaseGeometry
