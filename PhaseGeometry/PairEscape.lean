/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.IntegerEscape
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise

theorem integer_quadratic_row_bound {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (hsym : ∀ i j,L i j=L j i)
    (bound : ℤ) (hbound : ∀ i,(∑ j,|L i j|) ≤ bound) (w : K → ℤ) :
    integerQuadratic L w  ≤  bound*(∑ i,(w i)^2) := by
  have he (i j : K) : 2*(L i j*w i*w j) ≤ |L i j| * ((w i)^2+(w j)^2) := by
    by_cases h : 0 ≤ L i j
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sq_nonneg (w i-w j))]
    · have hn : L i j ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos hn]
      nlinarith [mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (w i+w j))]
  have hsum : 2*integerQuadratic L w  ≤  ∑ i,∑ j,|L i j| * ((w i)^2+(w j)^2) := by
    unfold integerQuadratic
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum (fun j _ => he i j)
  have hswap : (∑ i,∑ j,|L i j| * (w j)^2) = ∑ i,∑ j,|L i j| * (w i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  have hexpand : (∑ i,∑ j,|L i j| * ((w i)^2+(w j)^2)) =
      2*(∑ i,(∑ j,|L i j|)*(w i)^2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hexpand] at hsum
  have hb : (∑ i,(∑ j,|L i j|)*(w i)^2)  ≤  bound*(∑ i,(w i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)
  omega

def integerBilinear {K : Type*} [Fintype K] (L : Matrix K K ℤ) (v w : K → ℤ) : ℤ :=
  ∑ i,∑ j,L i j*v i*w j

theorem integerBilinear_symm {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (hs : ∀ i j,L i j=L j i) (v w : K → ℤ) :
    integerBilinear L v w=integerBilinear L w v := by
  unfold integerBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

theorem integerBilinear_image {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (v w : K → ℤ)
    (hw : ∀ i,w i=∑ j,L i j*v j) : integerBilinear L w v=∑ i,(w i)^2 := by
  unfold integerBilinear
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = w i*(∑ j,L i j*v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (w i)^2 := by rw [← hw]; ring

theorem integer_quadratic_escape_expansion {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (v w : K → ℤ) (c : ℤ) :
    integerQuadratic L (fun i => c*v i-w i)=
      c^2*integerQuadratic L v-c*integerBilinear L v w-
      c*integerBilinear L w v+integerQuadratic L w := by
  have he (i j : K) : L i j*(c*v i-w i)*(c*v j-w j)=
      c^2*(L i j*v i*v j)-c*(L i j*v i*w j)-c*(L i j*w i*v j)+L i j*w i*w j := by ring
  unfold integerQuadratic integerBilinear
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem integer_pair_kernel_escape {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (hs : ∀ i j,L i j=L j i)
    (v w : K → ℤ) (hw : ∀ i,w i=∑ j,L i j*v j)
    (hz : integerQuadratic L v=0) (hne : w ≠ 0)
    (bound : ℤ) (hb : 0 ≤ bound) (hbound : ∀ i,(∑ j,|L i j|) ≤ bound) :
    integerQuadratic L (fun i => (bound+1)*v i-w i)  ≤ 
      -(bound+2)*(∑ i,(w i)^2) ∧
    integerQuadratic L (fun i => (bound+1)*v i-w i)<0 := by
  classical
  have hpos : 0<∑ i,(w i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have him := integerBilinear_image L v w hw
  have hsym := integerBilinear_symm L hs v w
  have hboundw := integer_quadratic_row_bound L hs bound hbound w
  have he := integer_quadratic_escape_expansion L v w (bound+1)
  rw [hz, hsym, him] at he
  have hmargin : integerQuadratic L (fun i => (bound+1)*v i-w i)  ≤ 
      -(bound+2)*(∑ i,(w i)^2) := by nlinarith
  refine ⟨hmargin,lt_of_le_of_lt hmargin ?_⟩
  exact mul_neg_of_neg_of_pos (by omega) hpos

def integerHessianImage {n : ℕ} (H z : Matrix (Fin n) (Fin n) ℤ)
    (p : Fin n × Fin n) : ℤ := ∑ q : Fin n × Fin n,integerPhaseHessian H p q*z q.1 q.2

def integerColumnPair {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i c =>
  (if c=a then H i a*H i b else 0)+(if c=b then H i a*H i b else 0)

theorem integerColumnPair_cast {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) :
    integerPhaseCast (integerColumnPair H a b)=columnPairDirection H a b := by
  ext i c
  simp only [integerPhaseCast, integerColumnPair, columnPairDirection, Int.cast_add,
    Int.cast_ite, Int.cast_mul, Int.cast_zero]

theorem integer_hessian_image_basis {n : ℕ} (H z : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (p : Fin n × Fin n) :
    phaseBilinearForm H (integerPhaseCast z) (Matrix.single p.1 p.2 (1 : ℝ)) =
      (integerHessianImage H z p : ℝ) := by
  rw [phaseBilinearForm_symmetric]
  rw [bilinear_right_coordinate_expansion]
  simp_rw [phaseBilinearForm_basis H hH]
  unfold integerHessianImage
  push_cast
  apply Finset.sum_congr rfl
  intro q _
  simp only [integerPhaseCast]
  ring

theorem integerColumnPair_zero_quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b) :
    integerQuadratic (integerPhaseHessian H) (fun p => integerColumnPair H a b p.1 p.2)=0 := by
  have hreal : (integerQuadratic (integerPhaseHessian H)
      (fun p => integerColumnPair H a b p.1 p.2) : ℝ)=0 := by
    rw [← phase_integer_direction_second H hH, phaseBilinearForm_actual_second H hH,
      integerColumnPair_cast]
    exact columnPairDirection_quadratic_zero H hH a b hab
  exact_mod_cast hreal

theorem column_pair_kernel_cubic_relation {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hker : ∀ a b, a ≠ b → ∀ p,integerHessianImage H (integerColumnPair H a b) p=0)
    (i a b : Fin n) : (H i a : ℝ)*rowCubic H i b=(H i b : ℝ)*rowCubic H i a := by
  by_cases hab : a=b
  · subst b; rfl
  · have he := integer_hessian_image_basis H (integerColumnPair H a b) hH (i,a)
    rw [integerColumnPair_cast, columnPairDirection_basis_left H hH a b hab i,
      hker a b hab (i,a), Int.cast_zero] at he
    linarith

theorem pair_kernel_uniform_cubic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hker : ∀ a b, a ≠ b → ∀ p,integerHessianImage H (integerColumnPair H a b) p=0)
    (htker : ∀ a b, a ≠ b → ∀ p,
      integerHessianImage H.transpose (integerColumnPair H.transpose a b) p=0)
    (o : Fin n) : ∃ l : ℝ,∀ i a,rowCubic H i a=l*(H i a : ℝ) := by
  refine ⟨(H o o : ℝ)*rowCubic H o o,?_⟩
  intro i a
  have hc := column_pair_kernel_cubic_relation H hH hker i a o
  have htH : Indexed.IsSign H.transpose := fun a i => hH i a
  have hr := column_pair_kernel_cubic_relation H.transpose htH htker o i o
  simp only [Matrix.transpose_apply, rowCubic_transpose] at hr
  have hi := sign_real_square H hH i o
  have ho := sign_real_square H hH o o
  have hci : rowCubic H i a=(H i o : ℝ)*(H i a : ℝ)*rowCubic H i o := by
    linear_combination -(H i o : ℝ)*hc-rowCubic H i a*hi
  have hio : rowCubic H i o=(H o o : ℝ)*(H i o : ℝ)*rowCubic H o o := by
    linear_combination -(H o o : ℝ)*hr-rowCubic H i o*ho
  rw [hci,hio]
  linear_combination ((H i a : ℝ)*(H o o : ℝ)*rowCubic H o o)*hi

theorem uniform_cubic_invertible_orthogonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (l : ℝ) (hl : ∀ i a,rowCubic H i a=l*(H i a : ℝ))
    (hdet : IsUnit (realSignMatrix H).det) (o : Fin n) :
    ∀ i j, realRowGram H i j = if i=j then (n : ℝ) else 0 := by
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

theorem uniform_cubic_nonhadamard_det_zero {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (l : ℝ) (hl : ∀ i a,rowCubic H i a=l*(H i a : ℝ)) (o : Fin n)
    (hnot : ¬Matrix.IsHadamard H) : H.det=0 := by
  have hd : (realSignMatrix H).det=0 := by
    by_contra hn
    have hg := uniform_cubic_invertible_orthogonal H hH l hl (isUnit_iff_ne_zero.mpr hn) o
    exact hnot ((realGram_orthogonal_iff_hadamard H hH o).mp hg)
  have he : (H.det : ℝ)=(realSignMatrix H).det := (Int.castRingHom ℝ).map_det H
  rw [hd] at he
  exact_mod_cast he

theorem uniform_cubic_integer_null_certificate {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (l : ℝ) (hl : ∀ i a,rowCubic H i a=l*(H i a : ℝ)) (o : Fin n)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ u v : Fin n → ℤ, u ≠ 0 ∧ v ≠ 0 ∧ Matrix.mulVec H.transpose u=0 ∧ Matrix.mulVec H v=0 ∧
      integerQuadratic (integerPhaseHessian H) (fun p => H p.1 p.2*u p.1*v p.2)<0 := by
  have hd := uniform_cubic_nonhadamard_det_zero H hH l hl o hnot
  obtain ⟨v,hv,hAv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := H)).mpr hd
  have hdt : H.transpose.det=0 := by simpa only [Matrix.det_transpose] using hd
  obtain ⟨u,hu,hAu⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := H.transpose)).mpr hdt
  obtain ⟨i,hui⟩ := Function.ne_iff.mp hu
  obtain ⟨a,hva⟩ := Function.ne_iff.mp hv
  have hu' (c : Fin n) : (∑ j,(H j c : ℝ)*(u j : ℝ))=0 := by
    have he := congrFun hAu c
    change (∑ j,H j c*u j)=0 at he
    exact_mod_cast he
  have hv' (j : Fin n) : (∑ c,(H j c : ℝ)*(v c : ℝ))=0 := by
    have he := congrFun hAv j
    change (∑ c,H j c*v c)=0 at he
    exact_mod_cast he
  have hn : (0 : ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt o.isLt
  have hlpos : 0<l := lt_of_lt_of_le hn (uniform_cubic_scalar_lower_bound H hH l hl o)
  have huiR : (u i : ℝ) ≠ 0 := by exact_mod_cast hui
  have hvaR : (v a : ℝ) ≠ 0 := by exact_mod_cast hva
  have hneg := signed_outer_negative H hH l hlpos hl
    (fun i => (u i : ℝ)) (fun a => (v a : ℝ)) hu' hv' i a huiR hvaR
  let Z : Matrix (Fin n) (Fin n) ℤ := fun i a => H i a*u i*v a
  have he : signedPhase H (fun i a => (u i : ℝ)*(v a : ℝ))=integerPhaseCast Z := by
    ext j b
    simp only [signedPhase, integerPhaseCast, Z, Int.cast_mul]
    ring
  rw [he] at hneg
  have heq := phase_integer_direction_second H hH Z
  rw [phaseBilinearForm_actual_second H hH] at heq
  rw [heq] at hneg
  refine ⟨u,v,hu,hv,hAu,hAv,?_⟩
  exact_mod_cast hneg

def integerRowAbsBound {K : Type*} [Fintype K] (L : Matrix K K ℤ) : ℤ :=
  (Finset.univ.sup (fun i => (∑ j,|L i j|).toNat) : ℕ)

theorem integerRowAbsBound_nonneg {K : Type*} [Fintype K] (L : Matrix K K ℤ) :
    0 ≤ integerRowAbsBound L := Int.natCast_nonneg _

theorem integerRowAbsBound_row {K : Type*} [Fintype K] (L : Matrix K K ℤ) (i : K) :
    (∑ j,|L i j|) ≤ integerRowAbsBound L := by
  have he : (∑ j,|L i j|).toNat  ≤  Finset.univ.sup (fun i => (∑ j,|L i j|).toNat) :=
    Finset.le_sup (f := fun i => (∑ j,|L i j|).toNat) (Finset.mem_univ i)
  have hn : 0 ≤ ∑ j,|L i j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hc := Int.ofNat_le.mpr he
  rw [Int.toNat_of_nonneg hn] at hc
  exact hc

def columnPairEscape {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i c =>
  (integerRowAbsBound (integerPhaseHessian H)+1)*integerColumnPair H a b i c-
    integerHessianImage H (integerColumnPair H a b) (i,c)

theorem columnPairEscape_negative {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b)
    (hne : integerHessianImage H (integerColumnPair H a b) ≠ 0) :
    integerQuadratic (integerPhaseHessian H) (fun p => columnPairEscape H a b p.1 p.2)<0 ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast (columnPairEscape H a b)))) 0<0 := by
  have hs (p q : Fin n × Fin n) : integerPhaseHessian H p q=integerPhaseHessian H q p := by
    exact (congrFun (congrFun (integerPhaseHessian_symmetric H) q) p)
  have hx := integer_pair_kernel_escape (integerPhaseHessian H) hs
    (fun p => integerColumnPair H a b p.1 p.2)
    (integerHessianImage H (integerColumnPair H a b)) (fun _ => rfl)
    (integerColumnPair_zero_quadratic H hH a b hab) hne
    (integerRowAbsBound (integerPhaseHessian H)) (integerRowAbsBound_nonneg _)
    (integerRowAbsBound_row _)
  refine ⟨hx.2,?_⟩
  rw [phase_integer_direction_second H hH]
  exact_mod_cast hx.2

theorem integerQuadratic_phase_transpose {n : ℕ} (H z : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) :
    integerQuadratic (integerPhaseHessian H) (fun p => z.transpose p.1 p.2)=
      integerQuadratic (integerPhaseHessian H.transpose) (fun p => z p.1 p.2) := by
  have htH : Indexed.IsSign H.transpose := fun a i => hH i a
  have he := phaseBilinearForm_transpose H (integerPhaseCast z).transpose (integerPhaseCast z).transpose
  simp only [Matrix.transpose_transpose] at he
  have hc : (integerPhaseCast z).transpose=integerPhaseCast z.transpose := rfl
  rw [hc] at he
  rw [← phaseBilinearForm_actual_second H hH, ← phaseBilinearForm_actual_second H.transpose htH,
    phase_integer_direction_second H hH, phase_integer_direction_second H.transpose htH] at he
  exact_mod_cast he.symm

def IsPairOrNullCertificate {n : ℕ} (H z : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∃ a b, a ≠ b ∧ integerHessianImage H (integerColumnPair H a b) ≠ 0 ∧
    z=columnPairEscape H a b) ∨
  (∃ a b, a ≠ b ∧ integerHessianImage H.transpose (integerColumnPair H.transpose a b) ≠ 0 ∧
    z=(columnPairEscape H.transpose a b).transpose) ∨
  (∃ u v : Fin n → ℤ, u ≠ 0 ∧ v ≠ 0 ∧ Matrix.mulVec H.transpose u=0 ∧ Matrix.mulVec H v=0 ∧
    z=(fun i a => H i a*u i*v a))

theorem integer_pair_or_null_escape {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ z : Matrix (Fin n) (Fin n) ℤ,
      integerQuadratic (integerPhaseHessian H) (fun p => z p.1 p.2)<0 ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast z))) 0<0 ∧
      IsPairOrNullCertificate H z := by
  classical
  have hpre : ∃ z : Matrix (Fin n) (Fin n) ℤ,
      integerQuadratic (integerPhaseHessian H) (fun p => z p.1 p.2)<0 ∧
      IsPairOrNullCertificate H z := by
    by_cases hc : ∀ a b, a ≠ b → integerHessianImage H (integerColumnPair H a b)=0
    · by_cases hr : ∀ a b, a ≠ b →
          integerHessianImage H.transpose (integerColumnPair H.transpose a b)=0
      · let o : Fin n := ⟨0,by omega⟩
        obtain ⟨l,hl⟩ := pair_kernel_uniform_cubic H hH
          (fun a b hab p => congrFun (hc a b hab) p)
          (fun a b hab p => congrFun (hr a b hab) p) o
        obtain ⟨u,v,hu,hv,hAu,hAv,hneg⟩ :=
          uniform_cubic_integer_null_certificate H hH l hl o hnot
        exact ⟨fun i a => H i a*u i*v a,hneg,Or.inr (Or.inr ⟨u,v,hu,hv,hAu,hAv,rfl⟩)⟩
      · push Not at hr
        obtain ⟨a,b,hab,hne⟩ := hr
        have htH : Indexed.IsSign H.transpose := fun a i => hH i a
        have hneg := (columnPairEscape_negative H.transpose htH a b hab hne).1
        refine ⟨(columnPairEscape H.transpose a b).transpose,?_,
          Or.inr (Or.inl ⟨a,b,hab,hne,rfl⟩)⟩
        rw [integerQuadratic_phase_transpose H _ hH]
        exact hneg
    · push Not at hc
      obtain ⟨a,b,hab,hne⟩ := hc
      exact ⟨columnPairEscape H a b,(columnPairEscape_negative H hH a b hab hne).1,
        Or.inl ⟨a,b,hab,hne,rfl⟩⟩
  obtain ⟨z,hz,hcert⟩ := hpre
  refine ⟨z,hz,?_,hcert⟩
  rw [phase_integer_direction_second H hH]
  exact_mod_cast hz

end PhaseGeometry
