/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.RankTwoFactorization
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.ModEq
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry

noncomputable def realSymmetricOuter {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u i*v j+v i*u j

theorem sum_times_scaled {n : ℕ} (f g : Fin n → ℝ) (c : ℝ) :
    (∑ i,f i*(c*g i))=c*(∑ i,f i*g i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem det_one_add_disjoint_outer {n : ℕ} (u v : Fin n → ℝ)
    (hdisjoint : ∀ i,u i*v i=0) (c : ℝ) :
    (1+c • realSymmetricOuter u v).det=1-c^2*(∑ i,(u i)^2)*(∑ j,(v j)^2) := by
  let A : Matrix (Fin n) (Fin 2) ℝ := fun r k => if k=0 then c*u r else c*v r
  let B : Matrix (Fin 2) (Fin n) ℝ := fun k r => if k=0 then v r else u r
  have hfac : A*B=c • realSymmetricOuter u v := by
    ext i j
    change (∑ k : Fin 2,(if k=0 then c*u i else c*v i)*(if k=0 then v j else u j))=
      c*(u i*v j+v i*u j)
    simp only [Fin.sum_univ_two]
    norm_num
    ring
  have huv : (∑ i,u i*v i)=0 := by simp_rw [hdisjoint]; simp
  have hvu : (∑ i,v i*u i)=0 := by simpa only [mul_comm] using huv
  have hBA : B*A=!![0,c*(∑ i,(v i)^2);c*(∑ i,(u i)^2),0] := by
    ext a b
    fin_cases a <;> fin_cases b
    · change (∑ i,v i*(c*u i))=0
      rw [sum_times_scaled,hvu,mul_zero]
    · change (∑ i,v i*(c*v i))=c*(∑ i,(v i)^2)
      rw [sum_times_scaled]
      simp only [pow_two]
    · change (∑ i,u i*(c*u i))=c*(∑ i,(u i)^2)
      rw [sum_times_scaled]
      simp only [pow_two]
    · change (∑ i,u i*(c*v i))=0
      rw [sum_times_scaled,huv,mul_zero]
  rw [← hfac,Matrix.det_one_add_mul_comm,hBA,Matrix.det_fin_two]
  simp
  ring

theorem det_scalar_add_disjoint_outer {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ)
    (hdisjoint : ∀ i,u i*v i=0) (a : ℝ) (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)+realSymmetricOuter u v).det=
      a^(n-2)*(a^2-(∑ i,(u i)^2)*(∑ j,(v j)^2)) := by
  have hm : a • (1+a⁻¹ • realSymmetricOuter u v)=
      a • (1 : Matrix (Fin n) (Fin n) ℝ)+realSymmetricOuter u v := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    field_simp <;> ring
  rw [← hm,Matrix.det_smul,Fintype.card_fin,det_one_add_disjoint_outer u v hdisjoint]
  have hdim : n=(n-2)+2 := by omega
  conv_lhs => arg 1; rw [hdim,pow_add]
  field_simp <;> ring

theorem realSymmetricOuter_energy {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i,∑ j,(realSymmetricOuter u v i j)^2)=
      2*(∑ i,(u i)^2)*(∑ j,(v j)^2)+2*(∑ i,u i*v i)^2 := by
  have he (i j : Fin n) : (realSymmetricOuter u v i j)^2=
      (u i)^2*(v j)^2+(v i)^2*(u j)^2+2*(u i*v i)*(u j*v j) := by
    unfold realSymmetricOuter
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem rank_two_shift_determinant_energy {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j,E i j=E j i) (hd : ∀ i,E i i=0) (hrank : E.rank=2)
    (a : ℝ) (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)+E).det=
      a^(n-2)*(a^2-(∑ i,∑ j,(E i j)^2)/2) := by
  obtain ⟨u,v,_,_,hdisjoint,hfac,_⟩ := symmetric_rank_two_disjoint_factorization E hs hd hrank
  have he : E=realSymmetricOuter u v := by ext i j; exact hfac i j
  have hdim : 2 ≤ n := by
    have hh := Matrix.rank_le_width E
    omega
  have henergy : (∑ i,∑ j,(E i j)^2)=2*(∑ i,(u i)^2)*(∑ j,(v j)^2) := by
    rw [he,realSymmetricOuter_energy]
    simp_rw [hdisjoint]
    simp
  rw [he,det_scalar_add_disjoint_outer hdim u v hdisjoint a ha]
  rw [← he,henergy]
  ring

theorem finite_symmetric_sum_twice_upper {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → Fin n → R)
    (hsym : ∀ i j,f i j=f j i) (hdiag : ∀ i,f i i=0) :
    (∑ i,∑ j,f i j)=2*(∑ i,∑ j,if i<j then f i j else 0) := by
  let g := fun i j => if i<j then f i j else 0
  have he (i j : Fin n) : f i j=g i j+g j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [g,h,not_lt.mpr h.le]
    · subst j; simp [g,hdiag]
    · simp [g,h,not_lt.mpr h.le,hsym i j]
  calc
    _ = ∑ i,∑ j,(g i j+g j i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact he i j
    _ = (∑ i,∑ j,g i j)+(∑ i,∑ j,g j i) := by simp_rw [Finset.sum_add_distrib]
    _ = _ := by
      have hswap : (∑ i,∑ j,g j i)=(∑ i,∑ j,g i j) := Finset.sum_comm
      rw [hswap]
      ring

theorem signGramDefect_diagonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (i : Fin n) : gramDefectInt H i i=0 := by
  have he (a : Fin n) : H i a*H i a=1 := by rcases hH i a with h | h <;> simp [h]
  simp only [gramDefectInt,Indexed.rowGram,ite_true]
  simp_rw [he]
  simp

theorem signGramDefect_symmetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    gramDefectInt H i j=gramDefectInt H j i := by
  by_cases hij : i=j
  · subst j; rfl
  · simp only [gramDefectInt,ite_eq_right hij,ite_eq_right (Ne.symm hij),sub_zero,Indexed.rowGram]
    apply Finset.sum_congr rfl
    intro a _
    ring

def rankTwoHalfEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ i,∑ j,if i<j then (gramDefectInt H i j)^2 else 0

theorem signGramDefect_energy_twice_half {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) :
    (∑ i,∑ j,(gramDefectInt H i j)^2)=2*rankTwoHalfEnergy H := by
  apply finite_symmetric_sum_twice_upper
  · intro i j
    rw [signGramDefect_symmetric H i j]
  · intro i
    rw [signGramDefect_diagonal H hH i]
    norm_num

theorem rank_two_gram_determinant_identity {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank=2) :
    H.det^2=(n : ℤ)^(n-2)*((n : ℤ)^2-rankTwoHalfEnergy H) := by
  let E := castRealMatrix (gramDefectInt H)
  have hs (i j : Fin n) : E i j=E j i := by
    dsimp [E,castRealMatrix]
    rw [signGramDefect_symmetric H i j]
  have hd (i : Fin n) : E i i=0 := by
    dsimp [E,castRealMatrix]
    rw [signGramDefect_diagonal H hH i,Int.cast_zero]
  have hdim : 2 ≤ n := by
    have hh := Matrix.rank_le_width E
    have hr : E.rank=2 := hrank
    omega
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdet := rank_two_shift_determinant_energy E hs hd hrank (n : ℝ) hn
  have hG : (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)+E=
      castRealMatrix H*(castRealMatrix H).transpose := by
    dsimp [E]
    rw [gramDefectInt_cast]
    abel
  rw [hG,Matrix.det_mul,Matrix.det_transpose] at hdet
  have henergy : (∑ i,∑ j,(E i j)^2)=2*(rankTwoHalfEnergy H : ℝ) := by
    dsimp [E,castRealMatrix]
    exact_mod_cast signGramDefect_energy_twice_half H hH
  rw [henergy] at hdet
  have hc : (H.det : ℝ)=(castRealMatrix H).det := (Int.castRingHom ℝ).map_det H
  rw [← hc] at hdet
  have he : (H.det : ℝ)^2=(n : ℝ)^(n-2)*((n : ℝ)^2-(rankTwoHalfEnergy H : ℝ)) := by
    nlinarith only [hdet]
  exact_mod_cast he

theorem integer_square_cancel {N d D : ℤ} (hD : D ≠ 0)
    (h : d^2=D^2*N) : ∃ r : ℤ,N=r^2 := by
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have he : (N : ℚ)=((d : ℚ)/(D : ℚ))^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 hDQ)).mpr
    have hh : (d : ℚ)^2=(D : ℚ)^2*(N : ℚ) := by exact_mod_cast h
    nlinarith only [hh]
  have hs : IsSquare (N : ℚ) := ⟨(d : ℚ)/(D : ℚ),by simpa only [pow_two] using he⟩
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp hs
  exact ⟨r,by simpa only [pow_two] using hr⟩

theorem rank_two_gram_square_residual {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hn : Even n)
    (hrank : (castRealMatrix (gramDefectInt H)).rank=2) :
    ∃ d : ℤ,0 ≤ d ∧ (n : ℤ)^2-rankTwoHalfEnergy H=d^2 := by
  have hdim : 2 ≤ n := by
    have hh := Matrix.rank_le_width (castRealMatrix (gramDefectInt H))
    omega
  have hnon : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdeven : Even (n-2) := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨k-1,by omega⟩
  obtain ⟨k,hk⟩ := hdeven
  have hexp : (n : ℤ)^(n-2)=((n : ℤ)^k)^2 := by rw [hk,pow_add]; ring
  have he := rank_two_gram_determinant_identity H hH hrank
  rw [hexp] at he
  obtain ⟨r,hr⟩ := integer_square_cancel (pow_ne_zero k hnon) he
  refine ⟨|r|,abs_nonneg r,?_⟩
  rw [sq_abs]
  exact hr

theorem signGramDefect_even {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hn : Even n) (i j : Fin n) : 2 ∣ gramDefectInt H i j := by
  have hentry (a : Fin n) : Int.ModEq 2 (H i a*H j a) 1 := by
    rcases hH i a with hi | hi <;> rcases hH j a with hj | hj <;>
      norm_num [Int.ModEq,hi,hj]
  have hsum : Int.ModEq 2 (∑ a,H i a*H j a) (n : ℤ) := by
    simpa using Int.ModEq.sum (fun a (_ : a ∈ Finset.univ) => hentry a)
  have hndvd : (2 : ℤ) ∣ (n : ℤ) := by
    obtain ⟨k,hk⟩ := hn
    refine ⟨(k : ℤ),?_⟩
    exact_mod_cast (by omega : n=2*k)
  have hrow : (2 : ℤ) ∣ Indexed.rowGram H i j :=
    Int.modEq_zero_iff_dvd.mp (hsum.trans hndvd.modEq_zero_int)
  unfold gramDefectInt
  split_ifs
  · exact dvd_sub hrow hndvd
  · exact dvd_sub hrow (dvd_zero _)

theorem rankTwoHalfEnergy_four_divides {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hn : Even n) : 4 ∣ rankTwoHalfEnergy H := by
  unfold rankTwoHalfEnergy
  apply Finset.dvd_sum
  intro i _
  apply Finset.dvd_sum
  intro j _
  split_ifs
  · obtain ⟨k,hk⟩ := signGramDefect_even H hH hn i j
    refine ⟨k^2,?_⟩
    rw [hk]
    ring
  · exact dvd_zero _

theorem rankTwoHalfEnergy_pos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank=2) :
    0<rankTwoHalfEnergy H := by
  classical
  have hex : ∃ i j,gramDefectInt H i j ≠ 0 := by
    by_contra h
    push Not at h
    have hz : castRealMatrix (gramDefectInt H)=0 := by ext i j; simp [castRealMatrix,h i j]
    rw [hz,Matrix.rank_zero] at hrank
    norm_num at hrank
  obtain ⟨i,j,hij⟩ := hex
  have he : (0 : ℤ)<∑ i,∑ j,(gramDefectInt H i j)^2 := by
    apply Finset.sum_pos'
    · intro k _; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
    · refine ⟨i,Finset.mem_univ _,?_⟩
      exact Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hij⟩
  rw [signGramDefect_energy_twice_half H hH] at he
  omega

theorem rank_two_gram_discrete_quantization {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hrank : (castRealMatrix (gramDefectInt H)).rank=2) :
    ∃ A : ℤ,1 ≤ A ∧ 2*A ≤ (n : ℤ) ∧
      (∑ i,∑ j,(gramDefectInt H i j)^2)=8*A*((n : ℤ)-A) ∧
      |H.det|=(n : ℤ)^((n-2)/2)*((n : ℤ)-2*A) ∧
      rankTwoHalfEnergy H=4*A*((n : ℤ)-A) := by
  have hdim : 2 ≤ n := by have hh := Matrix.rank_le_width (castRealMatrix (gramDefectInt H)); omega
  have hnEven : Even n := by obtain ⟨k,hk⟩ := hn; exact ⟨2*k,by omega⟩
  have hnI : (0 : ℤ)<n := by exact_mod_cast (by omega : 0<n)
  have hn2 : (2 : ℤ) ∣ (n : ℤ) := by
    obtain ⟨k,hk⟩ := hnEven
    exact ⟨(k : ℤ),by exact_mod_cast (by omega : n=2*k)⟩
  obtain ⟨d,hd,hres⟩ := rank_two_gram_square_residual H hH hnEven hrank
  have hQpos := rankTwoHalfEnergy_pos H hH hrank
  have hdlt : d<(n : ℤ) := by nlinarith
  have hQ2 : (2 : ℤ) ∣ rankTwoHalfEnergy H := dvd_trans (by norm_num : (2 : ℤ) ∣ 4)
    (rankTwoHalfEnergy_four_divides H hH hnEven)
  have hnsq2 : (2 : ℤ) ∣ (n : ℤ)^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hn2 _
  have hdsq2 : (2 : ℤ) ∣ d^2 := by rw [← hres]; exact dvd_sub hnsq2 hQ2
  have hd2 : (2 : ℤ) ∣ d := by
    have hrem : d%2=0 ∨ d%2=1 := by omega
    rcases hrem with hzero | hone
    · exact Int.dvd_of_emod_eq_zero hzero
    · have hz := Int.emod_eq_zero_of_dvd hdsq2
      norm_num [pow_two,Int.mul_emod,hone] at hz
  obtain ⟨m,hm⟩ := hn2
  obtain ⟨e,he⟩ := hd2
  let A := m-e
  have htwoA : 2*A=(n : ℤ)-d := by dsimp [A]; omega
  have hA : 1 ≤ A := by omega
  have hhalf : 2*A ≤ (n : ℤ) := by omega
  have hQ : rankTwoHalfEnergy H=4*A*((n : ℤ)-A) := by nlinarith [hres]
  have henergy : (∑ i,∑ j,(gramDefectInt H i j)^2)=8*A*((n : ℤ)-A) := by
    rw [signGramDefect_energy_twice_half H hH,hQ]
    ring
  have heven : Even (n-2) := by obtain ⟨k,hk⟩ := hnEven; exact ⟨k-1,by omega⟩
  have hpow : (n : ℤ)^(n-2)=((n : ℤ)^((n-2)/2))^2 := by
    obtain ⟨k,hk⟩ := heven
    have hh : (n-2)/2=k := by omega
    rw [hh,hk,pow_add,pow_two]
  have hdetsq : |H.det|^2=((n : ℤ)^((n-2)/2)*d)^2 := by
    rw [sq_abs,rank_two_gram_determinant_identity H hH hrank,hres,hpow]
    ring
  have hpnon : 0 ≤ (n : ℤ)^((n-2)/2)*d := mul_nonneg (pow_nonneg (le_of_lt hnI) _) hd
  have habs : |H.det|=(n : ℤ)^((n-2)/2)*d := by
    nlinarith [abs_nonneg H.det]
  refine ⟨A,hA,hhalf,henergy,?_,hQ⟩
  rw [habs]
  congr 1
  omega

end PhaseGeometry
