/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.OneEntryRepair
public import PhaseGeometry.Switching
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry
theorem integer_completion_missing_row {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hsign : Indexed.IsSign H) (o : Fin n)
    (horth : ∀ i,i ≠ o → ∀ j,j ≠ o → rowGram H i j=if i=j then (n : ℤ) else 0) :
    ∃ K : Matrix (Fin n) (Fin n) ℤ,Matrix.IsHadamard K ∧
      ∀ i,i ≠ o → ∀ j,K i j=H i j := by
  classical
  have hs (i j : Fin n) : castRealMatrix H i j=1 ∨ castRealMatrix H i j= -1 := by
    rcases hsign i j with h | h <;> simp [castRealMatrix,h]
  have ho (i : Fin n) (hi : i ≠ o) (j : Fin n) (hj : j ≠ o) :
      (∑ a,castRealMatrix H i a*castRealMatrix H j a)=(n : ℝ)*(if i=j then 1 else 0) := by
    have hI : (∑ a,H i a*H j a)=(n : ℤ)*(if i=j then 1 else 0) := by
      simpa only [rowGram,mul_ite,mul_one,mul_zero] using horth i hi j hj
    dsimp [castRealMatrix]
    exact_mod_cast hI
  obtain ⟨L,hL,hret⟩ := real_completion_missing_row (castRealMatrix H) hs o ho
  let K : Matrix (Fin n) (Fin n) ℤ := fun i j => if L i j=1 then 1 else -1
  have hval (i j : Fin n) : (K i j : ℝ)=L i j := by
    have hh := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hL.apply_mem i j)
    rcases hh with hh | hh <;> norm_num [K,hh]
  have hK : Matrix.IsHadamard K := by
    letI : Nonempty (Fin n) := ⟨o⟩
    apply (integer_hadamard_iff_rows K).mpr
    refine ⟨?_,?_⟩
    · intro i j
      dsimp [K]
      split_ifs <;> simp
    · intro i j
      have hg := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hL.mul_conjTranspose
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_apply,Matrix.transpose_apply,
        Matrix.smul_apply,Matrix.one_apply,Fintype.card_fin,smul_eq_mul,mul_ite,mul_one,mul_zero] at hg
      have he : (∑ a,(K i a : ℝ)*(K j a : ℝ))=if i=j then (n : ℝ) else 0 := by
        simpa only [hval] using hg
      change (∑ a,K i a*K j a)=_
      simpa only [Fintype.card_fin] using (by exact_mod_cast he :
        (∑ a,K i a*K j a)=if i=j then (n : ℤ) else 0)
  refine ⟨K,hK,?_⟩
  intro i hi j
  have he := hval i j
  rw [hret i hi j] at he
  have heR : (K i j : ℝ)=(H i j : ℝ) := he
  exact_mod_cast heR



def rowNegativeCount {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℤ :=
  ∑ a,if H i a= -1 then 1 else 0

def commonNegativeCount {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  ∑ a,if H i a= -1 ∧ H j a= -1 then 1 else 0

def rowParityColor {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℤ := rowNegativeCount H i % 2

theorem rowGram_negative_counts {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (i j : Fin n) :
    rowGram H i j=(n : ℤ)-2*rowNegativeCount H i-2*rowNegativeCount H j+4*commonNegativeCount H i j := by
  have he (a : Fin n) : H i a*H j a=
      1-2*(if H i a= -1 then (1 : ℤ) else 0)-
      2*(if H j a= -1 then (1 : ℤ) else 0)+
      4*(if H i a= -1 ∧ H j a= -1 then (1 : ℤ) else 0) := by
    rcases hH i a with hi | hi <;> rcases hH j a with hj | hj <;> norm_num [hi,hj]
  unfold rowGram
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    rowNegativeCount,commonNegativeCount]

theorem rowParityColor_cases {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    rowParityColor H i=0 ∨ rowParityColor H i=1 := by unfold rowParityColor; omega

theorem rowGram_parity_mod_four {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (i j : Fin n) :
    rowGram H i j%4=if rowParityColor H i=rowParityColor H j then 0 else 2 := by
  obtain ⟨k,hk⟩ := hn
  have hnI : (n : ℤ)=4*(k : ℤ) := by exact_mod_cast hk
  have he := rowGram_negative_counts H hH i j
  unfold rowParityColor
  split_ifs <;> omega

theorem rowGram_cross_parity_square_lower {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (i j : Fin n)
    (hcolor : rowParityColor H i ≠ rowParityColor H j) : 4 ≤ (rowGram H i j)^2 := by
  have hr := rowGram_parity_mod_four hn H hH i j
  rw [if_neg hcolor] at hr
  have hb : rowGram H i j ≤ -2 ∨ 2 ≤ rowGram H i j := by omega
  rcases hb with hb | hb <;> nlinarith

theorem gramEnergy_twice_half_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) : gramEnergy H=2*rankTwoHalfEnergy H := by
  exact signGramDefect_energy_twice_half H hH

theorem monochromatic_gramEnergy_divisible_32 {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hmono : ∀ i j,rowParityColor H i=rowParityColor H j) : 32 ∣ gramEnergy H := by
  have hndvd : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn
  have hentry (i j : Fin n) : (4 : ℤ) ∣ gramDefectInt H i j := by
    have hr := rowGram_parity_mod_four hn H hH i j
    rw [if_pos (hmono i j)] at hr
    have hrow : (4 : ℤ) ∣ rowGram H i j := Int.dvd_of_emod_eq_zero hr
    unfold gramDefectInt
    split_ifs
    · exact dvd_sub hrow hndvd
    · exact dvd_sub hrow (dvd_zero _)
  have hQ : (16 : ℤ) ∣ rankTwoHalfEnergy H := by
    unfold rankTwoHalfEnergy
    apply Finset.dvd_sum
    intro i _
    apply Finset.dvd_sum
    intro j _
    split_ifs
    · obtain ⟨k,hk⟩ := hentry i j
      refine ⟨k^2,?_⟩
      rw [hk]
      ring
    · exact dvd_zero _
  obtain ⟨k,hk⟩ := hQ
  refine ⟨k,?_⟩
  rw [gramEnergy_twice_half_energy H hH,hk]
  ring

def zeroParityRows {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => rowParityColor H i=0)

def oneParityRows {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => rowParityColor H i=1)

theorem parity_row_counts {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    (zeroParityRows H).card+(oneParityRows H).card=n := by
  have he : oneParityRows H=Finset.univ.filter (fun i => ¬rowParityColor H i=0) := by
    ext i
    have hc := rowParityColor_cases H i
    simp only [oneParityRows,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [he]
  simpa only [zeroParityRows,Finset.card_univ,Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => rowParityColor H i=0)

theorem threshold_parity_classes_nonempty {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (he : gramEnergy H=8*((n : ℤ)-1)) :
    (zeroParityRows H).Nonempty ∧ (oneParityRows H).Nonempty := by
  have hnot : ¬∀ i j,rowParityColor H i=rowParityColor H j := by
    intro hm
    obtain ⟨k,hk⟩ := monochromatic_gramEnergy_divisible_32 hn H hH hm
    obtain ⟨m,hm⟩ := hn
    have hnI : (n : ℤ)=4*(m : ℤ) := by exact_mod_cast hm
    omega
  push Not at hnot
  obtain ⟨i,j,hij⟩ := hnot
  have hi := rowParityColor_cases H i
  have hj := rowParityColor_cases H j
  by_cases hi0 : rowParityColor H i=0
  · have hj1 : rowParityColor H j=1 := by omega
    exact ⟨⟨i,by simp [zeroParityRows,hi0]⟩,⟨j,by simp [oneParityRows,hj1]⟩⟩
  · have hi1 : rowParityColor H i=1 := by omega
    have hj0 : rowParityColor H j=0 := by omega
    exact ⟨⟨j,by simp [zeroParityRows,hj0]⟩,⟨i,by simp [oneParityRows,hi1]⟩⟩

def parityBaseline {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  if rowParityColor H i=rowParityColor H j then 0 else 4

theorem parityBaseline_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    (∑ i,∑ j,parityBaseline H i j)=8*((zeroParityRows H).card : ℤ)*((oneParityRows H).card : ℤ) := by
  have he (i j : Fin n) : parityBaseline H i j=
      4*((if rowParityColor H i=0 then (1 : ℤ) else 0)*(if rowParityColor H j=1 then 1 else 0)+
        (if rowParityColor H i=1 then (1 : ℤ) else 0)*(if rowParityColor H j=0 then 1 else 0)) := by
    rcases rowParityColor_cases H i with hi | hi <;> rcases rowParityColor_cases H j with hj | hj <;>
      norm_num [parityBaseline,hi,hj]
  have hzero : (∑ i,if rowParityColor H i=0 then (1 : ℤ) else 0)=((zeroParityRows H).card : ℤ) := by
    unfold zeroParityRows
    rw [Finset.card_filter]
    push_cast <;> rfl
  have hone : (∑ i,if rowParityColor H i=1 then (1 : ℤ) else 0)=((oneParityRows H).card : ℤ) := by
    unfold oneParityRows
    rw [Finset.card_filter]
    push_cast <;> rfl
  simp only [he,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  simp only [← Finset.mul_sum,← Finset.sum_mul,hzero,hone]
  ring

theorem parityBaseline_le_defect_square {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (i j : Fin n) :
    parityBaseline H i j ≤ (gramDefectInt H i j)^2 := by
  by_cases hc : rowParityColor H i=rowParityColor H j
  · simpa only [parityBaseline,if_pos hc] using sq_nonneg (gramDefectInt H i j)
  · have hij : i ≠ j := by intro h; subst j; exact hc rfl
    simpa only [parityBaseline,if_neg hc,gramDefectInt,if_neg hij,sub_zero,Indexed.rowGram,rowGram] using
      rowGram_cross_parity_square_lower hn H hH i j hc

theorem parity_energy_lower {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) :
    8*((zeroParityRows H).card : ℤ)*((oneParityRows H).card : ℤ) ≤ gramEnergy H := by
  rw [← parityBaseline_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_le_sum (fun j _ => parityBaseline_le_defect_square hn H hH i j)

theorem threshold_parity_product {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (he : gramEnergy H=8*((n : ℤ)-1)) :
    ((zeroParityRows H).card : ℤ)*((oneParityRows H).card : ℤ)=(n : ℤ)-1 ∧
      ((zeroParityRows H).card=1 ∨ (oneParityRows H).card=1) := by
  obtain ⟨hz,ho⟩ := threshold_parity_classes_nonempty hn H hH he
  have ha : (1 : ℤ) ≤ (zeroParityRows H).card := by exact_mod_cast Finset.card_pos.mpr hz
  have hb : (1 : ℤ) ≤ (oneParityRows H).card := by exact_mod_cast Finset.card_pos.mpr ho
  have hsum : ((zeroParityRows H).card : ℤ)+((oneParityRows H).card : ℤ)=(n : ℤ) :=
    by exact_mod_cast parity_row_counts H
  have hupper := parity_energy_lower hn H hH
  rw [he] at hupper
  have hlower : (n : ℤ)-1 ≤ ((zeroParityRows H).card : ℤ)*((oneParityRows H).card : ℤ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hp : ((zeroParityRows H).card : ℤ)*((oneParityRows H).card : ℤ)=(n : ℤ)-1 := by nlinarith
  have heq : (((zeroParityRows H).card : ℤ)-1)*(((oneParityRows H).card : ℤ)-1)=0 := by nlinarith
  refine ⟨hp,?_⟩
  rcases mul_eq_zero.mp heq with h | h
  · left; exact_mod_cast sub_eq_zero.mp h
  · right; exact_mod_cast sub_eq_zero.mp h

theorem threshold_defect_squares_baseline {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (he : gramEnergy H=8*((n : ℤ)-1)) :
    ∀ i j,(gramDefectInt H i j)^2=parityBaseline H i j := by
  have hp := (threshold_parity_product hn H hH he).1
  have htotal : (∑ i,∑ j,((gramDefectInt H i j)^2-parityBaseline H i j))=0 := by
    simp_rw [Finset.sum_sub_distrib]
    change gramEnergy H-(∑ i,∑ j,parityBaseline H i j)=0
    rw [he,parityBaseline_sum]
    nlinarith only [hp]
  have hnneg (i j : Fin n) : 0 ≤ (gramDefectInt H i j)^2-parityBaseline H i j :=
    sub_nonneg.mpr (parityBaseline_le_defect_square hn H hH i j)
  intro i j
  have hj := Finset.single_le_sum (fun l _ => hnneg i l) (Finset.mem_univ j)
  have hi : (∑ l,((gramDefectInt H i l)^2-parityBaseline H i l)) ≤
      ∑ k,∑ l,((gramDefectInt H k l)^2-parityBaseline H k l) :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hnneg k l)) (Finset.mem_univ i)
  have hijNonneg := hnneg i j
  have hz : (gramDefectInt H i j)^2-parityBaseline H i j=0 := by omega
  exact sub_eq_zero.mp hz

theorem singleton_parity_class_center {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hs : (zeroParityRows H).card=1 ∨ (oneParityRows H).card=1) :
    ∃ o : Fin n,∀ i,i ≠ o → rowParityColor H i ≠ rowParityColor H o := by
  rcases hs with hs | hs
  · obtain ⟨o,ho⟩ := Finset.card_eq_one.mp hs
    have hoc : rowParityColor H o=0 := by
      have hm : o ∈ zeroParityRows H := by rw [ho]; simp
      simpa only [zeroParityRows,Finset.mem_filter,Finset.mem_univ,true_and] using hm
    refine ⟨o,?_⟩
    intro i hio hc
    have him : i ∈ zeroParityRows H := by simp [zeroParityRows,hc,hoc]
    rw [ho,Finset.mem_singleton] at him
    exact hio him
  · obtain ⟨o,ho⟩ := Finset.card_eq_one.mp hs
    have hoc : rowParityColor H o=1 := by
      have hm : o ∈ oneParityRows H := by rw [ho]; simp
      simpa only [oneParityRows,Finset.mem_filter,Finset.mem_univ,true_and] using hm
    refine ⟨o,?_⟩
    intro i hio hc
    have him : i ∈ oneParityRows H := by simp [oneParityRows,hc,hoc]
    rw [ho,Finset.mem_singleton] at him
    exact hio him

theorem energy_threshold_star_structure {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (he : gramEnergy H=8*((n : ℤ)-1)) :
    ∃ o : Fin n,
      (∀ i,i ≠ o → ∀ j,j ≠ o → rowGram H i j=if i=j then (n : ℤ) else 0) ∧
      ∀ j,j ≠ o → (rowGram H o j)^2=4 := by
  have hs := (threshold_parity_product hn H hH he).2
  obtain ⟨o,ho⟩ := singleton_parity_class_center H hs
  have hsat := threshold_defect_squares_baseline hn H hH he
  refine ⟨o,?_,?_⟩
  · intro i hio j hjo
    have hc : rowParityColor H i=rowParityColor H j := by
      have hi := rowParityColor_cases H i
      have hj := rowParityColor_cases H j
      have hoo := rowParityColor_cases H o
      have hni := ho i hio
      have hnj := ho j hjo
      omega
    have hz := hsat i j
    rw [parityBaseline,if_pos hc] at hz
    have hzero : gramDefectInt H i j=0 := sq_eq_zero_iff.mp hz
    exact sub_eq_zero.mp hzero
  · intro j hjo
    have hz := hsat o j
    rw [parityBaseline,if_neg (Ne.symm (ho j hjo))] at hz
    simpa only [gramDefectInt,if_neg (Ne.symm hjo),sub_zero,Indexed.rowGram,rowGram] using hz


theorem integer_sign_switch_hadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (r c : Fin n → ℤ)
    (hr : ∀ i,r i=1 ∨ r i= -1) (hc : ∀ a,c a=1 ∨ c a= -1) (o : Fin n) :
    Matrix.IsHadamard (Indexed.switchSigns H r c) := by
  letI : Nonempty (Fin n) := ⟨o⟩
  apply (integer_hadamard_iff_rows _).mpr
  refine ⟨Indexed.switchSigns_isSign H r c (Indexed.hadamard_isSign H hH) hr hc,?_⟩
  intro i j
  change Indexed.rowGram (Indexed.switchSigns H r c) i j=if i=j then (Fintype.card (Fin n) : ℤ) else 0
  rw [Indexed.switchSigns_rowGram H r c (fun a => sign_square (hc a)),Indexed.hadamard_rowGram H hH]
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    rw [← pow_two,sign_square (hr i),one_mul]
  · simp [hij]

def signRowDistance {n : ℕ} (x y : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun a => x a ≠ y a)).card

theorem sign_row_dot_distance {n : ℕ} (x y : Fin n → ℤ)
    (hx : ∀ a,x a=1 ∨ x a= -1) (hy : ∀ a,y a=1 ∨ y a= -1) :
    (∑ a,x a*y a)=(n : ℤ)-2*(signRowDistance x y : ℤ) := by
  have he (a : Fin n) : x a*y a=1-2*(if x a ≠ y a then (1 : ℤ) else 0) := by
    rcases hx a with h | h <;> rcases hy a with g | g <;> norm_num [h,g]
  have hcount : (∑ a,if x a ≠ y a then (1 : ℤ) else 0)=(signRowDistance x y : ℤ) := by
    unfold signRowDistance
    rw [Finset.card_filter]
    push_cast <;> rfl
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,hcount]
  simp

theorem star_completed_row_correlation {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hK : Matrix.IsHadamard K) (o : Fin n)
    (hret : ∀ i,i ≠ o → ∀ a,K i a=H i a)
    (hstar : ∀ i,i ≠ o → (rowGram H o i)^2=4) :
    (∑ a,H o a*K o a)^2=((n : ℤ)-2)^2 := by
  let t : ℤ := ∑ a,H o a*K o a
  have hnorm : (∑ a,(H o a)^2)=(n : ℤ) := by
    simp_rw [fun a => sign_square (hH o a)]
    simp
  have he := hadamard_integer_vector_energy K hK (H o)
  rw [hnorm] at he
  have hterm (i : Fin n) : (Matrix.mulVec K (H o) i)^2=4+(if i=o then t^2-4 else 0) := by
    by_cases hi : i=o
    · subst i
      have ht : Matrix.mulVec K (H o) o=t := by
        unfold Matrix.mulVec dotProduct t
        apply Finset.sum_congr rfl
        intro a _
        ring
      simp only [ht,if_pos rfl,ite_true]
      ring
    · have ht : Matrix.mulVec K (H o) i=rowGram H o i := by
        unfold Matrix.mulVec dotProduct rowGram
        apply Finset.sum_congr rfl
        intro a _
        exact (congrArg (fun z : ℤ => z*H o a) (hret i hi a)).trans (mul_comm _ _)
      rw [ht,hstar i hi,if_neg hi]
      ring
  simp_rw [hterm,Finset.sum_add_distrib] at he
  simp at he
  change t^2=((n : ℤ)-2)^2
  nlinarith only [he]

theorem star_closest_completed_row {n : ℕ} (hn : 4 ≤ n)
    (H K : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (hK : Matrix.IsHadamard K)
    (o : Fin n) (hret : ∀ i,i ≠ o → ∀ a,K i a=H i a)
    (hstar : ∀ i,i ≠ o → (rowGram H o i)^2=4) :
    ∃ L : Matrix (Fin n) (Fin n) ℤ,Matrix.IsHadamard L ∧
      (∀ i,i ≠ o → ∀ a,L i a=H i a) ∧ signRowDistance (H o) (L o)=1 := by
  let t : ℤ := ∑ a,H o a*K o a
  have hsq : t^2=((n : ℤ)-2)^2 := star_completed_row_correlation H K hH hK o hret hstar
  have hs : ∃ s : ℤ,(s=1 ∨ s= -1) ∧ s*t=(n : ℤ)-2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨1,Or.inl rfl,by rw [h]; ring⟩
    · exact ⟨-1,Or.inr rfl,by rw [h]; ring⟩
  obtain ⟨s,hsign,hs⟩ := hs
  let r : Fin n → ℤ := fun i => if i=o then s else 1
  have hr (i : Fin n) : r i=1 ∨ r i= -1 := by
    dsimp [r]
    split_ifs
    · exact hsign
    · exact Or.inl rfl
  let L := Indexed.switchSigns K r (fun _ => 1)
  have hL : Matrix.IsHadamard L := integer_sign_switch_hadamard K hK r _ hr (fun _ => Or.inl rfl) o
  have hretain (i : Fin n) (hi : i ≠ o) (a : Fin n) : L i a=H i a := by
    simp only [L,Indexed.switchSigns,r,if_neg hi,one_mul,mul_one]
    exact hret i hi a
  have hdot : (∑ a,H o a*L o a)=(n : ℤ)-2 := by
    simp only [L,Indexed.switchSigns,r,if_pos rfl,ite_true,mul_one]
    calc
      _ = s*(∑ a,H o a*K o a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := hs
  have hdist := sign_row_dot_distance (H o) (L o) (hH o) (Indexed.hadamard_isSign L hL o)
  rw [hdot] at hdist
  exact ⟨L,hL,hretain,by omega⟩

theorem one_row_distance_one_is_flip {n : ℕ} (H L : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hL : Indexed.IsSign L) (o : Fin n)
    (hret : ∀ i,i ≠ o → ∀ a,L i a=H i a) (hdist : signRowDistance (H o) (L o)=1) :
    ∃ j : Fin n,L=flipCell H o j := by
  classical
  obtain ⟨j,hset⟩ := Finset.card_eq_one.mp hdist
  have hj : H o j ≠ L o j := by
    have hm : j ∈ Finset.univ.filter (fun a => H o a ≠ L o a) := by rw [hset]; simp
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hm
  have hneg : L o j= -H o j := by
    have hh := hH o j
    have hl := hL o j
    rcases hh with hh | hh <;> rcases hl with hl | hl <;> omega
  have hkeep (a : Fin n) (ha : a ≠ j) : H o a=L o a := by
    by_contra hne
    have hm : a ∈ Finset.univ.filter (fun a => H o a ≠ L o a) := by simp [hne]
    rw [hset,Finset.mem_singleton] at hm
    exact ha hm
  refine ⟨j,?_⟩
  ext i a
  by_cases hi : i=o
  · subst i
    by_cases ha : a=j
    · subst a
      simpa only [flipCell,eq_self,and_self,ite_true] using hneg
    · simpa only [flipCell,eq_self,ha,and_false,ite_false] using (hkeep a ha).symm
  · simpa only [flipCell,hi,false_and,ite_false] using hret i hi a

theorem energy_only_one_entry_repair {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (he : gramEnergy H=8*((n : ℤ)-1)) :
    ∃! p : Fin n × Fin n,Matrix.IsHadamard (flipCell H p.1 p.2) := by
  obtain ⟨o,horth,hstar⟩ := energy_threshold_star_structure hn H hH he
  have hn4 : 4 ≤ n := by
    obtain ⟨k,hk⟩ := hn
    have ho := o.isLt
    omega
  obtain ⟨K,hK,hret⟩ := integer_completion_missing_row H hH o horth
  obtain ⟨L,hL,hretain,hdist⟩ := star_closest_completed_row hn4 H K hH hK o hret hstar
  obtain ⟨j,hj⟩ := one_row_distance_one_is_flip H L hH (Indexed.hadamard_isSign L hL) o hretain hdist
  have hrepair : Matrix.IsHadamard (flipCell H o j) := by rw [← hj]; exact hL
  refine ⟨(o,j),hrepair,?_⟩
  intro p hp
  exact (one_entry_hadamard_neighbor_unique hn4 H o j p.1 p.2 hrepair hp).symm

theorem nonzero_symmetric_zero_diagonal_rank_lower {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j,E i j=E j i)
    (hd : ∀ i,E i i=0) (hne : E ≠ 0) : 2 ≤ E.rank := by
  classical
  have hex : ∃ i j,E i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext i j; exact h i j)
  obtain ⟨i,j,hp⟩ := hex
  let ix : Fin 2 → Fin n := fun a => if a=0 then i else j
  have hminor : E.submatrix ix ix=!![0,E i j;E i j,0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ix,hd,hs j i]
  have hdet : (E.submatrix ix ix).det ≠ 0 := by
    rw [hminor]
    simpa [Matrix.det_fin_two] using neg_ne_zero.mpr (mul_ne_zero hp hp)
  have hlow := Matrix.rank_submatrix_le E ix ix
  rw [Matrix.rank_of_det_ne_zero hdet] at hlow
  simpa only [Fintype.card_fin] using hlow

theorem zero_gramDefect_iff_hadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (o : Fin n) :
    castRealMatrix (gramDefectInt H)=0 ↔ Matrix.IsHadamard H := by
  letI : Nonempty (Fin n) := ⟨o⟩
  constructor
  · intro hz
    apply (integer_hadamard_iff_rows H).mpr
    refine ⟨hH,?_⟩
    intro i j
    have heR := congrFun (congrFun hz i) j
    simp only [castRealMatrix,Matrix.zero_apply] at heR
    have heI : gramDefectInt H i j=0 := by exact_mod_cast heR
    simpa only [gramDefectInt,gramOn,Indexed.rowGram,Fintype.card_fin] using sub_eq_zero.mp heI
  · intro hh
    ext i j
    have hg := Indexed.hadamard_rowGram H hh i j
    simp only [castRealMatrix,gramDefectInt]
    rw [hg]
    simp

theorem low_rank_threshold_exact_repair {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hrank : (castRealMatrix (gramDefectInt H)).rank ≤ 2)
    (henergy : gramEnergy H ≤ 8*((n : ℤ)-1)) :
    Matrix.IsHadamard H ∨ ∃! p : Fin n × Fin n,Matrix.IsHadamard (flipCell H p.1 p.2) := by
  classical
  by_cases hn0 : n=0
  · subst n
    left
    constructor
    · intro i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
  let o : Fin n := ⟨0,by omega⟩
  by_cases hh : Matrix.IsHadamard H
  · exact Or.inl hh
  have hne : castRealMatrix (gramDefectInt H) ≠ 0 := by
    intro hz
    exact hh ((zero_gramDefect_iff_hadamard H hH o).mp hz)
  have hs (i j : Fin n) : castRealMatrix (gramDefectInt H) i j=castRealMatrix (gramDefectInt H) j i := by
    simp only [castRealMatrix]
    rw [signGramDefect_symmetric H i j]
  have hd (i : Fin n) : castRealMatrix (gramDefectInt H) i i=0 := by
    simp only [castRealMatrix]
    rw [signGramDefect_diagonal H hH i,Int.cast_zero]
  have hlow := nonzero_symmetric_zero_diagonal_rank_lower _ hs hd hne
  have hr : (castRealMatrix (gramDefectInt H)).rank=2 := by omega
  obtain ⟨A,hA,hhalf,he,hdet,heig,hminimum⟩ := complete_rank_two_quantization hn H hH hr
  have hEq : gramEnergy H=8*((n : ℤ)-1) := le_antisymm henergy hminimum
  exact Or.inr (energy_only_one_entry_repair hn H hH hEq)

def checkIntegerHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (H i j=1 ∨ H i j= -1))) &&
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (rowGram H i j=if i=j then (n : ℤ) else 0)))

theorem checkIntegerHadamard_correct {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (o : Fin n) :
    checkIntegerHadamard H=true ↔ Matrix.IsHadamard H := by
  letI : Nonempty (Fin n) := ⟨o⟩
  simp [checkIntegerHadamard,integer_hadamard_iff_rows,Prod.forall,gramOn,rowGram,Fintype.card_fin]

def oneEntryRepairCandidates {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => checkIntegerHadamard (flipCell H p.1 p.2)=true)

theorem threshold_repair_candidates_singleton {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (he : gramEnergy H=8*((n : ℤ)-1)) : (oneEntryRepairCandidates H).card=1 := by
  obtain ⟨p,hp,hunique⟩ := energy_only_one_entry_repair hn H hH he
  apply Finset.card_eq_one.mpr
  refine ⟨p,?_⟩
  ext q
  simp only [oneEntryRepairCandidates,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  rw [checkIntegerHadamard_correct _ p.1]
  exact ⟨fun hq => hunique q hq,fun hq => hq ▸ hp⟩

end PhaseGeometry
