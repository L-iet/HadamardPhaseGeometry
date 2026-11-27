/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.RankTwoSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry

theorem hadamard_gramEnergy_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) : gramEnergy H=0 := by
  rw [← Indexed.gramEnergy_fin]
  exact Indexed.hadamard_energy_zero H hH

theorem hadamard_rowGram_formula {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (i j : Fin n) :
    rowGram H i j=if i=j then (n : ℤ) else 0 := by
  simpa only [Indexed.rowGram,rowGram,Fintype.card_fin] using Indexed.hadamard_rowGram H hH i j

theorem hadamard_columnGram_formula {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (a b : Fin n) :
    columnGram H a b=if a=b then (n : ℤ) else 0 := by
  simpa only [columnGram,rowGram,Matrix.transpose_apply] using
    hadamard_rowGram_formula H.transpose hH.transpose a b

theorem hadamard_single_flip_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (a b : Fin n) :
    gramEnergy (flipCell H a b)=8*((n : ℤ)-1) := by
  have hs : IsSign H := Indexed.hadamard_isSign H hH
  have hcubic : cubicEntry H a b=(n : ℤ)*H a b := by
    unfold cubicEntry
    simp_rw [hadamard_rowGram_formula H hH]
    simp
  have he := single_flip_energy_change hs a b
  rw [hadamard_gramEnergy_zero H hH,hcubic] at he
  have hh := sign_square (hs a b)
  linear_combination he-8*(n : ℤ)*hh

theorem hadamard_two_distinct_flips_energy_lower {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Matrix.IsHadamard H)
    (a b c d : Fin n) (hne : (a,b) ≠ (c,d)) :
    16*((n : ℤ)-2) ≤ gramEnergy (flipCell (flipCell H a b) c d) := by
  have hs : IsSign H := Indexed.hadamard_isSign H hH
  have hzero := hadamard_gramEnergy_zero H hH
  by_cases hca : c=a
  · subst c
    have hdb : d ≠ b := by intro h; subst d; exact hne rfl
    have he := two_flip_same_row hs a b d hdb
    rw [hzero,hadamard_single_flip_energy H hH,hadamard_single_flip_energy H hH,
      hadamard_columnGram_formula H hH,ite_eq_right (Ne.symm hdb)] at he
    nlinarith only [he]
  · by_cases hdb : d=b
    · subst d
      have he := two_flip_same_column hs a b c hca
      rw [hzero,hadamard_single_flip_energy H hH,hadamard_single_flip_energy H hH,
        hadamard_rowGram_formula H hH,ite_eq_right (Ne.symm hca)] at he
      nlinarith only [he]
    · have he := two_flip_distinct_row_column hs a b c d hca hdb
      rw [hzero,hadamard_single_flip_energy H hH,hadamard_single_flip_energy H hH] at he
      have hp : -1 ≤ H a b*H a d*H c b*H c d := by
        rcases hs a b with hab | hab <;> rcases hs a d with had | had <;>
          rcases hs c b with hcb | hcb <;> rcases hs c d with hcd | hcd <;>
          norm_num [hab,had,hcb,hcd]
      nlinarith only [he,hp]

theorem one_entry_hadamard_neighbor_unique {n : ℕ} (hn : 4 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (a b c d : Fin n)
    (hfirst : Matrix.IsHadamard (flipCell H a b))
    (hsecond : Matrix.IsHadamard (flipCell H c d)) : (a,b)=(c,d) := by
  by_contra hne
  have he := hadamard_two_distinct_flips_energy_lower (flipCell H a b) hfirst a b c d hne
  rw [flipCell_involutive,hadamard_gramEnergy_zero _ hsecond] at he
  have hnI : (4 : ℤ) ≤ n := by exact_mod_cast hn
  omega

/-- Adapted from the original Apache-2.0 codimension-one completion proof in
    the sibling completion-theory project; original author Joshua Mark. -/
theorem real_completion_missing_row {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hsign : ∀ i j,H i j=1 ∨ H i j= -1) (o : Fin n)
    (horth : ∀ i,i ≠ o → ∀ j,j ≠ o →
      (∑ a,H i a*H j a)=(n : ℝ)*(if i=j then 1 else 0)) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ,Matrix.IsHadamard K ∧
      ∀ i,i ≠ o → ∀ j,K i j=H i j := by
  classical
  let N : ℝ := n
  have hN : 0<N := by dsimp [N]; exact_mod_cast Nat.zero_lt_of_lt o.isLt
  have hroot : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
  have hsq : Real.sqrt N*Real.sqrt N=N := Real.mul_self_sqrt (le_of_lt hN)
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i => WithLp.toLp 2 (fun j => if i=o then 0 else H i j/Real.sqrt N)
  let S : Set (Fin n) := {i | i ≠ o}
  have hv : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val ≠ o := i.property
    have hj : j.val ≠ o := j.property
    have hg := horth j.val hj i.val hi
    change (∑ a,H j.val a*H i.val a)=N*(if j.val=i.val then 1 else 0) at hg
    simp only [Set.domRestrict_apply,v,ite_eq_right hi,ite_eq_right hj,PiLp.inner_apply,
      RCLike.inner_apply,conj_trivial]
    simp only [div_mul_div_comm,← Finset.sum_div]
    rw [hsq,hg]
    by_cases hij : i=j
    · subst j
      simp [hN.ne']
    · have hne : j.val ≠ i.val := by
        intro h
        exact hij (Subtype.ext h.symm)
      simp [hne,hij]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => b i j
  have hU : U*U.transpose=1 := by
    ext i j
    change (∑ a,b i a*b j a)=if i=j then 1 else 0
    simpa only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,eq_comm] using b.inner_eq_ite j i
  have hUc : U.transpose*U=1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hU
  let K : Matrix (Fin n) (Fin n) ℝ := Real.sqrt N • U
  have hK : K*K.transpose=N • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [K,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hU,smul_smul,hsq]
  have hKc : K.transpose*K=N • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [K,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hUc,smul_smul,hsq]
  have hret (i : Fin n) (hi : i ≠ o) (j : Fin n) : K i j=H i j := by
    have he := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x j) (hb i hi)
    change b i j=(if i=o then 0 else H i j/Real.sqrt N) at he
    rw [ite_eq_right hi] at he
    change Real.sqrt N*b i j=H i j
    rw [he]
    field_simp
  have hsignK (i j : Fin n) : K i j=1 ∨ K i j= -1 := by
    by_cases hi : i=o
    · subst i
      have hc := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hKc
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hc
      have he (a : Fin n) : K a j*K a j=1+(if a=o then (K o j)^2-1 else 0) := by
        by_cases ha : a=o
        · subst a; simp; ring
        · rw [hret a ha j]
          simp only [ite_eq_right ha,add_zero]
          rcases hsign a j with h | h <;> simp [h]
      simp_rw [he,Finset.sum_add_distrib] at hc
      have hn : N=(n : ℝ) := rfl
      have hsq1 : (K o j)^2=1 := by
        simp [N] at hc
        linarith
      exact sq_eq_one_iff.mp hsq1
    · rw [hret i hi j]
      exact hsign i j
  refine ⟨K,?_,hret⟩
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hsignK i j)
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Fintype.card_fin] using hK
  · apply isRegular_iff_ne_zero.mpr
    simpa only [Fintype.card_fin,N] using hN.ne'

end PhaseGeometry
