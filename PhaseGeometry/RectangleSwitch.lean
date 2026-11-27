/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.RectangleExamples
public import Mathlib.Tactic.LinearCombination
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry
open scoped Matrix

def symmetricOuter {n : ℕ} (u w : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => u i*w j+w i*u j

theorem symmetricOuter_energy {n : ℕ} (u w : Fin n → ℤ) :
    (∑ i,∑ j,(symmetricOuter u w i j)^2)=
      2*(∑ i,(u i)^2)*(∑ j,(w j)^2)+2*(∑ i,u i*w i)^2 := by
  have he (i j : Fin n) : (symmetricOuter u w i j)^2=
      (u i)^2*(w j)^2+(w i)^2*(u j)^2+2*(u i*w i)*(u j*w j) := by
    unfold symmetricOuter
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem symmetricOuter_disjoint_energy {n : ℕ} (u w : Fin n → ℤ)
    (hdisjoint : ∀ i,u i*w i=0) :
    (∑ i,∑ j,(symmetricOuter u w i j)^2)=2*(∑ i,(u i)^2)*(∑ j,(w j)^2) := by
  rw [symmetricOuter_energy]
  simp_rw [hdisjoint]
  simp

theorem symmetricOuter_disjoint_rank_two {n : ℕ} (u w : Fin n → ℤ)
    (hdisjoint : ∀ i,u i*w i=0) (i j : Fin n) (hui : u i ≠ 0) (hwj : w j ≠ 0) :
    (castRealMatrix (symmetricOuter u w)).rank=2 := by
  let A : Matrix (Fin n) (Fin 2) ℤ := fun r k => if k=0 then u r else w r
  let B : Matrix (Fin 2) (Fin n) ℤ := fun k c => if k=0 then w c else u c
  let ix : Fin 2 → Fin n := fun k => if k=0 then i else j
  have hfac : symmetricOuter u w=A*B := by
    ext r c
    change u r*w c+w r*u c=∑ k : Fin 2,(if k=0 then u r else w r)*(if k=0 then w c else u c)
    simp [Fin.sum_univ_two]
  have hwi : w i=0 := (mul_eq_zero.mp (hdisjoint i)).resolve_left hui
  have huj : u j=0 := (mul_eq_zero.mp (hdisjoint j)).resolve_right hwj
  have hminor : (symmetricOuter u w).submatrix ix ix=!![0,u i*w j;u i*w j,0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ix,symmetricOuter,hwi,huj,mul_comm]
  apply rank_two_from_integer_certificate _ A B ix ix hfac
  rw [hminor]
  have hn := mul_ne_zero hui hwj
  simpa [Matrix.det_fin_two] using (neg_ne_zero.mpr (mul_ne_zero hn hn))

theorem hadamard_integer_vector_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (v : Fin n → ℤ) :
    (∑ i,(Matrix.mulVec H v i)^2)=(n : ℤ)*(∑ a,(v a)^2) := by
  have hc : H.transpose*H=(n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have ht : H.conjTranspose=H.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    simpa only [ht,Fintype.card_fin] using hH.conjTranspose_mul
  have he := Matrix.dotProduct_transpose_mulVec H v (Matrix.mulVec H v)
  rw [Matrix.mulVec_mulVec,hc,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul] at he
  simpa only [dotProduct,pow_two,smul_eq_mul] using he.symm

theorem square_norm_linear_combination {n : ℕ} (u z : Fin n → ℤ) (a b : ℤ) :
    (∑ i,(a*u i+b*z i)^2)=a^2*(∑ i,(u i)^2)+b^2*(∑ i,(z i)^2)+2*a*b*(∑ i,u i*z i) := by
  have he (i : Fin n) : (a*u i+b*z i)^2=
      a^2*(u i)^2+b^2*(z i)^2+(2*a*b)*(u i*z i) := by ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]

def rectangleSwitch {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ := fun i a => H i a-2*u i*v a

def rectangleDefectVector {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Fin n → ℤ) (C : Finset (Fin n)) : Fin n → ℤ :=
  fun i => -2*(Matrix.mulVec H v i)+2*(C.card : ℤ)*u i

theorem supported_sign_norm {n : ℕ} (R : Finset (Fin n)) (u : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0) : (∑ i,(u i)^2)=(R.card : ℤ) := by
  simp_rw [hu]
  simp

theorem rectangle_vector_on_rows {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) (i : Fin n) (hi : i ∈ R) :
    Matrix.mulVec H v i=(C.card : ℤ)*u i := by
  have he (a : Fin n) : H i a*v a=if a ∈ C then u i else 0 := by
    by_cases ha : a ∈ C
    · rw [ite_eq_left ha,hrect i hi a ha]
      have hh : (v a)^2=1 := by simpa only [ite_eq_left ha] using hv a
      linear_combination u i*hh
    · have hh : (v a)^2=0 := by simpa only [ite_eq_right ha] using hv a
      have hz : v a=0 := sq_eq_zero_iff.mp hh
      simp only [hz,mul_zero,ite_eq_right ha]
  unfold Matrix.mulVec dotProduct
  simp_rw [he]
  simp

theorem rectangle_vector_disjoint {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) :
    ∀ i,u i*rectangleDefectVector H u v C i=0 := by
  intro i
  by_cases hi : i ∈ R
  · unfold rectangleDefectVector
    rw [rectangle_vector_on_rows H R C u v hv hrect i hi]
    ring
  · have hh : (u i)^2=0 := by simpa only [ite_eq_right hi] using hu i
    rw [sq_eq_zero_iff.mp hh,zero_mul]

theorem rectangle_vector_norm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) :
    (∑ i,(rectangleDefectVector H u v C i)^2)=
      4*(C.card : ℤ)*((n : ℤ)-(R.card : ℤ)*(C.card : ℤ)) := by
  have hdot : (∑ i,Matrix.mulVec H v i*u i)=(C.card : ℤ)*(R.card : ℤ) := by
    have he (i : Fin n) : Matrix.mulVec H v i*u i=(C.card : ℤ)*(u i)^2 := by
      by_cases hi : i ∈ R
      · rw [rectangle_vector_on_rows H R C u v hv hrect i hi]; ring
      · have hh : (u i)^2=0 := by simpa only [ite_eq_right hi] using hu i
        rw [sq_eq_zero_iff.mp hh]; ring
    simp_rw [he,← Finset.mul_sum,supported_sign_norm R u hu]
  have hnz := hadamard_integer_vector_energy H hH v
  rw [supported_sign_norm C v hv] at hnz
  unfold rectangleDefectVector
  rw [square_norm_linear_combination,hnz,supported_sign_norm R u hu,hdot]
  ring

theorem rectangle_switch_defect {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0) :
    gramDefectInt (rectangleSwitch H u v)=symmetricOuter u (rectangleDefectVector H u v C) := by
  ext i j
  have hg : (∑ a,H i a*H j a)=if i=j then (n : ℤ) else 0 := by
    simpa only [Indexed.rowGram,Fintype.card_fin] using Indexed.hadamard_rowGram H hH i j
  have hvn := supported_sign_norm C v hv
  have he (a : Fin n) : (H i a-2*u i*v a)*(H j a-2*u j*v a)=
      H i a*H j a-(2*u j)*(H i a*v a)-(2*u i)*(H j a*v a)+
        (4*u i*u j)*(v a)^2 := by ring
  change (∑ a,(H i a-2*u i*v a)*(H j a-2*u j*v a))-
      (if i=j then (n : ℤ) else 0)=_
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hg,hvn]
  simp only [symmetricOuter,rectangleDefectVector,Matrix.mulVec,dotProduct]
  ring

theorem rectangle_area_le_order {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (hC : C.Nonempty) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) : R.card*C.card ≤ n := by
  have hw : (0 : ℤ) ≤ ∑ i,(rectangleDefectVector H u v C i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [rectangle_vector_norm H hH R C u v hu hv hrect] at hw
  have hc : (0 : ℤ)<C.card := by exact_mod_cast Finset.card_pos.mpr hC
  have ha : (0 : ℤ) ≤ (n : ℤ)-(R.card : ℤ)*(C.card : ℤ) := by
    by_contra hneg
    have hh := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℤ)<4) hc) (lt_of_not_ge hneg)
    exact not_lt_of_ge hw hh
  have hb : (R.card : ℤ)*(C.card : ℤ) ≤ (n : ℤ) := sub_nonneg.mp ha
  exact_mod_cast hb

theorem rectangle_switch_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) :
    (∑ i,∑ j,(gramDefectInt (rectangleSwitch H u v) i j)^2)=
      8*((R.card : ℤ)*(C.card : ℤ))*((n : ℤ)-(R.card : ℤ)*(C.card : ℤ)) := by
  rw [rectangle_switch_defect H hH C u v hv,
    symmetricOuter_disjoint_energy u _ (rectangle_vector_disjoint H R C u v hu hv hrect),
    supported_sign_norm R u hu,rectangle_vector_norm H hH R C u v hu hv hrect]
  ring

theorem rectangle_switch_rank_two {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a)
    (hpos : 0<R.card*C.card) (hlt : R.card*C.card<n) :
    (castRealMatrix (gramDefectInt (rectangleSwitch H u v))).rank=2 := by
  have hcNat : 0<C.card := by
    by_contra h
    have hz : C.card=0 := by omega
    rw [hz,mul_zero] at hpos
    omega
  have hrNat : 0<R.card := by
    by_contra h
    have hz : R.card=0 := by omega
    rw [hz,zero_mul] at hpos
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hrNat
  have hui : u i ≠ 0 := by
    have hh : (u i)^2=1 := by simpa only [ite_eq_left hi] using hu i
    intro hz
    rw [hz] at hh
    norm_num at hh
  have hc : (0 : ℤ)<C.card := by exact_mod_cast hcNat
  have ha : (0 : ℤ)<(n : ℤ)-(R.card : ℤ)*(C.card : ℤ) := by
    have hh : (R.card : ℤ)*(C.card : ℤ)<(n : ℤ) := by exact_mod_cast hlt
    omega
  have hwp : (0 : ℤ)<∑ j,(rectangleDefectVector H u v C j)^2 := by
    rw [rectangle_vector_norm H hH R C u v hu hv hrect]
    exact mul_pos (mul_pos (by norm_num) hc) ha
  have hex : ∃ j,rectangleDefectVector H u v C j ≠ 0 := by
    by_contra h
    push Not at h
    simp_rw [h,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hwp
    omega
  obtain ⟨j,hwj⟩ := hex
  rw [rectangle_switch_defect H hH C u v hv]
  exact symmetricOuter_disjoint_rank_two u _ (rectangle_vector_disjoint H R C u v hu hv hrect) i j hui hwj

theorem rectangle_switch_entries {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) (i a : Fin n) :
    rectangleSwitch H u v i a=if i ∈ R ∧ a ∈ C then -H i a else H i a := by
  by_cases hi : i ∈ R
  · by_cases ha : a ∈ C
    · simp only [rectangleSwitch,hi,ha,and_self,ite_true]
      rw [hrect i hi a ha]
      ring
    · have hh : (v a)^2=0 := by simpa only [ite_eq_right ha] using hv a
      simp [rectangleSwitch,ha,sq_eq_zero_iff.mp hh]
  · have hh : (u i)^2=0 := by simpa only [ite_eq_right hi] using hu i
    simp [rectangleSwitch,hi,sq_eq_zero_iff.mp hh]

theorem rectangle_switch_isSign {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) : Indexed.IsSign (rectangleSwitch H u v) := by
  intro i a
  rw [rectangle_switch_entries H R C u v hu hv hrect]
  have hh := Indexed.hadamard_isSign H hH i a
  split_ifs
  · rcases hh with hh | hh <;> simp [hh]
  · exact hh

theorem rectangle_switch_full_area {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (hR : R.Nonempty) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) (harea : R.card*C.card=n) :
    Matrix.IsHadamard (rectangleSwitch H u v) := by
  obtain ⟨o,ho⟩ := hR
  letI : Nonempty (Fin n) := ⟨o⟩
  have hW : (∑ i,(rectangleDefectVector H u v C i)^2)=0 := by
    rw [rectangle_vector_norm H hH R C u v hu hv hrect]
    have hc : (R.card : ℤ)*(C.card : ℤ)=(n : ℤ) := by exact_mod_cast harea
    rw [hc,sub_self,mul_zero]
  have hw (i : Fin n) : rectangleDefectVector H u v C i=0 := by
    have hb := Finset.single_le_sum (fun j _ => sq_nonneg (rectangleDefectVector H u v C j)) (Finset.mem_univ i)
    rw [hW] at hb
    exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
  apply (integer_hadamard_iff_rows _).mpr
  refine ⟨rectangle_switch_isSign H hH R C u v hu hv hrect,?_⟩
  intro i j
  have he := congrFun (congrFun (rectangle_switch_defect H hH C u v hv) i) j
  simp only [gramDefectInt,symmetricOuter,hw,mul_zero,zero_mul,add_zero] at he
  simpa only [gramOn,Indexed.rowGram,Fintype.card_fin] using sub_eq_zero.mp he

theorem rectangular_flip_rank_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) :
    (∀ i a,rectangleSwitch H u v i a=if i ∈ R ∧ a ∈ C then -H i a else H i a) ∧
    Indexed.IsSign (rectangleSwitch H u v) ∧ R.card*C.card ≤ n ∧
    (∑ i,∑ j,(gramDefectInt (rectangleSwitch H u v) i j)^2)=
      8*((R.card : ℤ)*(C.card : ℤ))*((n : ℤ)-(R.card : ℤ)*(C.card : ℤ)) ∧
    (0<R.card*C.card → R.card*C.card<n →
      (castRealMatrix (rectangleSwitch H u v)*(castRealMatrix (rectangleSwitch H u v)).transpose-
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).rank=2) ∧
    (R.card*C.card=n → Matrix.IsHadamard (rectangleSwitch H u v)) := by
  refine ⟨rectangle_switch_entries H R C u v hu hv hrect,
    rectangle_switch_isSign H hH R C u v hu hv hrect,?_,
    rectangle_switch_energy H hH R C u v hu hv hrect,?_,?_⟩
  · by_cases hC : C.Nonempty
    · exact rectangle_area_le_order H hH R C hC u v hu hv hrect
    · have hCe : C=∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      simp [hCe]
  · intro hpos hlt
    rw [← gramDefectInt_cast]
    exact rectangle_switch_rank_two H hH R C u v hu hv hrect hpos hlt
  · intro harea
    by_cases hR : R.Nonempty
    · exact rectangle_switch_full_area H hH R C hR u v hu hv hrect harea
    · have hRe : R=∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      have hz (i : Fin n) : u i=0 := by
        have hh : (u i)^2=0 := by simpa [hRe] using hu i
        exact sq_eq_zero_iff.mp hh
      have hsame : rectangleSwitch H u v=H := by
        ext i a
        simp [rectangleSwitch,hz]
      rw [hsame]
      exact hH

end PhaseGeometry
