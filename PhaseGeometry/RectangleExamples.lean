/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.RepairBudget
public import PhaseGeometry.HadamardBridge
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace PhaseGeometry

def gramDefectInt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Indexed.rowGram H i j-(if i=j then (n : ℤ) else 0)

def castRealMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

theorem rank_two_from_integer_certificate {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℤ) (A : Matrix (Fin n) (Fin 2) ℤ)
    (B : Matrix (Fin 2) (Fin n) ℤ) (r c : Fin 2 → Fin n)
    (hfac : E=A*B) (hminor : (E.submatrix r c).det ≠ 0) : (castRealMatrix E).rank=2 := by
  have hfacR : castRealMatrix E=castRealMatrix A*castRealMatrix B := by
    ext i j
    have he := congrFun (congrFun hfac i) j
    change E i j=∑ k,A i k*B k j at he
    change (E i j : ℝ)=∑ k,(A i k : ℝ)*(B k j : ℝ)
    exact_mod_cast he
  have hminorR : ((castRealMatrix E).submatrix r c).det ≠ 0 := by
    have he : ((E.submatrix r c).det : ℝ)=((castRealMatrix E).submatrix r c).det :=
      (Int.castRingHom ℝ).map_det (E.submatrix r c)
    rw [← he]
    exact_mod_cast hminor
  have hup := Matrix.rank_mul_le_left (castRealMatrix A) (castRealMatrix B)
  rw [← hfacR] at hup
  have hwidth := Matrix.rank_le_width (castRealMatrix A)
  have hlo := Matrix.rank_submatrix_le (castRealMatrix E) r c
  rw [Matrix.rank_of_det_ne_zero hminorR] at hlo
  simp only [Fintype.card_fin] at hlo
  omega

def rectangleBase8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
    1, -1, 1, -1, 1, -1, 1, -1;
    1, 1, -1, -1, 1, 1, -1, -1;
    1, -1, -1, 1, 1, -1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, -1, -1, -1, -1, 1, 1;
    1, -1, -1, 1, -1, 1, 1, -1]

def rectangleFlip8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 1, -1, 1, 1, 1, 1, 1;
    -1, -1, -1, -1, 1, -1, 1, -1;
    1, 1, -1, -1, 1, 1, -1, -1;
    1, -1, -1, 1, 1, -1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, -1, -1, -1, -1, 1, 1;
    1, -1, -1, 1, -1, 1, 1, -1]

def rectangleLeft8 : Matrix (Fin 8) (Fin 2) ℤ :=
  !![-1, 0;
    -1, 0;
    0, 0;
    0, 0;
    0, -1;
    0, -1;
    0, 0;
    0, 0]

def rectangleRight8 : Matrix (Fin 2) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 4, 4, 0, 0;
    4, 4, 0, 0, 0, 0, 0, 0]

theorem rectangleFlip8_sign : Indexed.IsSign rectangleFlip8 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem rectangleBase8_hadamard : Matrix.IsHadamard rectangleBase8 := by
  apply (integer_hadamard_iff_rows _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem rectangleFlip8_factor :
    gramDefectInt rectangleFlip8=rectangleLeft8*rectangleRight8 := by decide +kernel

theorem rectangleFlip8_minor :
    (gramDefectInt rectangleFlip8).submatrix (fun k : Fin 2 => if k=0 then 0 else 4)
      (fun k : Fin 2 => if k=0 then 0 else 4)=!![0,-4;-4,0] := by decide +kernel

def rectangleBase12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1;
    1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1;
    1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1;
    1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1;
    1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1;
    1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1;
    1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1;
    1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1;
    1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1]

def rectangleFlip12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1;
    1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1;
    1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1;
    1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1;
    1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1;
    1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1;
    1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1;
    1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1;
    1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1]

def rectangleLeft12 : Matrix (Fin 12) (Fin 2) ℤ :=
  !![-1, 0;
    -1, 0;
    0, 0;
    0, 0;
    0, -1;
    0, 0;
    0, 0;
    0, 0;
    0, -1;
    0, -1;
    0, -1;
    0, 0]

def rectangleRight12 : Matrix (Fin 2) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 4, 0, 0, 0, 4, 4, 4, 0;
    4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem rectangleFlip12_sign : Indexed.IsSign rectangleFlip12 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem rectangleBase12_hadamard : Matrix.IsHadamard rectangleBase12 := by
  apply (integer_hadamard_iff_rows _).mpr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem rectangleFlip12_factor :
    gramDefectInt rectangleFlip12=rectangleLeft12*rectangleRight12 := by decide +kernel

theorem rectangleFlip12_minor :
    (gramDefectInt rectangleFlip12).submatrix (fun k : Fin 2 => if k=0 then 0 else 4)
      (fun k : Fin 2 => if k=0 then 0 else 4)=!![0,-4;-4,0] := by decide +kernel

theorem rectangleFlip8_rank_two : (castRealMatrix (gramDefectInt rectangleFlip8)).rank=2 := by
  apply rank_two_from_integer_certificate _ rectangleLeft8 rectangleRight8
    (fun k : Fin 2 => if k=0 then 0 else 4) (fun k : Fin 2 => if k=0 then 0 else 4)
    rectangleFlip8_factor
  rw [rectangleFlip8_minor]
  norm_num [Matrix.det_fin_two]

theorem rectangleFlip12_rank_two : (castRealMatrix (gramDefectInt rectangleFlip12)).rank=2 := by
  apply rank_two_from_integer_certificate _ rectangleLeft12 rectangleRight12
    (fun k : Fin 2 => if k=0 then 0 else 4) (fun k : Fin 2 => if k=0 then 0 else 4)
    rectangleFlip12_factor
  rw [rectangleFlip12_minor]
  norm_num [Matrix.det_fin_two]

def changedRowSet {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0<Indexed.rowChanges H K i)

theorem changedPositions_card_eq_row_sum {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) :
    (changedPositions H K).card=∑ i,Indexed.rowChanges H K i := by
  simp only [changedPositions, Indexed.rowChanges, Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem changedRowSet_edge {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hK : Matrix.IsHadamard K)
    (i j : Fin n) (hij : i ≠ j) (hne : Indexed.rowGram H i j ≠ 0) :
    i ∈ changedRowSet H K ∨ j ∈ changedRowSet H K := by
  by_contra h
  push Not at h
  have hi : Indexed.rowChanges H K i=0 := by
    have hh : ¬0<Indexed.rowChanges H K i := by simpa [changedRowSet] using h.1
    omega
  have hj : Indexed.rowChanges H K j=0 := by
    have hh : ¬0<Indexed.rowChanges H K j := by simpa [changedRowSet] using h.2
    omega
  have hb := Indexed.repaired_pair_budget H K hH hK i j hij
  rw [hi,hj] at hb
  have hp := abs_pos.mpr hne
  norm_num at hb
  omega

theorem two_le_card_of_disjoint_pairs {α : Type*} [DecidableEq α] (T : Finset α)
    (r s t u : α) (hrt : r ≠ t) (hru : r ≠ u) (hst : s ≠ t) (hsu : s ≠ u)
    (hfirst : r ∈ T ∨ s ∈ T) (hsecond : t ∈ T ∨ u ∈ T) : 2 ≤ T.card := by
  have hcard (i j : α) (hij : i ≠ j) (hi : i ∈ T) (hj : j ∈ T) : 2 ≤ T.card := by
    have hsub : ({i,j} : Finset α) ⊆ T := by simp [Finset.insert_subset_iff, hi, hj]
    have hc : ({i,j} : Finset α).card=2 := by simp [hij]
    rw [← hc]
    exact Finset.card_le_card hsub
  rcases hfirst with hr | hs <;> rcases hsecond with ht | hu
  · exact hcard r t hrt hr ht
  · exact hcard r u hru hr hu
  · exact hcard s t hst hs ht
  · exact hcard s u hsu hs hu

theorem rectangleFlip8_repair_distance :
    (changedPositions rectangleFlip8 rectangleBase8).card=4 := by decide +kernel

theorem rectangleFlip8_rows_edges :
    Indexed.rowGram rectangleFlip8 0 4 ≠ 0 ∧ Indexed.rowGram rectangleFlip8 1 5 ≠ 0 := by decide +kernel

theorem rectangleFlip8_rows_repair_lower (K : Matrix (Fin 8) (Fin 8) ℤ)
    (hK : Matrix.IsHadamard K) :
    2 ≤ (changedRowSet rectangleFlip8 K).card := by
  have hs : Indexed.IsSign rectangleFlip8 := rectangleFlip8_sign
  have hk : Matrix.IsHadamard K := hK
  apply two_le_card_of_disjoint_pairs _ (0 : Fin 8) 4 1 5
    (by decide) (by decide) (by decide) (by decide)
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip8_rows_edges.1
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip8_rows_edges.2

theorem rectangleFlip8_columns_edges :
    Indexed.rowGram rectangleFlip8.transpose 0 4 ≠ 0 ∧ Indexed.rowGram rectangleFlip8.transpose 2 6 ≠ 0 := by decide +kernel

theorem rectangleFlip8_columns_repair_lower (K : Matrix (Fin 8) (Fin 8) ℤ)
    (hK : Matrix.IsHadamard K) :
    2 ≤ (changedRowSet rectangleFlip8.transpose K.transpose).card := by
  have hs : Indexed.IsSign rectangleFlip8.transpose := fun i j => rectangleFlip8_sign j i
  have hk : Matrix.IsHadamard K.transpose := hK.transpose
  apply two_le_card_of_disjoint_pairs _ (0 : Fin 8) 4 2 6
    (by decide) (by decide) (by decide) (by decide)
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip8_columns_edges.1
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip8_columns_edges.2

theorem rectangleFlip12_repair_distance :
    (changedPositions rectangleFlip12 rectangleBase12).card=4 := by decide +kernel

theorem rectangleFlip12_rows_edges :
    Indexed.rowGram rectangleFlip12 0 4 ≠ 0 ∧ Indexed.rowGram rectangleFlip12 1 8 ≠ 0 := by decide +kernel

theorem rectangleFlip12_rows_repair_lower (K : Matrix (Fin 12) (Fin 12) ℤ)
    (hK : Matrix.IsHadamard K) :
    2 ≤ (changedRowSet rectangleFlip12 K).card := by
  have hs : Indexed.IsSign rectangleFlip12 := rectangleFlip12_sign
  have hk : Matrix.IsHadamard K := hK
  apply two_le_card_of_disjoint_pairs _ (0 : Fin 12) 4 1 8
    (by decide) (by decide) (by decide) (by decide)
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip12_rows_edges.1
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip12_rows_edges.2

theorem rectangleFlip12_columns_edges :
    Indexed.rowGram rectangleFlip12.transpose 0 4 ≠ 0 ∧ Indexed.rowGram rectangleFlip12.transpose 2 5 ≠ 0 := by decide +kernel

theorem rectangleFlip12_columns_repair_lower (K : Matrix (Fin 12) (Fin 12) ℤ)
    (hK : Matrix.IsHadamard K) :
    2 ≤ (changedRowSet rectangleFlip12.transpose K.transpose).card := by
  have hs : Indexed.IsSign rectangleFlip12.transpose := fun i j => rectangleFlip12_sign j i
  have hk : Matrix.IsHadamard K.transpose := hK.transpose
  apply two_le_card_of_disjoint_pairs _ (0 : Fin 12) 4 2 5
    (by decide) (by decide) (by decide) (by decide)
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip12_columns_edges.1
  · exact changedRowSet_edge _ _ hs hk _ _ (by decide) rectangleFlip12_columns_edges.2

def rectangleInverse12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![3, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 1;
    1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1;
    3, 3, -1, -1, 3, -1, -1, -1, 3, 3, 3, -1;
    1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1;
    3, 3, -1, 1, 1, -1, 1, -1, 1, 1, 3, 1;
    3, 3, 1, -1, 3, -1, -1, 1, 1, 1, 1, 1;
    3, 3, 1, 1, 1, 1, -1, -1, 3, 1, 1, -1;
    1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1;
    1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1;
    1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1;
    3, 3, -1, -1, 1, 1, 1, 1, 1, 3, 1, -1;
    1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1]

theorem rectangleFlip12_inverse_certificate :
    rectangleFlip12*rectangleInverse12=(12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide +kernel

theorem rectangleFlip12_det_ne_zero : rectangleFlip12.det ≠ 0 := by
  have he := congrArg Matrix.det rectangleFlip12_inverse_certificate
  rw [Matrix.det_mul] at he
  intro hz
  rw [hz,zero_mul] at he
  rw [Matrix.det_smul,Matrix.det_one] at he
  norm_num at he

def rectangleWeightInt8 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if (i=0 ∨ i=1) ∧ (j=4 ∨ j=5) then 1 else 0

theorem rectangleWeightInt8_nonneg : ∀ i j,0 ≤ rectangleWeightInt8 i j := by
  intro i j
  unfold rectangleWeightInt8
  split_ifs <;> norm_num

theorem rectangleWeightInt8_diagonal : ∀ i,rectangleWeightInt8 i i=0 := by
  intro i
  fin_cases i <;> decide +kernel

theorem rectangleWeightInt8_degree : ∀ i,
    (∑ j,rectangleWeightInt8 i j)+(∑ j,rectangleWeightInt8 j i) ≤ 2 := by
  intro i
  fin_cases i <;> decide +kernel

theorem rectangleWeightInt8_budget :
    (∑ i,∑ j,rectangleWeightInt8 i j*|Indexed.rowGram rectangleFlip8 i j|)=16 := by decide +kernel

theorem rectangleFlip8_entry_repair_lower (K : Matrix (Fin 8) (Fin 8) ℤ)
    (hK : Matrix.IsHadamard K) : 4 ≤ (changedPositions rectangleFlip8 K).card := by
  let w := castRealMatrix rectangleWeightInt8
  have hw (i j : Fin 8) : (0 : ℝ) ≤ w i j := by
    dsimp [w,castRealMatrix]
    exact_mod_cast rectangleWeightInt8_nonneg i j
  have hd (i : Fin 8) : w i i=0 := by
    dsimp [w,castRealMatrix]
    rw [rectangleWeightInt8_diagonal]
    norm_num
  have hdegree (i : Fin 8) : Indexed.weightedDegree w i ≤ (2 : ℝ) := by
    dsimp [w,castRealMatrix,Indexed.weightedDegree]
    exact_mod_cast rectangleWeightInt8_degree i
  have hnum : (∑ i,∑ j,w i j*|(Indexed.rowGram rectangleFlip8 i j : ℝ)|)=16 := by
    dsimp [w,castRealMatrix]
    exact_mod_cast rectangleWeightInt8_budget
  have hb := Indexed.weighted_repair_budget rectangleFlip8 K rectangleFlip8_sign hK
    w hw hd 2 hdegree
  rw [hnum] at hb
  have hreal : (4 : ℝ) ≤ ∑ i,(Indexed.rowChanges rectangleFlip8 K i : ℝ) := by linarith
  rw [changedPositions_card_eq_row_sum]
  exact_mod_cast hreal

def rectangleWeightInt12 : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  if (i=0 ∨ i=1) ∧ (j=4 ∨ j=8 ∨ j=9 ∨ j=10) then 1 else 0

theorem rectangleWeightInt12_nonneg : ∀ i j,0 ≤ rectangleWeightInt12 i j := by
  intro i j
  unfold rectangleWeightInt12
  split_ifs <;> norm_num

theorem rectangleWeightInt12_diagonal : ∀ i,rectangleWeightInt12 i i=0 := by
  intro i
  fin_cases i <;> decide +kernel

theorem rectangleWeightInt12_degree : ∀ i,
    (∑ j,rectangleWeightInt12 i j)+(∑ j,rectangleWeightInt12 j i) ≤ 4 := by
  intro i
  fin_cases i <;> decide +kernel

theorem rectangleWeightInt12_budget :
    (∑ i,∑ j,rectangleWeightInt12 i j*|Indexed.rowGram rectangleFlip12 i j|)=32 := by decide +kernel

theorem rectangleFlip12_entry_repair_lower (K : Matrix (Fin 12) (Fin 12) ℤ)
    (hK : Matrix.IsHadamard K) : 4 ≤ (changedPositions rectangleFlip12 K).card := by
  let w := castRealMatrix rectangleWeightInt12
  have hw (i j : Fin 12) : (0 : ℝ) ≤ w i j := by
    dsimp [w,castRealMatrix]
    exact_mod_cast rectangleWeightInt12_nonneg i j
  have hd (i : Fin 12) : w i i=0 := by
    dsimp [w,castRealMatrix]
    rw [rectangleWeightInt12_diagonal]
    norm_num
  have hdegree (i : Fin 12) : Indexed.weightedDegree w i ≤ (4 : ℝ) := by
    dsimp [w,castRealMatrix,Indexed.weightedDegree]
    exact_mod_cast rectangleWeightInt12_degree i
  have hnum : (∑ i,∑ j,w i j*|(Indexed.rowGram rectangleFlip12 i j : ℝ)|)=32 := by
    dsimp [w,castRealMatrix]
    exact_mod_cast rectangleWeightInt12_budget
  have hb := Indexed.weighted_repair_budget rectangleFlip12 K rectangleFlip12_sign hK
    w hw hd 4 hdegree
  rw [hnum] at hb
  have hreal : (4 : ℝ) ≤ ∑ i,(Indexed.rowChanges rectangleFlip12 K i : ℝ) := by linarith
  rw [changedPositions_card_eq_row_sum]
  exact_mod_cast hreal

theorem gramDefectInt_cast {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    castRealMatrix (gramDefectInt H)=castRealMatrix H*(castRealMatrix H).transpose-
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [castRealMatrix,gramDefectInt,Indexed.rowGram,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]

noncomputable def ExactFourRepairExample {n : ℕ} (H base : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Indexed.IsSign H ∧ Matrix.IsHadamard base ∧
  (castRealMatrix H*(castRealMatrix H).transpose-(n : ℝ) •
    (1 : Matrix (Fin n) (Fin n) ℝ)).rank=2 ∧
  (changedPositions H base).card=4 ∧
  ∀ K : Matrix (Fin n) (Fin n) ℤ,Matrix.IsHadamard K →
    4 ≤ (changedPositions H K).card ∧ 2 ≤ (changedRowSet H K).card ∧
      2 ≤ (changedRowSet H.transpose K.transpose).card

theorem rank_two_nonlocal_repair_examples :
    ExactFourRepairExample rectangleFlip8 rectangleBase8 ∧
    ExactFourRepairExample rectangleFlip12 rectangleBase12 ∧
    (castRealMatrix rectangleFlip12).det ≠ 0 := by
  have h8 : ExactFourRepairExample rectangleFlip8 rectangleBase8 := by
    refine ⟨rectangleFlip8_sign,rectangleBase8_hadamard,?_,rectangleFlip8_repair_distance,?_⟩
    · rw [← gramDefectInt_cast]
      exact rectangleFlip8_rank_two
    · intro K hK
      exact ⟨rectangleFlip8_entry_repair_lower K hK,rectangleFlip8_rows_repair_lower K hK,
        rectangleFlip8_columns_repair_lower K hK⟩
  have h12 : ExactFourRepairExample rectangleFlip12 rectangleBase12 := by
    refine ⟨rectangleFlip12_sign,rectangleBase12_hadamard,?_,rectangleFlip12_repair_distance,?_⟩
    · rw [← gramDefectInt_cast]
      exact rectangleFlip12_rank_two
    · intro K hK
      exact ⟨rectangleFlip12_entry_repair_lower K hK,rectangleFlip12_rows_repair_lower K hK,
        rectangleFlip12_columns_repair_lower K hK⟩
  refine ⟨h8,h12,?_⟩
  have he : (rectangleFlip12.det : ℝ)=(castRealMatrix rectangleFlip12).det :=
    (Int.castRingHom ℝ).map_det rectangleFlip12
  rw [← he]
  exact_mod_cast rectangleFlip12_det_ne_zero

end PhaseGeometry
