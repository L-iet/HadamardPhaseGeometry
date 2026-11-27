module

public import PhaseGeometry.TensorTrap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! # Weighted defect-graph lower bounds for every actual sign repair -/

@[expose] public section
namespace PhaseGeometry.Indexed
open scoped BigOperators

def rowChanges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j => H i j ≠ K i j)).card

theorem sign_pair_change_bound {a b c d : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    |a * b - c * d| ≤ 2 * ((if a ≠ c then 1 else 0) +
      (if b ≠ d then 1 else 0)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

theorem repaired_pair_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (i j : ι) (hij : i ≠ j) :
    |rowGram H i j| ≤ 2 * ((rowChanges H K i : ℤ) + rowChanges H K j) := by
  have hz : rowGram K i j = 0 := by rw [hadamard_rowGram K hK]; simp [hij]
  have hs : rowGram H i j = ∑ k, (H i k * H j k - K i k * K j k) := by
    rw [Finset.sum_sub_distrib]
    change rowGram H i j = rowGram H i j - rowGram K i j
    rw [hz, sub_zero]
  rw [hs]
  calc
    _ ≤ ∑ k, |H i k * H j k - K i k * K j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 2 * ((if H i k ≠ K i k then (1 : ℤ) else 0) +
        (if H j k ≠ K j k then (1 : ℤ) else 0)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact sign_pair_change_bound (hH i k) (hH j k)
        (hadamard_isSign K hK i k) (hadamard_isSign K hK j k)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [rowChanges, Finset.card_filter]

def weightedDegree {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j, w i j) + ∑ j, w j i

theorem weighted_incidence_identity {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (f : ι → ℝ) :
    (∑ i, ∑ j, w i j * (f i + f j)) = ∑ i, weightedDegree w i * f i := by
  simp only [mul_add, Finset.sum_add_distrib, weightedDegree, add_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]

theorem weighted_repair_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (Δ : ℝ) (hdegree : ∀ i, weightedDegree w i ≤ Δ) :
    (∑ i, ∑ j, w i j * |(rowGram H i j : ℝ)|) ≤
      2 * Δ * ∑ i, (rowChanges H K i : ℝ) := by
  have hpair : ∀ i j, w i j * |(rowGram H i j : ℝ)| ≤
      2 * (w i j * ((rowChanges H K i : ℝ) + rowChanges H K j)) := by
    intro i j
    by_cases hij : i = j
    · subst j; simp [hdiag]
    · have hb : |(rowGram H i j : ℝ)| ≤
          2 * ((rowChanges H K i : ℝ) + rowChanges H K j) := by
        exact_mod_cast repaired_pair_budget H K hH hK i j hij
      nlinarith [mul_le_mul_of_nonneg_left hb (hw i j)]
  calc
    _ ≤ ∑ i, ∑ j, 2 * (w i j *
        ((rowChanges H K i : ℝ) + rowChanges H K j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpair i j
    _ = 2 * ∑ i, weightedDegree w i * (rowChanges H K i : ℝ) := by
      simp_rw [← Finset.mul_sum]
      rw [weighted_incidence_identity]
    _ ≤ 2 * ∑ i, Δ * (rowChanges H K i : ℝ) := by
      gcongr with i
      exact hdegree i
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem weighted_repair_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (Δ : ℝ) (hΔ : 0 < Δ) (hdegree : ∀ i, weightedDegree w i ≤ Δ) :
    (∑ i, ∑ j, w i j * |(rowGram H i j : ℝ)|) / (2 * Δ) ≤
      ∑ i, (rowChanges H K i : ℝ) := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * Δ)).mpr
  have h := weighted_repair_budget H K hH hK w hw hdiag Δ hdegree
  nlinarith

def upperWeights {n : ℕ} (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i < j then w i j else 0

theorem defect_graph_repair_lower_bound {n : ℕ}
    (H K : Matrix (Fin n) (Fin n) ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (Δ : ℝ) (hΔ : 0 < Δ) (hdegree : ∀ i, weightedDegree (upperWeights w) i ≤ Δ) :
    (∑ i, ∑ j, if i < j then w i j * |(rowGram H i j : ℝ)| else 0) / (2 * Δ) ≤
      ∑ i, (rowChanges H K i : ℝ) := by
  have h := weighted_repair_lower_bound H K hH hK (upperWeights w)
    (by intro i j; unfold upperWeights; split_ifs; exact hw i j; exact le_rfl)
    (by intro i; simp [upperWeights]) Δ hΔ hdegree
  simpa only [upperWeights, ite_mul, zero_mul] using h

end PhaseGeometry.Indexed
