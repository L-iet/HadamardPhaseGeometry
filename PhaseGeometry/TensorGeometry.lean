module

public import PhaseGeometry.IndexedCalculus

/-! # Actual Gram and energy identities for Hadamard tensor lifts -/

@[expose] public section
namespace PhaseGeometry.Indexed
open scoped Kronecker

theorem rowGram_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (a c : ι) (r t : κ) :
    rowGram (A ⊗ₖ B) (a, r) (c, t) = rowGram A a c * rowGram B r t := by
  unfold rowGram
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply]
  have hpoint : ∀ j q, (A a j * B r q) * (A c j * B t q) =
      (A a j * A c j) * (B r q * B t q) := by intro j q; ring
  simp_rw [hpoint, ← Finset.mul_sum, ← Finset.sum_mul]

theorem columnGram_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (b d : ι) (r t : κ) :
    columnGram (A ⊗ₖ B) (b, r) (d, t) = columnGram A b d * columnGram B r t := by
  unfold columnGram
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply]
  have hpoint : ∀ j q, (A j b * B q r) * (A j d * B q t) =
      (A j b * A j d) * (B q r * B q t) := by intro j q; ring
  simp_rw [hpoint, ← Finset.mul_sum, ← Finset.sum_mul]

theorem cubicEntry_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (a b : ι) (r t : κ) :
    cubicEntry (A ⊗ₖ B) (a, r) (b, t) = cubicEntry A a b * cubicEntry B r t := by
  unfold cubicEntry
  simp only [Fintype.sum_prod_type, rowGram_kronecker, Matrix.kronecker_apply]
  have hpoint : ∀ j q, (rowGram A a j * rowGram B r q) * (A j b * B q t) =
      (rowGram A a j * A j b) * (rowGram B r q * B q t) := by intro j q; ring
  simp_rw [hpoint, ← Finset.mul_sum, ← Finset.sum_mul]

theorem hadamard_isSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ) (hB : Matrix.IsHadamard B) : IsSign B := by
  intro i j
  exact Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hB.apply_mem i j)

theorem hadamard_rowGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ) (hB : Matrix.IsHadamard B) (r t : ι) :
    rowGram B r t = if r = t then (Fintype.card ι : ℤ) else 0 := by
  have h := congrArg (fun M => M r t) hB.mul_conjTranspose
  simpa [rowGram, Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using h

theorem hadamard_columnGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ) (hB : Matrix.IsHadamard B) (r t : ι) :
    columnGram B r t = if r = t then (Fintype.card ι : ℤ) else 0 := by
  have h := congrArg (fun M => M r t) hB.conjTranspose_mul
  simpa [columnGram, Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using h

theorem hadamard_cubicEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ) (hB : Matrix.IsHadamard B) (r t : ι) :
    cubicEntry B r t = (Fintype.card ι : ℤ) * B r t := by
  unfold cubicEntry
  simp_rw [hadamard_rowGram B hB]
  simp

theorem kronecker_isSign {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ)
    (hA : IsSign A) (hB : IsSign B) : IsSign (A ⊗ₖ B) := by
  rintro ⟨i, r⟩ ⟨j, t⟩
  rcases hA i j with ha | ha <;> rcases hB r t with hb | hb <;>
    simp [ha, hb]

theorem hadamard_tensor_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ)
    (hB : Matrix.IsHadamard B) :
    gramEnergy (A ⊗ₖ B) = (Fintype.card κ : ℤ) ^ 3 * gramEnergy A := by
  have hdefect : ∀ a r c t,
      rowGram (A ⊗ₖ B) (a, r) (c, t) -
          (if (a, r) = (c, t) then (Fintype.card (ι × κ) : ℤ) else 0) =
      if r = t then (Fintype.card κ : ℤ) *
        (rowGram A a c - if a = c then (Fintype.card ι : ℤ) else 0) else 0 := by
    intro a r c t
    rw [rowGram_kronecker, hadamard_rowGram B hB]
    by_cases hr : r = t <;> by_cases ha : a = c <;>
      simp [hr, ha, Fintype.card_prod, Nat.cast_mul] <;> ring
  have hsquare : ∀ a r c t,
      (rowGram (A ⊗ₖ B) (a, r) (c, t) -
          (if (a, r) = (c, t) then (Fintype.card (ι × κ) : ℤ) else 0)) ^ 2 =
      if r = t then (Fintype.card κ : ℤ) ^ 2 *
        (rowGram A a c - if a = c then (Fintype.card ι : ℤ) else 0) ^ 2 else 0 := by
    intro a r c t
    rw [hdefect]
    split_ifs <;> ring
  unfold gramEnergy
  simp only [Fintype.sum_prod_type]
  simp_rw [hsquare]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  ring

end PhaseGeometry.Indexed
