module

public import PhaseGeometry.RepairBudget

/-! # Sign switching preserves the complete entry-flip energy landscape -/

@[expose] public section
namespace PhaseGeometry.Indexed

def switchSigns {ι : Type*} (H : Matrix ι ι ℤ) (u v : ι → ℤ) : Matrix ι ι ℤ :=
  fun i j => u i * H i j * v j

theorem switchSigns_isSign {ι : Type*} (H : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hH : IsSign H) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hv : ∀ i, v i = 1 ∨ v i = -1) : IsSign (switchSigns H u v) := by
  intro i j
  rcases hu i with h1 | h1 <;> rcases hH i j with h2 | h2 <;>
    rcases hv j with h3 | h3 <;> simp [switchSigns, h1, h2, h3]

theorem switchSigns_rowGram {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℤ) (u v : ι → ℤ) (hv : ∀ j, (v j) ^ 2 = 1) (i j : ι) :
    rowGram (switchSigns H u v) i j = u i * u j * rowGram H i j := by
  have hterm : ∀ k, switchSigns H u v i k * switchSigns H u v j k =
      (u i * u j) * (H i k * H j k) := by
    intro k
    calc
      _ = (u i * u j) * (H i k * H j k) * (v k) ^ 2 := by simp [switchSigns]; ring
      _ = _ := by rw [hv, mul_one]
  unfold rowGram
  simp_rw [hterm, ← Finset.mul_sum]

theorem switchSigns_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hu : ∀ i, (u i) ^ 2 = 1) (hv : ∀ j, (v j) ^ 2 = 1) :
    gramEnergy (switchSigns H u v) = gramEnergy H := by
  unfold gramEnergy
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [switchSigns_rowGram H u v hv]
  by_cases hij : i = j
  · subst j
    have hh : u i * u i = 1 := by nlinarith [hu i]
    simp [hh]
  · simp only [hij, ite_false, sub_zero, mul_pow]
    rw [hu i, hu j]
    ring

theorem switchSigns_flip {ι : Type*} [DecidableEq ι]
    (H : Matrix ι ι ℤ) (u v : ι → ℤ) (a b : ι) :
    switchSigns (flipCell H a b) u v = flipCell (switchSigns H u v) a b := by
  funext i j
  by_cases h : i = a ∧ j = b <;> simp [switchSigns, flipCell, h]

theorem switchSigns_local_minimum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hu : ∀ i, (u i) ^ 2 = 1) (hv : ∀ j, (v j) ^ 2 = 1)
    (hlocal : ∀ a b, gramEnergy H ≤ gramEnergy (flipCell H a b)) :
    ∀ a b, gramEnergy (switchSigns H u v) ≤
      gramEnergy (flipCell (switchSigns H u v) a b) := by
  intro a b
  rw [← switchSigns_flip, switchSigns_energy _ _ _ hu hv, switchSigns_energy _ _ _ hu hv]
  exact hlocal a b

def normalizeSigns {ι : Type*} (H : Matrix ι ι ℤ) (o : ι) : Matrix ι ι ℤ :=
  switchSigns H (fun i => H i o) (fun j => H o o * H o j)

theorem normalizeSigns_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (hH : IsSign H) (o : ι) :
    IsSign (normalizeSigns H o) ∧
    (∀ j, normalizeSigns H o o j = 1) ∧
    (∀ i, normalizeSigns H o i o = 1) ∧
    gramEnergy (normalizeSigns H o) = gramEnergy H := by
  have hu : ∀ i, (H i o) ^ 2 = 1 := fun i => sign_square (hH i o)
  have hv : ∀ j, (H o o * H o j) ^ 2 = 1 := by
    intro j; rw [mul_pow, sign_square (hH o o), sign_square (hH o j)]; ring
  refine ⟨?_, ?_, ?_, switchSigns_energy H _ _ hu hv⟩
  · apply switchSigns_isSign H _ _ hH (fun i => hH i o)
    intro j
    rcases hH o o with h1 | h1 <;> rcases hH o j with h2 | h2 <;> simp [h1, h2]
  · intro j
    change H o o * H o j * (H o o * H o j) = 1
    nlinarith [hv j]
  · intro i
    change H i o * H i o * (H o o * H o o) = 1
    nlinarith [hu i, hu o]

end PhaseGeometry.Indexed
