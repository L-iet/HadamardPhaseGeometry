module

public import PhaseGeometry.OrderFourCertificate
public import PhaseGeometry.Switching
public import PhaseGeometry.OrderFourCount
public import PhaseGeometry.HadamardBridge

@[expose] public section
namespace PhaseGeometry.Indexed

theorem normalFour_representation (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hH : IsSign H) (hrow : ∀ j, H 0 j = 1) (hcol : ∀ i, H i 0 = 1) :
    ∃ bits : Fin 9 → Bool, H = normalFour bits := by
  have hif : ∀ i j, H i j = if H i j = -1 then -1 else 1 := by
    intro i j
    rcases hH i j with h | h <;> simp [h]
  let bits : Fin 9 → Bool := fun k =>
    decide (H ⟨k.val / 3 + 1, by omega⟩ ⟨k.val % 3 + 1, by omega⟩ = -1)
  refine ⟨bits, ?_⟩
  funext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [normalFour]
  all_goals first | exact hrow _ | exact hcol _ |
    (dsimp [bits]; simp only [decide_eq_true_eq]; exact hif _ _)

theorem order_four_local_minimum_hadamard (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hH : IsSign H)
    (hlocal : ∀ a b, gramEnergy H ≤ gramEnergy (flipCell H a b)) :
    Matrix.IsHadamard H := by
  obtain ⟨hN, hrow, hcol, henergy⟩ := normalizeSigns_properties H hH 0
  obtain ⟨bits, hbits⟩ := normalFour_representation (normalizeSigns H 0) hN hrow hcol
  have hu : ∀ i, (H i 0) ^ 2 = 1 := fun i => sign_square (hH i 0)
  have hv : ∀ j, (H 0 0 * H 0 j) ^ 2 = 1 := by
    intro j; rw [mul_pow, sign_square (hH 0 0), sign_square (hH 0 j)]; ring
  have hNL := switchSigns_local_minimum H _ _ hu hv hlocal
  change ∀ a b, gramEnergy (normalizeSigns H 0) ≤
    gramEnergy (flipCell (normalizeSigns H 0) a b) at hNL
  rw [hbits] at hNL
  have hz := normalFour_local_minimum_certificate bits hNL
  have hHz : PhaseGeometry.gramEnergy H = 0 := by
    rw [← gramEnergy_fin, ← henergy, hbits]
    exact hz
  apply (PhaseGeometry.integer_hadamard_iff_rows H).mpr
  refine ⟨hH, ?_⟩
  have hgram := (PhaseGeometry.gramEnergy_eq_zero_iff H).mp hHz
  intro i j
  simpa [PhaseGeometry.gramOn, PhaseGeometry.rowGram] using hgram i j

theorem order_four_local_minimum_iff (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hH : IsSign H) :
    (∀ a b, gramEnergy H ≤ gramEnergy (flipCell H a b)) ↔ Matrix.IsHadamard H := by
  refine ⟨order_four_local_minimum_hadamard H hH, ?_⟩
  intro hh a b
  rw [hadamard_energy_zero H hh, gramEnergy_fin]
  exact PhaseGeometry.gramEnergy_nonnegative _

theorem normalFour_properties (bits : Fin 9 → Bool) :
    IsSign (normalFour bits) ∧ (∀ j, normalFour bits 0 j = 1) ∧
      (∀ i, normalFour bits i 0 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold normalFour
    split_ifs <;> simp
  · intro j; simp [normalFour]
  · intro i; simp [normalFour]

def normalizedFourHadamards : Finset (Matrix (Fin 4) (Fin 4) ℤ) :=
  (Finset.univ.filter (fun bits : Fin 9 → Bool => gramEnergy (normalFour bits) = 0)).image normalFour

theorem normalizedFourHadamards_card : normalizedFourHadamards.card = 6 :=
  normalFour_distinct_zero_energy_count

theorem normalizedFourHadamards_exact (H : Matrix (Fin 4) (Fin 4) ℤ) :
    H ∈ normalizedFourHadamards ↔ Matrix.IsHadamard H ∧
      (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) := by
  constructor
  · intro h
    obtain ⟨bits, hbits, rfl⟩ := Finset.mem_image.mp h
    have hz := (Finset.mem_filter.mp hbits).2
    obtain ⟨hs, hr, hc⟩ := normalFour_properties bits
    refine ⟨order_four_local_minimum_hadamard _ hs ?_, hr, hc⟩
    intro a b
    rw [hz, gramEnergy_fin]
    exact PhaseGeometry.gramEnergy_nonnegative _
  · rintro ⟨hh, hr, hc⟩
    obtain ⟨bits, hb⟩ := normalFour_representation H (hadamard_isSign H hh) hr hc
    apply Finset.mem_image.mpr
    refine ⟨bits, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb.symm⟩
    rw [← hb]
    exact hadamard_energy_zero H hh

end PhaseGeometry.Indexed
