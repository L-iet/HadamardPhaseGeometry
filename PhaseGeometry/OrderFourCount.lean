module

public import PhaseGeometry.OrderFourCertificate

@[expose] public section
namespace PhaseGeometry.Indexed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem normalFour_zero_energy_count :
    (Finset.univ.filter (fun bits : Fin 9 → Bool => gramEnergy (normalFour bits) = 0)).card = 6 := by
  decide

theorem normalFour_injective : Function.Injective normalFour := by
  intro b c h
  funext k
  let i : Fin 4 := ⟨k.val / 3 + 1, by omega⟩
  let j : Fin 4 := ⟨k.val % 3 + 1, by omega⟩
  have hi : i.val ≠ 0 := by dsimp [i]; omega
  have hj : j.val ≠ 0 := by dsimp [j]; omega
  have hk : (⟨3 * (i.val - 1) + (j.val - 1), by dsimp [i, j]; omega⟩ : Fin 9) = k := by
    apply Fin.ext
    dsimp [i, j]
    omega
  have hh := congrArg (fun M => M i j) h
  simp only [normalFour, hi, hj, or_self, dite_false, hk] at hh
  cases hb : b k <;> cases hc : c k <;> simp_all

theorem normalFour_distinct_zero_energy_count :
    ((Finset.univ.filter (fun bits : Fin 9 → Bool => gramEnergy (normalFour bits) = 0)).image
      normalFour).card = 6 := by
  rw [Finset.card_image_of_injective _ normalFour_injective, normalFour_zero_energy_count]

end PhaseGeometry.Indexed
