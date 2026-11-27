module

public import PhaseGeometry.RepairBudget

/-! # Exact order-four local-search classification -/

@[expose] public section
namespace PhaseGeometry.Indexed

def normalFour (bits : Fin 9 → Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if h : i.val = 0 ∨ j.val = 0 then 1 else
    if bits ⟨3 * (i.val - 1) + (j.val - 1), by omega⟩ then -1 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem normalFour_local_minimum_certificate : ∀ bits : Fin 9 → Bool,
    (∀ a b, gramEnergy (normalFour bits) ≤ gramEnergy (flipCell (normalFour bits) a b)) →
    gramEnergy (normalFour bits) = 0 := by decide

end PhaseGeometry.Indexed
