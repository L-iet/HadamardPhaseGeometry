/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PhaseGeometry

/-- Exact arithmetic minimum once the spectral classification has supplied A.
The spectral classification itself remains separately pending. -/
theorem quantized_energy_minimum {n A : ℤ} (_hn : 2 ≤ n)
    (hA : 1 ≤ A) (hhalf : 2 * A ≤ n) :
    8 * (n - 1) ≤ 8 * A * (n - A) := by
  have ha : 0 ≤ A - 1 := by omega
  have hb : 0 ≤ n - A - 1 := by omega
  nlinarith [mul_nonneg ha hb]

/-- The bottom nonzero quantized energy can only have A=1. -/
theorem quantized_threshold_parameter {n A : ℤ} (_hn : 2 ≤ n)
    (hA : 1 ≤ A) (hhalf : 2 * A ≤ n)
    (henergy : 8 * A * (n - A) ≤ 8 * (n - 1)) : A = 1 := by
  by_contra h
  have ha : 0 < A - 1 := by omega
  have hb : 0 < n - A - 1 := by omega
  nlinarith [mul_pos ha hb]

end PhaseGeometry
