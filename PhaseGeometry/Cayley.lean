/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace PhaseGeometry

noncomputable def cayleyReal (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def cayleyImag (t : ℝ) : ℝ := (2 * t) / (1 + t ^ 2)

/-- The rational Cayley update stays exactly on the unit circle. -/
theorem cayley_unit_circle (t : ℝ) :
    cayleyReal t ^ 2 + cayleyImag t ^ 2 = 1 := by
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  unfold cayleyReal cayleyImag
  field_simp [ht]
  ring

theorem cayley_at_zero : cayleyReal 0 = 1 ∧ cayleyImag 0 = 0 := by
  norm_num [cayleyReal, cayleyImag]

end PhaseGeometry
