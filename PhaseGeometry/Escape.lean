/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace PhaseGeometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact expansion used in the constructive strict-phase escape. -/
theorem bilinear_escape_expansion (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v w : V) (c : ℝ) (hs : B w v = B v w) (hz : B v v = 0) :
    B (c • v - w) (c • v - w) = B w w - 2 * c * B v w := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hs, hz]
  ring

/-- A zero-quadratic direction whose Hessian image is nonzero gives an
explicit strictly negative quadratic direction. The hypotheses are the
exact two scalar identities established for a symmetric phase Hessian. -/
theorem constructive_bilinear_escape (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v w : V) (bound a : ℝ)
    (hs : B w v = B v w) (hz : B v v = 0)
    (hvw : B v w = a) (ha : 0 < a) (hbound : 0 ≤ bound)
    (hww : B w w ≤ bound * a) :
    B ((bound + 1) • v - w) ((bound + 1) • v - w) < 0 := by
  rw [bilinear_escape_expansion B v w (bound + 1) hs hz, hvw]
  nlinarith

/-- The same construction includes the quantitative margin in the paper. -/
theorem constructive_bilinear_escape_margin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v w : V) (bound a : ℝ)
    (hs : B w v = B v w) (hz : B v v = 0)
    (hvw : B v w = a) (hww : B w w ≤ bound * a) :
    B ((bound + 1) • v - w) ((bound + 1) • v - w) ≤ -(bound + 2) * a := by
  rw [bilinear_escape_expansion B v w (bound + 1) hs hz, hvw]
  nlinarith

/-- Integer negative-curvature certificates remain negative after positive
normalization. This is the normalization used by the rational Cayley path. -/
theorem negative_quadratic_normalization (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v : V) (c : ℝ) (hc : 0 < c) (hv : B v v < 0) :
    B (c • v) (c • v) < 0 := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hv)

/-- A positive-semidefinite symmetric bilinear form annihilates a zero
quadratic direction. This is the kernel implication used by the phase proof. -/
theorem positive_semidefinite_zero_orthogonal
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) (v : V) (hv : B v v = 0) :
    ∀ w, B v w = 0 := by
  intro w
  by_contra hne
  let a := B v w
  let b := B w w
  have hb : 0 ≤ b := hpos w
  have ha : 0 < a ^ 2 := sq_pos_of_ne_zero hne
  have hid : B ((b + 1) • v - a • w) ((b + 1) • v - a • w) =
      -(b + 2) * a ^ 2 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hv, hs w v]
    dsimp [a, b]
    ring
  have hp := hpos ((b + 1) • v - a • w)
  rw [hid] at hp
  have hprod : 0 < (b + 2) * a ^ 2 := mul_pos (by linarith) ha
  linarith

end PhaseGeometry
