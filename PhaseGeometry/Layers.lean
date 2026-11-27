/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module

public import PhaseGeometry.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PhaseGeometry
universe u
open scoped BigOperators

def gramOn {ι : Type u} [Fintype ι] (H : Matrix ι ι ℤ) (i j : ι) : ℤ :=
  ∑ k, H i k * H j k

def energyOn {ι : Type u} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : ℤ :=
  ∑ i, ∑ j, (gramOn H i j - if i = j then (Fintype.card ι : ℤ) else 0) ^ 2

def layeredMatrix {N m : ℕ} (A : Fin m → Matrix (Fin N) (Fin N) ℤ)
    (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ :=
  fun ip jq => A ip.2 ip.1 jq.1 * B ip.2 jq.2

theorem layered_gram_factor {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (i i' : Fin N) (p p' : Fin m) :
    gramOn (layeredMatrix A B) (i,p) (i',p') =
      (∑ j, A p i j * A p' i' j) * rowGram B p p' := by
  unfold gramOn layeredMatrix rowGram
  rw [Fintype.sum_prod_type]
  simp only
  calc
    _ = ∑ j, ∑ q, (A p i j * A p' i' j) * (B p q * B p' q) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem layered_gram {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0)
    (i i' : Fin N) (p p' : Fin m) :
    gramOn (layeredMatrix A B) (i,p) (i',p') =
      if p = p' then (m : ℤ) * rowGram (A p) i i' else 0 := by
  rw [layered_gram_factor, hB]
  split_ifs with h
  · subst p'; simp [rowGram, mul_comm]
  · simp

/-- The universal Hadamard-row-layer energy decomposition from the paper.
No assumption about the entries of A is needed for the identity. -/
theorem layered_energy {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0) :
    energyOn (layeredMatrix A B) = (m : ℤ) ^ 2 * ∑ p, gramEnergy (A p) := by
  have he : ∀ (i i' : Fin N) (p p' : Fin m),
      (gramOn (layeredMatrix A B) (i,p) (i',p') -
        if (i,p) = (i',p') then (Fintype.card (Fin N × Fin m) : ℤ) else 0) ^ 2 =
      if p = p' then (m : ℤ) ^ 2 *
        (rowGram (A p) i i' - if i = i' then (N : ℤ) else 0) ^ 2 else 0 := by
    intro i i' p p'
    rw [layered_gram A B hB]
    by_cases hp : p = p'
    · subst p'
      by_cases hi : i = i'
      · subst i'; simp [Fintype.card_prod]; ring
      · simp [hi]; ring
    · simp [hp]
  unfold energyOn
  simp only [Fintype.sum_prod_type]
  simp_rw [he]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [gramEnergy, Finset.mul_sum]

theorem layered_orthogonal_iff {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0) :
    (∀ (i i' : Fin N) (p p' : Fin m),
      gramOn (layeredMatrix A B) (i,p) (i',p') =
        if i = i' ∧ p = p' then ((N * m : ℕ) : ℤ) else 0) ↔
      ∀ p i i', rowGram (A p) i i' = if i = i' then (N : ℤ) else 0 := by
  constructor
  · intro h p i i'
    have hp := p.isLt
    have hm : (m : ℤ) ≠ 0 := by omega
    have hh := h i i' p p
    rw [layered_gram A B hB] at hh
    simp only [ite_true, and_true, Nat.cast_mul, eq_self] at hh
    by_cases hi : i = i'
    · rw [if_pos hi] at hh ⊢
      exact mul_left_cancel₀ hm (by simpa [mul_comm] using hh)
    · rw [if_neg hi] at hh ⊢
      exact (mul_eq_zero.mp hh).resolve_left hm
  · intro h i i' p p'
    rw [layered_gram A B hB]
    by_cases hp : p = p'
    · subst p'
      rw [h]
      simp [Nat.cast_mul, mul_comm]
    · simp [hp]

theorem layer_update_energy_change {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0)
    (p : Fin m) (C : Matrix (Fin N) (Fin N) ℤ) :
    energyOn (layeredMatrix (Function.update A p C) B) - energyOn (layeredMatrix A B) =
      (m : ℤ) ^ 2 * (gramEnergy C - gramEnergy (A p)) := by
  have he : ∀ r, gramEnergy (Function.update A p C r) = gramEnergy (A r) +
      if r = p then gramEnergy C - gramEnergy (A p) else 0 := by
    intro r
    by_cases hr : r = p
    · subst r; simp
    · simp [hr]
  rw [layered_energy A B hB, layered_energy (Function.update A p C) B hB]
  have hsum : (∑ r, gramEnergy (Function.update A p C r)) =
      (∑ r, gramEnergy (A r)) + (gramEnergy C - gramEnergy (A p)) := by
    calc
      _ = ∑ r, (gramEnergy (A r) +
          if r = p then gramEnergy C - gramEnergy (A p) else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact he r
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hsum]
  ring

def stripFlip {N m : ℕ} (H : Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ)
    (a : Fin N) (p : Fin m) (b : Fin N) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ :=
  fun ir jq => if ir = (a,p) ∧ jq.1 = b then - H ir jq else H ir jq

/-- A one-cell base update is literally an m-cell strip in one actual row. -/
theorem layered_flip_is_strip {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (p : Fin m) (a b : Fin N) :
    layeredMatrix (Function.update A p (flipCell (A p) a b)) B =
      stripFlip (layeredMatrix A B) a p b := by
  funext ir jq
  rcases ir with ⟨i,r⟩
  rcases jq with ⟨j,q⟩
  by_cases hr : r = p <;> by_cases hi : i = a <;> by_cases hj : j = b
  all_goals simp [layeredMatrix, stripFlip, flipCell, hr, hi, hj,
    Prod.mk.injEq]

theorem layered_strip_energy_change {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0)
    (p : Fin m) (a b : Fin N) :
    energyOn (stripFlip (layeredMatrix A B) a p b) - energyOn (layeredMatrix A B) =
      (m : ℤ) ^ 2 * (gramEnergy (flipCell (A p) a b) - gramEnergy (A p)) := by
  rw [← layered_flip_is_strip]
  exact layer_update_energy_change A B hB p _

set_option backward.isDefEq.respectTransparency false in
/-- Replacing one row in one base layer is exactly one ordinary row
replacement in the expanded matrix, with the displayed new row. -/
theorem layered_row_replacement {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (p : Fin m) (a : Fin N) (newRow : Fin N → ℤ) :
    layeredMatrix (Function.update A p (Function.update (A p) a newRow)) B =
      Function.update (layeredMatrix A B) (a,p)
        (fun jq => newRow jq.1 * B p jq.2) := by
  funext ir jq
  rcases ir with ⟨i,r⟩
  rcases jq with ⟨j,q⟩
  change Function.update A p (Function.update (A p) a newRow) r i j * B r q =
    Function.update (layeredMatrix A B) (a,p)
      (fun jq => newRow jq.1 * B p jq.2) (i,r) (j,q)
  by_cases hr : r = p
  · subst r
    rw [Function.update_self]
    by_cases hi : i = a
    · subst i
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi]
      rw [Function.update_of_ne (show (i,p) ≠ (a,p) by simpa)]
      rfl
  · rw [Function.update_of_ne hr]
    rw [Function.update_of_ne (show (i,r) ≠ (a,p) by
      intro h; exact hr (congrArg Prod.snd h))]
    rfl

end PhaseGeometry
