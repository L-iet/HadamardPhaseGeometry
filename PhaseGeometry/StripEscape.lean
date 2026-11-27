/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.HadamardBridge
public import PhaseGeometry.TrapOptimality
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace PhaseGeometry
open scoped BigOperators

def trapLayers (m : ℕ) : Fin m → Matrix (Fin 8) (Fin 8) ℤ := fun _ => trap8

def stripBase1 := flipCell trap8 2 4
def stripBase2 := flipCell stripBase1 2 2
def stripBase3 := flipCell stripBase2 2 3

set_option maxRecDepth 100000 in
theorem strip_base_escape : gramEnergy stripBase1 = 160 ∧
    gramEnergy stripBase2 = 152 ∧ gramEnergy stripBase3 = 128 := by decide

theorem trap_tensor_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) :
    energyOn (layeredMatrix (trapLayers m) B) = 152 * (m : ℤ)^3 := by
  rw [layered_energy _ B hB]
  simp [trapLayers, trap8_energy]
  ring

theorem trap_one_strip_energy_lower {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (p : Fin m) (a b : Fin 8) :
    8 * (m : ℤ)^2 ≤
      energyOn (layeredMatrix (Function.update (trapLayers m) p (flipCell trap8 a b)) B) -
      energyOn (layeredMatrix (trapLayers m) B) := by
  rw [layer_update_energy_change]
  have hh := trap8_every_one_flip_ge160 a b
  have he := trap8_energy
  have hm : (0 : ℤ) ≤ (m : ℤ)^2 := sq_nonneg _
  change 8 * (m : ℤ)^2 ≤ (m : ℤ)^2 * (gramEnergy (flipCell trap8 a b) - gramEnergy trap8)
  nlinarith [mul_nonneg hm (show 0 ≤ gramEnergy (flipCell trap8 a b) - gramEnergy trap8 - 8 by omega)]
  exact hB

theorem trap_two_strip_energy_lower {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (p r : Fin m) (a b c d : Fin 8) :
    energyOn (layeredMatrix (trapLayers m) B) ≤
      energyOn (layeredMatrix
        (Function.update (Function.update (trapLayers m) p (flipCell trap8 a b)) r
          (flipCell (Function.update (trapLayers m) p (flipCell trap8 a b) r) c d)) B) := by
  let L := Function.update (trapLayers m) p (flipCell trap8 a b)
  have h1 := layer_update_energy_change (trapLayers m) B hB p (flipCell trap8 a b)
  have h2 := layer_update_energy_change L B hB r (flipCell (L r) c d)
  have hm : (0 : ℤ) ≤ (m : ℤ)^2 := sq_nonneg _
  by_cases hr : r = p
  · subst r
    have hh := trap8_every_two_flips_nonnegative a b c d
    have hl : L p = flipCell trap8 a b := by simp [L]
    rw [hl] at h2
    change energyOn (layeredMatrix (Function.update L p (flipCell (L p) c d)) B) ≥ _
    rw [hl]
    have hp := mul_nonneg hm (show 0 ≤ gramEnergy (flipCell (flipCell trap8 a b) c d) - gramEnergy trap8 by rw [trap8_energy]; omega)
    dsimp [trapLayers] at h1
    nlinarith
  · have hl : L r = trap8 := by simp [L, hr, trapLayers]
    rw [hl] at h2
    have hh1 := trap8_every_one_flip_ge160 a b
    have hh2 := trap8_every_one_flip_ge160 c d
    have hp1 := mul_nonneg hm (show 0 ≤ gramEnergy (flipCell trap8 a b) - gramEnergy trap8 by rw [trap8_energy]; omega)
    have hp2 := mul_nonneg hm (show 0 ≤ gramEnergy (flipCell trap8 c d) - gramEnergy trap8 by rw [trap8_energy]; omega)
    dsimp [trapLayers] at h1
    change energyOn (layeredMatrix (trapLayers m) B) ≤ energyOn (layeredMatrix (Function.update L r (flipCell (L r) c d)) B)
    rw [hl]
    nlinarith


def stripEscapeLayers {m : ℕ} (p : Fin m) : Fin 4 → Fin m → Matrix (Fin 8) (Fin 8) ℤ :=
  ![trapLayers m, Function.update (trapLayers m) p stripBase1,
    Function.update (trapLayers m) p stripBase2, Function.update (trapLayers m) p stripBase3]

theorem trap_updated_layer_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (p : Fin m) (C : Matrix (Fin 8) (Fin 8) ℤ) :
    energyOn (layeredMatrix (Function.update (trapLayers m) p C) B) =
      152 * (m : ℤ)^3 + (m : ℤ)^2 * (gramEnergy C - 152) := by
  have he := layer_update_energy_change (trapLayers m) B hB p C
  rw [trap_tensor_energy B hB] at he
  simp only [trapLayers, trap8_energy] at he
  omega

theorem strip_escape_energy_path {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) (p : Fin m) :
    energyOn (layeredMatrix (stripEscapeLayers p 0) B) = 152 * (m : ℤ)^3 ∧
    energyOn (layeredMatrix (stripEscapeLayers p 1) B) = 152 * (m : ℤ)^3 + 8*(m : ℤ)^2 ∧
    energyOn (layeredMatrix (stripEscapeLayers p 2) B) = 152 * (m : ℤ)^3 ∧
    energyOn (layeredMatrix (stripEscapeLayers p 3) B) = 152 * (m : ℤ)^3 - 24*(m : ℤ)^2 := by
  have h1 := trap_updated_layer_energy B hB p stripBase1
  have h2 := trap_updated_layer_energy B hB p stripBase2
  have h3 := trap_updated_layer_energy B hB p stripBase3
  rw [strip_base_escape.1] at h1
  rw [strip_base_escape.2.1] at h2
  rw [strip_base_escape.2.2] at h3
  exact ⟨trap_tensor_energy B hB, by simpa [stripEscapeLayers,mul_comm] using h1,
    by simpa [stripEscapeLayers] using h2, by simpa [stripEscapeLayers,mul_comm,sub_eq_add_neg] using h3⟩

def StripEscapeBarrier {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (b : ℤ) : Prop :=
  ∃ k : ℕ, ∃ hk : 0 < k,
    ∃ L : Fin (k+1) → Fin m → Matrix (Fin 8) (Fin 8) ℤ,
    L ⟨0, Nat.zero_lt_succ k⟩ = trapLayers m ∧
    (∀ s : Fin k, ∃ p : Fin m, ∃ a b : Fin 8,
      L s.succ =
        Function.update (L s.castSucc) p (flipCell (L s.castSucc p) a b)) ∧
    energyOn (layeredMatrix (L (Fin.last k)) B) < energyOn (layeredMatrix (trapLayers m) B) ∧
    ∀ s, energyOn (layeredMatrix (L s) B) ≤ energyOn (layeredMatrix (trapLayers m) B) + b

theorem trap_strip_barrier_lower_bound {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    {b : ℤ} (h : StripEscapeBarrier B b) : 8*(m : ℤ)^2 ≤ b := by
  obtain ⟨k,hk,L,hstart,hstep,hend,hbound⟩ := h
  have hzero : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k+1)) = 0 := by ext; simp
  rw [hzero] at hstart
  obtain ⟨p,a,c,hs⟩ := hstep ⟨0,hk⟩
  change L ⟨1, by omega⟩ = Function.update (L 0) p (flipCell (L 0 p) a c) at hs
  rw [hstart] at hs
  have hb := hbound ⟨1, by omega⟩
  rw [hs] at hb
  have he := trap_one_strip_energy_lower B hB p a c
  dsimp [trapLayers] at hb
  omega

theorem trap_strip_barrier_attained {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) :
    StripEscapeBarrier B (8*(m : ℤ)^2) := by
  let p : Fin m := ⟨0,hm⟩
  have he := strip_escape_energy_path B hB p
  have hmz : (0 : ℤ) < m := by omega
  have hs : (0 : ℤ) < (m : ℤ)^2 := sq_pos_of_pos hmz
  refine ⟨3, by norm_num, stripEscapeLayers p, rfl, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · exact ⟨p,2,4,rfl⟩
    · refine ⟨p,2,2,?_⟩
      simp [stripEscapeLayers, stripBase2]
    · refine ⟨p,2,3,?_⟩
      simp [stripEscapeLayers, stripBase3]
  · change energyOn (layeredMatrix (stripEscapeLayers p (3 : Fin 4)) B) < _
    rw [he.2.2.2, trap_tensor_energy B hB]
    nlinarith
  · intro s
    fin_cases s
    · change energyOn (layeredMatrix (stripEscapeLayers p (0 : Fin 4)) B) ≤ _
      rw [he.1,trap_tensor_energy B hB]; nlinarith
    · change energyOn (layeredMatrix (stripEscapeLayers p (1 : Fin 4)) B) ≤ _
      rw [he.2.1,trap_tensor_energy B hB]
    · change energyOn (layeredMatrix (stripEscapeLayers p (2 : Fin 4)) B) ≤ _
      rw [he.2.2.1,trap_tensor_energy B hB]; nlinarith
    · change energyOn (layeredMatrix (stripEscapeLayers p (3 : Fin 4)) B) ≤ _
      rw [he.2.2.2,trap_tensor_energy B hB]; nlinarith

theorem trap_strip_minimum_barrier {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) :
    StripEscapeBarrier B (8*(m : ℤ)^2) ∧
    ∀ b : ℤ, StripEscapeBarrier B b → 8*(m : ℤ)^2 ≤ b :=
  ⟨trap_strip_barrier_attained hm B hB, fun _ => trap_strip_barrier_lower_bound B hB⟩


theorem trap_strip_minimum_steps {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (k : ℕ) (L : Fin (k+1) → Fin m → Matrix (Fin 8) (Fin 8) ℤ)
    (hstart : L ⟨0, Nat.zero_lt_succ k⟩ = trapLayers m)
    (hstep : ∀ s : Fin k, ∃ p : Fin m, ∃ a b : Fin 8,
      L s.succ =
        Function.update (L s.castSucc) p (flipCell (L s.castSucc p) a b))
    (hend : energyOn (layeredMatrix (L (Fin.last k)) B) <
      energyOn (layeredMatrix (trapLayers m) B)) : 3 ≤ k := by
  have hzero : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k+1)) = 0 := by ext; simp
  rw [hzero] at hstart
  by_contra hk
  have hk2 : k ≤ 2 := by omega
  interval_cases k
  · change energyOn (layeredMatrix (L 0) B) < _ at hend
    rw [hstart] at hend
    omega
  · obtain ⟨p,a,b,h1⟩ := hstep (0 : Fin 1)
    change L (1 : Fin 2) = Function.update (L 0) p (flipCell (L 0 p) a b) at h1
    change energyOn (layeredMatrix (L (1 : Fin 2)) B) < _ at hend
    rw [h1,hstart] at hend
    have hh := trap_one_strip_energy_lower B hB p a b
    dsimp [trapLayers] at hend
    have hm : (0 : ℤ) ≤ (m : ℤ)^2 := sq_nonneg _
    omega
  · obtain ⟨p,a,b,h1⟩ := hstep (0 : Fin 2)
    obtain ⟨r,c,d,h2⟩ := hstep (1 : Fin 2)
    change L (1 : Fin 3) = Function.update (L 0) p (flipCell (L 0 p) a b) at h1
    change L (2 : Fin 3) = Function.update (L 1) r (flipCell (L 1 r) c d) at h2
    change energyOn (layeredMatrix (L (2 : Fin 3)) B) < _ at hend
    rw [h2,h1,hstart] at hend
    have hh := trap_two_strip_energy_lower B hB p r a b c d
    dsimp [trapLayers] at hend hh
    omega


def liftBaseCells {m : ℕ} (p : Fin m) (s : Finset (Fin 8 × Fin 8)) :
    Finset ((Fin 8 × Fin m) × (Fin 8 × Fin m)) :=
  (s ×ˢ (Finset.univ : Finset (Fin m))).map
    ⟨fun z => ((z.1.1,p),(z.1.2,z.2)), by
      intro x y h
      exact Prod.ext (Prod.ext (congrArg (fun z => z.1.1) h)
        (congrArg (fun z => z.2.1) h)) (congrArg (fun z => z.2.2) h)⟩

theorem mem_liftBaseCells {m : ℕ} (p : Fin m) (s : Finset (Fin 8 × Fin 8))
    (ir jq : Fin 8 × Fin m) :
    (ir,jq) ∈ liftBaseCells p s ↔ ir.2 = p ∧ (ir.1,jq.1) ∈ s := by
  simp only [liftBaseCells, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨⟨i,j⟩,q⟩,hs,he⟩
    cases he
    exact ⟨rfl,hs⟩
  · rintro ⟨hp,hs⟩
    exact ⟨((ir.1,jq.1),jq.2),hs,by ext <;> simp_all⟩

theorem liftBaseCells_card {m : ℕ} (p : Fin m) (s : Finset (Fin 8 × Fin 8)) :
    (liftBaseCells p s).card = s.card * m := by simp [liftBaseCells]

set_option backward.isDefEq.respectTransparency false in
theorem layer_replacement_changed_positions {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : IsSign B)
    (p : Fin m) (C : Matrix (Fin 8) (Fin 8) ℤ) :
    changedPositions (layeredMatrix (Function.update (trapLayers m) p C) B)
      (layeredMatrix (trapLayers m) B) = liftBaseCells p (differingCells C trap8) := by
  ext ij
  rcases ij with ⟨⟨i,r⟩,⟨j,q⟩⟩
  simp only [changedPositions, differingCells, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_liftBaseCells]
  change (Function.update (trapLayers m) p C r i j * B r q ≠ trap8 i j * B r q) ↔
    r = p ∧ C i j ≠ trap8 i j
  by_cases hr : r = p
  · subst r
    simp only [Function.update_self, true_and]
    have hb : B p q ≠ 0 := by rcases hB p q with hv | hv <;> omega
    constructor
    · intro hn he; exact hn (congrArg (fun z => z * B p q) he)
    · intro hn he; exact hn (mul_right_cancel₀ hb he)
  · rw [Function.update_of_ne hr]
    simp [trapLayers,hr]

set_option maxRecDepth 100000 in
theorem strip_base_three_changed : (differingCells stripBase3 trap8).card = 3 := by decide

set_option maxRecDepth 100000 in
theorem strip_base_only_row_two : ∀ i j : Fin 8, stripBase3 i j ≠ trap8 i j → i = 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem strip_escape_changes_three_m {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : IsSign B) (p : Fin m) :
    (changedPositions (layeredMatrix (Function.update (trapLayers m) p stripBase3) B)
      (layeredMatrix (trapLayers m) B)).card = 3*m := by
  rw [layer_replacement_changed_positions B hB p stripBase3,
    liftBaseCells_card,strip_base_three_changed]

theorem strip_escape_changes_only_one_row {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : IsSign B) (p : Fin m)
    (ir jq : Fin 8 × Fin m)
    (h : layeredMatrix (Function.update (trapLayers m) p stripBase3) B ir jq ≠
      layeredMatrix (trapLayers m) B ir jq) : ir = (2,p) := by
  have hh : (ir,jq) ∈ changedPositions
      (layeredMatrix (Function.update (trapLayers m) p stripBase3) B)
      (layeredMatrix (trapLayers m) B) := by simpa [changedPositions] using h
  rw [layer_replacement_changed_positions B hB p stripBase3,mem_liftBaseCells] at hh
  have hc : stripBase3 ir.1 jq.1 ≠ trap8 ir.1 jq.1 := by
    simpa [differingCells] using hh.2
  exact Prod.ext (strip_base_only_row_two ir.1 jq.1 hc) hh.1

end PhaseGeometry
