/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module

public import PhaseGeometry.TrapCertificate
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace PhaseGeometry

def differingCells {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => H ij.1 ij.2 ≠ K ij.1 ij.2)

def matrixHamming {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (differingCells H K).card

def toggleCells {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Finset (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (i,j) ∈ s then -H i j else H i j

theorem sign_ne_is_neg {x y : ℤ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hne : x ≠ y) : y = -x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem toggle_difference {n : ℕ} {H K : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSign H) (hK : IsSign K) : toggleCells H (differingCells H K) = K := by
  funext i j
  by_cases he : H i j = K i j
  · simp [toggleCells, differingCells, he]
  · simp only [toggleCells, differingCells, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [if_pos he]
    exact (sign_ne_is_neg (hH i j) (hK i j) he).symm

theorem toggle_empty {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : toggleCells H ∅ = H := by
  funext i j
  simp [toggleCells]

theorem toggle_singleton {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (x : Fin n × Fin n) :
    toggleCells H {x} = flipCell H x.1 x.2 := by
  rcases x with ⟨a,b⟩
  funext i j
  simp [toggleCells, flipCell, Prod.mk.injEq]

theorem toggle_pair {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n × Fin n) (hne : x ≠ y) :
    toggleCells H {x,y} = flipCell (flipCell H x.1 x.2) y.1 y.2 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  have hab : ¬(a = c ∧ b = d) := by
    intro h
    exact hne (Prod.ext h.1 h.2)
  have hba : ¬(c = a ∧ d = b) := by
    intro h
    exact hne (Prod.ext h.1.symm h.2.symm)
  funext i j
  simp only [toggleCells, flipCell, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  by_cases hx : i = a ∧ j = b <;> by_cases hy : i = c ∧ j = d
  · exfalso
    exact hne (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))
  all_goals simp [hx, hy, hab, hba]

/-- Every sign matrix at Hamming distance at most two from the trap has
energy at least 152. This quantifies over all target sign matrices. -/
theorem trap8_no_lower_within_two {K : Matrix (Fin 8) (Fin 8) ℤ}
    (hK : IsSign K) (hd : matrixHamming trap8 K ≤ 2) : 152 ≤ gramEnergy K := by
  have he := toggle_difference trap8_isSign hK
  have hc : (differingCells trap8 K).card = 0 ∨
      (differingCells trap8 K).card = 1 ∨ (differingCells trap8 K).card = 2 := by
    unfold matrixHamming at hd
    omega
  rcases hc with hc | hc | hc
  · have hs := Finset.card_eq_zero.mp hc
    rw [hs, toggle_empty] at he
    rw [← he, trap8_energy]
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
    rw [hx, toggle_singleton] at he
    rw [← he]
    exact le_trans (by norm_num) (trap8_every_one_flip_ge160 x.1 x.2)
  · obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp hc
    rw [hset, toggle_pair trap8 x y hxy] at he
    rw [← he]
    exact trap8_every_two_flips_nonnegative x.1 x.2 y.1 y.2

set_option maxRecDepth 100000 in
theorem trap8_escape_hamming_three :
    matrixHamming trap8 (flipCell (flipCell (flipCell trap8 0 0) 0 5) 7 4) = 3 := by decide

theorem trap8_minimum_escape_distance :
    (∃ K : Matrix (Fin 8) (Fin 8) ℤ,
      IsSign K ∧ gramEnergy K < 152 ∧ matrixHamming trap8 K = 3) ∧
    (∀ K : Matrix (Fin 8) (Fin 8) ℤ, IsSign K → gramEnergy K < 152 →
      3 ≤ matrixHamming trap8 K) := by
  constructor
  · refine ⟨_, flipCell_isSign (flipCell_isSign (flipCell_isSign trap8_isSign 0 0) 0 5) 7 4,
      ?_, trap8_escape_hamming_three⟩
    rw [trap8_three_flip_escape]
    norm_num
  · intro K hK he
    by_contra hd
    have hh := trap8_no_lower_within_two hK (by omega)
    omega

def TrapEscapeBarrier (b : ℤ) : Prop :=
  ∃ k : ℕ, ∃ hk : 0 < k, ∃ M : Fin (k+1) → Matrix (Fin 8) (Fin 8) ℤ,
    M ⟨0, Nat.zero_lt_succ k⟩ = trap8 ∧
    (∀ s : Fin k, ∃ a b : Fin 8,
      M s.succ = flipCell (M s.castSucc) a b) ∧
    gramEnergy (M (Fin.last k)) < 152 ∧
    ∀ s, gramEnergy (M s) ≤ 152 + b

theorem trap8_escape_barrier_lower_bound {b : ℤ} (h : TrapEscapeBarrier b) : 8 ≤ b := by
  obtain ⟨k,hk,M,hstart,hstep,hend,hbound⟩ := h
  obtain ⟨a,c,hs⟩ := hstep ⟨0,hk⟩
  have hzero : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k+1)) = 0 := by ext; simp
  rw [hzero] at hstart
  change M ⟨1, by omega⟩ = flipCell (M 0) a c at hs
  rw [hstart] at hs
  have hb := hbound ⟨1, by omega⟩
  rw [hs] at hb
  have hh := trap8_every_one_flip_ge160 a c
  omega

theorem trap8_escape_barrier_attained : TrapEscapeBarrier 8 := by
  let H1 := flipCell trap8 0 0
  let H2 := flipCell H1 0 5
  let H3 := flipCell H2 7 4
  refine ⟨3, by norm_num, ![trap8,H1,H2,H3], rfl, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · exact ⟨0,0,rfl⟩
    · exact ⟨0,5,rfl⟩
    · exact ⟨7,4,rfl⟩
  · change gramEnergy (flipCell (flipCell (flipCell trap8 0 0) 0 5) 7 4) < 152
    rw [trap8_three_flip_escape]
    norm_num
  · intro s
    fin_cases s
    · change gramEnergy trap8 ≤ 160
      rw [trap8_energy]; norm_num
    · change gramEnergy H1 ≤ 160
      rw [trap8_escape_barrier_witness.1]
    · change gramEnergy H2 ≤ 160
      rw [trap8_escape_barrier_witness.2]; norm_num
    · change gramEnergy H3 ≤ 160
      rw [trap8_three_flip_escape]; norm_num

theorem trap8_minimum_escape_barrier :
    TrapEscapeBarrier 8 ∧ ∀ b : ℤ, TrapEscapeBarrier b → 8 ≤ b :=
  ⟨trap8_escape_barrier_attained, fun _ => trap8_escape_barrier_lower_bound⟩

end PhaseGeometry
