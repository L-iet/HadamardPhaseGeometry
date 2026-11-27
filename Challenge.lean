/- Independent mathlib-only supporting specifications. Intentional placeholders are isolated here; Solution and all proof modules do not import this module. These supporting targets do not stand in for the pending principal theorems. -/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
namespace PhaseGeometry
universe u
open scoped BigOperators
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem constructive_bilinear_escape (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v w : V) (bound a : ℝ)
    (hs : B w v = B v w) (hz : B v v = 0)
    (hvw : B v w = a) (ha : 0 < a) (hbound : 0 ≤ bound)
    (hww : B w w ≤ bound * a) :
    B ((bound + 1) • v - w) ((bound + 1) • v - w) < 0 := by sorry
theorem constructive_bilinear_escape_margin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v w : V) (bound a : ℝ)
    (hs : B w v = B v w) (hz : B v v = 0)
    (hvw : B v w = a) (hww : B w w ≤ bound * a) :
    B ((bound + 1) • v - w) ((bound + 1) • v - w) ≤ -(bound + 2) * a := by sorry
theorem positive_semidefinite_zero_orthogonal
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) (v : V) (hv : B v v = 0) :
    ∀ w, B v w = 0 := by sorry
noncomputable def cayleyReal (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def cayleyImag (t : ℝ) : ℝ := (2 * t) / (1 + t ^ 2)
theorem cayley_unit_circle (t : ℝ) :
    cayleyReal t ^ 2 + cayleyImag t ^ 2 = 1 := by sorry
theorem quantized_energy_minimum {n A : ℤ} (hn : 2 ≤ n)
    (hA : 1 ≤ A) (hhalf : 2 * A ≤ n) :
    8 * (n - 1) ≤ 8 * A * (n - A) := by sorry
theorem quantized_threshold_parameter {n A : ℤ} (hn : 2 ≤ n)
    (hA : 1 ≤ A) (hhalf : 2 * A ≤ n)
    (henergy : 8 * A * (n - A) ≤ 8 * (n - 1)) : A = 1 := by sorry
theorem even_gaussian_gap {a b : ℤ} (he : Even (a + b))
    (hsmall : a ^ 2 + b ^ 2 < 2) : a = 0 ∧ b = 0 := by sorry
theorem gaussian_gap {a b : ℤ} (hsmall : a ^ 2 + b ^ 2 < 1) :
    a = 0 ∧ b = 0 := by sorry
theorem even_rounding_error_threshold {n D η : ℝ} (hn : 0 < n)
    (hη : η ≤ D / (2 * n ^ 2)) (hD : D < 2 * n) :
    2 * n * η < 2 := by sorry
def fromMasks {n : ℕ} (masks : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (masks i).testBit j.val then -1 else 1
def rowGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  ∑ k, H i k * H j k
def gramEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ i, ∑ j, (rowGram H i j - if i = j then (n : ℤ) else 0) ^ 2
def flipCell {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = a ∧ j = b then - H i j else H i j
def trap8 : Matrix (Fin 8) (Fin 8) ℤ :=
  fromMasks ![84, 44, 30, 230, 133, 73, 111, 51]
def repaired8 : Matrix (Fin 8) (Fin 8) ℤ :=
  fromMasks ![84, 44, 31, 2, 133, 73, 103, 49]
theorem trap8_energy : gramEnergy trap8 = 152 := by sorry
theorem repaired8_gram : ∀ i j, rowGram repaired8 i j =
    if i = j then (8 : ℤ) else 0 := by sorry
theorem trap8_three_flip_escape :
    gramEnergy (flipCell (flipCell (flipCell trap8 0 0) 0 5) 7 4) = 128 := by sorry
theorem trap8_escape_barrier_witness :
    gramEnergy (flipCell trap8 0 0) = 160 ∧
    gramEnergy (flipCell (flipCell trap8 0 0) 0 5) = 152 := by sorry
theorem trap8_every_one_flip_raises : ∀ a b : Fin 8,
    152 < gramEnergy (flipCell trap8 a b) := by sorry
theorem trap8_four_row_repair_energies :
    gramEnergy (fromMasks ![84, 44, 30, 2, 133, 73, 111, 51]) = 120 ∧
    gramEnergy (fromMasks ![84, 44, 31, 2, 133, 73, 111, 51]) = 96 ∧
    gramEnergy (fromMasks ![84, 44, 31, 2, 133, 73, 103, 51]) = 56 ∧
    gramEnergy repaired8 = 0 := by sorry
def IsSign {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, H i j = 1 ∨ H i j = -1
def cubicEntry {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) : ℤ :=
  ∑ j, rowGram H a j * H j b
theorem single_flip_energy_change {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSign H) (a b : Fin n) :
    gramEnergy (flipCell H a b) - gramEnergy H =
      8 * ((2 * (n : ℤ) - 1) - H a b * cubicEntry H a b) := by sorry
def columnGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (b d : Fin n) : ℤ :=
  ∑ j, H j b * H j d
theorem two_flip_same_row {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSign H) (a b d : Fin n) (hd : d ≠ b) :
    gramEnergy (flipCell (flipCell H a b) a d) - gramEnergy H =
      (gramEnergy (flipCell H a b) - gramEnergy H) +
      (gramEnergy (flipCell H a d) - gramEnergy H) +
      16 * (H a b * H a d * columnGram H b d - 1) := by sorry
theorem two_flip_same_column {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSign H) (a b c : Fin n) (hc : c ≠ a) :
    gramEnergy (flipCell (flipCell H a b) c b) - gramEnergy H =
      (gramEnergy (flipCell H a b) - gramEnergy H) +
      (gramEnergy (flipCell H c b) - gramEnergy H) +
      16 * (H a b * H c b * rowGram H a c - 1) := by sorry
theorem two_flip_distinct_row_column {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSign H) (a b c d : Fin n) (hc : c ≠ a) (hd : d ≠ b) :
    gramEnergy (flipCell (flipCell H a b) c d) - gramEnergy H =
      (gramEnergy (flipCell H a b) - gramEnergy H) +
      (gramEnergy (flipCell H c d) - gramEnergy H) +
      16 * H a b * H a d * H c b * H c d := by sorry
theorem single_flip_change_eight_times_odd {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsSign H) (hn : Even n) (a b : Fin n) :
    ∃ q : ℤ, gramEnergy (flipCell H a b) - gramEnergy H = 8 * (2 * q + 1) := by sorry
theorem single_flip_nonzero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsSign H) (hn : Even n) (a b : Fin n) :
    gramEnergy (flipCell H a b) ≠ gramEnergy H := by sorry
def gramOn {ι : Type u} [Fintype ι] (H : Matrix ι ι ℤ) (i j : ι) : ℤ :=
  ∑ k, H i k * H j k
def energyOn {ι : Type u} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : ℤ :=
  ∑ i, ∑ j, (gramOn H i j - if i = j then (Fintype.card ι : ℤ) else 0) ^ 2
def layeredMatrix {N m : ℕ} (A : Fin m → Matrix (Fin N) (Fin N) ℤ)
    (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ :=
  fun ip jq => A ip.2 ip.1 jq.1 * B ip.2 jq.2
theorem layered_gram {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0)
    (i i' : Fin N) (p p' : Fin m) :
    gramOn (layeredMatrix A B) (i,p) (i',p') =
      if p = p' then (m : ℤ) * rowGram (A p) i i' else 0 := by sorry
theorem layered_energy {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0) :
    energyOn (layeredMatrix A B) = (m : ℤ) ^ 2 * ∑ p, gramEnergy (A p) := by sorry
theorem layered_orthogonal_iff {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0) :
    (∀ (i i' : Fin N) (p p' : Fin m),
      gramOn (layeredMatrix A B) (i,p) (i',p') =
        if i = i' ∧ p = p' then ((N * m : ℕ) : ℤ) else 0) ↔
      ∀ p i i', rowGram (A p) i i' = if i = i' then (N : ℤ) else 0 := by sorry
theorem layer_update_energy_change {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0)
    (p : Fin m) (C : Matrix (Fin N) (Fin N) ℤ) :
    energyOn (layeredMatrix (Function.update A p C) B) - energyOn (layeredMatrix A B) =
      (m : ℤ) ^ 2 * (gramEnergy C - gramEnergy (A p)) := by sorry
def stripFlip {N m : ℕ} (H : Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ)
    (a : Fin N) (p : Fin m) (b : Fin N) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℤ :=
  fun ir jq => if ir = (a,p) ∧ jq.1 = b then - H ir jq else H ir jq
theorem layered_flip_is_strip {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (p : Fin m) (a b : Fin N) :
    layeredMatrix (Function.update A p (flipCell (A p) a b)) B =
      stripFlip (layeredMatrix A B) a p b := by sorry
theorem layered_strip_energy_change {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0)
    (p : Fin m) (a b : Fin N) :
    energyOn (stripFlip (layeredMatrix A B) a p b) - energyOn (layeredMatrix A B) =
      (m : ℤ) ^ 2 * (gramEnergy (flipCell (A p) a b) - gramEnergy (A p)) := by sorry
theorem layered_row_replacement {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (p : Fin m) (a : Fin N) (newRow : Fin N → ℤ) :
    layeredMatrix (Function.update A p (Function.update (A p) a newRow)) B =
      Function.update (layeredMatrix A B) (a,p)
        (fun jq => newRow jq.1 * B p jq.2) := by sorry
theorem integer_hadamard_iff_rows {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℤ) : H.IsHadamard ↔
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, gramOn H i j = if i = j then (Fintype.card ι : ℤ) else 0 := by sorry
theorem layered_hadamard_iff {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ p, IsSign (A p)) (hB : B.IsHadamard) :
    (layeredMatrix A B).IsHadamard ↔ ∀ p, (A p).IsHadamard := by sorry
def changedPositions {ι : Type u} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) : Finset (ι × ι) :=
  Finset.univ.filter (fun ij => H ij.1 ij.2 ≠ K ij.1 ij.2)
def stripPositions {N m : ℕ} (a : Fin N) (p : Fin m) (b : Fin N) :
    Finset ((Fin N × Fin m) × (Fin N × Fin m)) :=
  (Finset.univ : Finset (Fin m)).map
    ⟨fun q => ((a,p),(b,q)), fun _ _ h => congrArg (fun ij => ij.2.2) h⟩
theorem layered_strip_changed_card {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ p, IsSign (A p)) (hB : IsSign B) (p : Fin m) (a b : Fin N) :
    (changedPositions (stripFlip (layeredMatrix A B) a p b) (layeredMatrix A B)).card = m := by sorry
def trapRowGramTable : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![8, 0, 2, 0, 0, 0, -2, -2],
    ![0, 8, 2, 0, 0, 0, 2, -2],
    ![2, 2, 8, -2, -2, -2, 0, 0],
    ![0, 0, -2, 8, 0, -4, 2, -2],
    ![0, 0, -2, 0, 8, 0, -2, -2],
    ![0, 0, -2, -4, 0, 8, 2, -2],
    ![-2, 2, 0, 2, -2, 2, 8, 0],
    ![-2, -2, 0, -2, -2, -2, 0, 8]]
def trapColumnGramTable : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![8, 0, -4, 0, -2, 0, 0, 0],
    ![0, 8, 0, 0, 2, 4, 0, 0],
    ![-4, 0, 8, 0, -2, 0, 0, 0],
    ![0, 0, 0, 8, -2, 0, 0, -4],
    ![-2, 2, -2, -2, 8, -2, -2, -2],
    ![0, 4, 0, 0, -2, 8, 0, 0],
    ![0, 0, 0, 0, -2, 0, 8, 0],
    ![0, 0, 0, -4, -2, 0, 0, 8]]
def trapCostTable : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![8, 40, 40, 72, 40, 8, 72, 72],
    ![40, 72, 8, 8, 40, 72, 72, 40],
    ![8, 72, 40, 40, 8, 72, 40, 8],
    ![40, 40, 8, 40, 40, 8, 40, 8],
    ![72, 8, 72, 40, 40, 40, 72, 8],
    ![8, 8, 40, 8, 40, 40, 40, 40],
    ![72, 40, 72, 8, 8, 8, 40, 40],
    ![40, 8, 8, 72, 8, 40, 40, 72]]
theorem trap8_every_one_flip_ge160 (a b : Fin 8) :
    160 ≤ gramEnergy (flipCell trap8 a b) := by sorry
def trapPairInteraction (a b c d : Fin 8) : ℤ :=
  if c = a then 16 * (trap8 a b * trap8 a d * trapColumnGramTable b d - 1)
  else if d = b then 16 * (trap8 a b * trap8 c b * trapRowGramTable a c - 1)
  else 16 * trap8 a b * trap8 a d * trap8 c b * trap8 c d
theorem trap8_every_two_flips_nonnegative : ∀ a b c d : Fin 8,
    152 ≤ gramEnergy (flipCell (flipCell trap8 a b) c d) := by sorry
def differingCells {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => H ij.1 ij.2 ≠ K ij.1 ij.2)
def matrixHamming {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (differingCells H K).card
def toggleCells {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Finset (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (i,j) ∈ s then -H i j else H i j
theorem trap8_minimum_escape_distance :
    (∃ K : Matrix (Fin 8) (Fin 8) ℤ,
      IsSign K ∧ gramEnergy K < 152 ∧ matrixHamming trap8 K = 3) ∧
    (∀ K : Matrix (Fin 8) (Fin 8) ℤ, IsSign K → gramEnergy K < 152 →
      3 ≤ matrixHamming trap8 K) := by sorry
def TrapEscapeBarrier (b : ℤ) : Prop :=
  ∃ k : ℕ, ∃ hk : 0 < k, ∃ M : Fin (k+1) → Matrix (Fin 8) (Fin 8) ℤ,
    M ⟨0, Nat.zero_lt_succ k⟩ = trap8 ∧
    (∀ s : Fin k, ∃ a b : Fin 8,
      M s.succ = flipCell (M s.castSucc) a b) ∧
    gramEnergy (M (Fin.last k)) < 152 ∧
    ∀ s, gramEnergy (M s) ≤ 152 + b
theorem trap8_minimum_escape_barrier :
    TrapEscapeBarrier 8 ∧ ∀ b : ℤ, TrapEscapeBarrier b → 8 ≤ b := by sorry
def trapLayers (m : ℕ) : Fin m → Matrix (Fin 8) (Fin 8) ℤ := fun _ => trap8
def stripBase1 := flipCell trap8 2 4
def stripBase2 := flipCell stripBase1 2 2
def stripBase3 := flipCell stripBase2 2 3
theorem trap_tensor_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) :
    energyOn (layeredMatrix (trapLayers m) B) = 152 * (m : ℤ)^3 := by sorry
theorem trap_one_strip_energy_lower {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (p : Fin m) (a b : Fin 8) :
    8 * (m : ℤ)^2 ≤
      energyOn (layeredMatrix (Function.update (trapLayers m) p (flipCell trap8 a b)) B) -
      energyOn (layeredMatrix (trapLayers m) B) := by sorry
theorem trap_two_strip_energy_lower {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (p r : Fin m) (a b c d : Fin 8) :
    energyOn (layeredMatrix (trapLayers m) B) ≤
      energyOn (layeredMatrix
        (Function.update (Function.update (trapLayers m) p (flipCell trap8 a b)) r
          (flipCell (Function.update (trapLayers m) p (flipCell trap8 a b) r) c d)) B) := by sorry
def stripEscapeLayers {m : ℕ} (p : Fin m) : Fin 4 → Fin m → Matrix (Fin 8) (Fin 8) ℤ :=
  ![trapLayers m, Function.update (trapLayers m) p stripBase1,
    Function.update (trapLayers m) p stripBase2, Function.update (trapLayers m) p stripBase3]
theorem strip_escape_energy_path {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) (p : Fin m) :
    energyOn (layeredMatrix (stripEscapeLayers p 0) B) = 152 * (m : ℤ)^3 ∧
    energyOn (layeredMatrix (stripEscapeLayers p 1) B) = 152 * (m : ℤ)^3 + 8*(m : ℤ)^2 ∧
    energyOn (layeredMatrix (stripEscapeLayers p 2) B) = 152 * (m : ℤ)^3 ∧
    energyOn (layeredMatrix (stripEscapeLayers p 3) B) = 152 * (m : ℤ)^3 - 24*(m : ℤ)^2 := by sorry
def StripEscapeBarrier {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (b : ℤ) : Prop :=
  ∃ k : ℕ, ∃ hk : 0 < k,
    ∃ L : Fin (k+1) → Fin m → Matrix (Fin 8) (Fin 8) ℤ,
    L ⟨0, Nat.zero_lt_succ k⟩ = trapLayers m ∧
    (∀ s : Fin k, ∃ p : Fin m, ∃ a b : Fin 8,
      L s.succ =
        Function.update (L s.castSucc) p (flipCell (L s.castSucc p) a b)) ∧
    energyOn (layeredMatrix (L (Fin.last k)) B) < energyOn (layeredMatrix (trapLayers m) B) ∧
    ∀ s, energyOn (layeredMatrix (L s) B) ≤ energyOn (layeredMatrix (trapLayers m) B) + b
theorem trap_strip_minimum_barrier {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0) :
    StripEscapeBarrier B (8*(m : ℤ)^2) ∧
    ∀ b : ℤ, StripEscapeBarrier B b → 8*(m : ℤ)^2 ≤ b := by sorry
theorem trap_strip_minimum_steps {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, rowGram B p q = if p = q then (m : ℤ) else 0)
    (k : ℕ) (L : Fin (k+1) → Fin m → Matrix (Fin 8) (Fin 8) ℤ)
    (hstart : L ⟨0, Nat.zero_lt_succ k⟩ = trapLayers m)
    (hstep : ∀ s : Fin k, ∃ p : Fin m, ∃ a b : Fin 8,
      L s.succ =
        Function.update (L s.castSucc) p (flipCell (L s.castSucc p) a b))
    (hend : energyOn (layeredMatrix (L (Fin.last k)) B) <
      energyOn (layeredMatrix (trapLayers m) B)) : 3 ≤ k := by sorry
def liftBaseCells {m : ℕ} (p : Fin m) (s : Finset (Fin 8 × Fin 8)) :
    Finset ((Fin 8 × Fin m) × (Fin 8 × Fin m)) :=
  (s ×ˢ (Finset.univ : Finset (Fin m))).map
    ⟨fun z => ((z.1.1,p),(z.1.2,z.2)), by
      intro x y h
      exact Prod.ext (Prod.ext (congrArg (fun z => z.1.1) h)
        (congrArg (fun z => z.2.1) h)) (congrArg (fun z => z.2.2) h)⟩
theorem strip_escape_changes_three_m {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : IsSign B) (p : Fin m) :
    (changedPositions (layeredMatrix (Function.update (trapLayers m) p stripBase3) B)
      (layeredMatrix (trapLayers m) B)).card = 3*m := by sorry
theorem strip_escape_changes_only_one_row {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : IsSign B) (p : Fin m)
    (ir jq : Fin 8 × Fin m)
    (h : layeredMatrix (Function.update (trapLayers m) p stripBase3) B ir jq ≠
      layeredMatrix (trapLayers m) B ir jq) : ir = (2,p) := by sorry
end PhaseGeometry
-- BEGIN INDEXED TENSOR TARGETS
namespace PhaseGeometry.Indexed
open scoped Kronecker
def rowGram {ι : Type*} [Fintype ι] (H : Matrix ι ι ℤ) (i j : ι) : ℤ :=
  ∑ k, H i k * H j k
def gramEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : ℤ :=
  ∑ i, ∑ j, (rowGram H i j - if i = j then (Fintype.card ι : ℤ) else 0) ^ 2
def flipCell {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℤ) (a b : ι) : Matrix ι ι ℤ :=
  fun i j => if i = a ∧ j = b then -H i j else H i j
def IsSign {ι : Type*} (H : Matrix ι ι ℤ) : Prop := ∀ i j, H i j = 1 ∨ H i j = -1
def cubicEntry {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) (a b : ι) : ℤ :=
  ∑ j, rowGram H a j * H j b
def columnGram {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) (b d : ι) : ℤ :=
  ∑ j, H j b * H j d
def tensorTrap {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ := trap8 ⊗ₖ B
def rowChanges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j => H i j ≠ K i j)).card
def weightedDegree {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j, w i j) + ∑ j, w j i
def upperWeights {n : ℕ} (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i < j then w i j else 0
def switchSigns {ι : Type*} (H : Matrix ι ι ℤ) (u v : ι → ℤ) : Matrix ι ι ℤ :=
  fun i j => u i * H i j * v j
def normalizeSigns {ι : Type*} (H : Matrix ι ι ℤ) (o : ι) : Matrix ι ι ℤ :=
  switchSigns H (fun i => H i o) (fun j => H o o * H o j)
def normalFour (bits : Fin 9 → Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if h : i.val = 0 ∨ j.val = 0 then 1 else
    if bits ⟨3 * (i.val - 1) + (j.val - 1), by omega⟩ then -1 else 1
def normalizedFourHadamards : Finset (Matrix (Fin 4) (Fin 4) ℤ) :=
  (Finset.univ.filter (fun bits : Fin 9 → Bool => gramEnergy (normalFour bits) = 0)).image normalFour
def repairBase : Fin 5 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![trap8, fromMasks ![84,44,30,2,133,73,111,51],
    fromMasks ![84,44,31,2,133,73,111,51],
    fromMasks ![84,44,31,2,133,73,103,51], repaired8]
def repairRow : Fin 4 → Fin 8 := ![3,2,6,7]
def repairEnergy : Fin 5 → ℤ := ![152,120,96,56,0]
def repairBlock {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (k : Fin 5) :
    Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ := repairBase k ⊗ₖ B
def repairLayers {m : ℕ} (k : Fin 4) (s : Fin (m + 1)) :
    Fin m → Matrix (Fin 8) (Fin 8) ℤ :=
  fun p => if p.val < s.val then repairBase k.succ else repairBase k.castSucc
def repairRowPath {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin 4) (s : Fin (m + 1)) :
    Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ :=
  PhaseGeometry.layeredMatrix (repairLayers k s) B
theorem tensorTrap_isSign {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) : IsSign (tensorTrap B) := by sorry
theorem tensorTrap_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) : gramEnergy (tensorTrap B) = 152 * (m : ℤ) ^ 3 := by sorry
theorem tensorTrap_single_cost {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (a b : Fin 8) (r t : Fin m) :
    gramEnergy (flipCell (tensorTrap B) (a, r) (b, t)) - gramEnergy (tensorTrap B) =
      (m : ℤ) * trapCostTable a b + 8 * ((m : ℤ) - 1) := by sorry
theorem tensorTrap_minimum_single_cost {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    (∀ a b : Fin 8 × Fin m, 16 * (m : ℤ) - 8 ≤
      gramEnergy (flipCell (tensorTrap B) a b) - gramEnergy (tensorTrap B)) ∧
    ∃ a b : Fin 8 × Fin m, gramEnergy (flipCell (tensorTrap B) a b) -
      gramEnergy (tensorTrap B) = 16 * (m : ℤ) - 8 := by sorry
theorem tensorTrap_minimum_two_cost {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    (∀ a b c d : Fin 8 × Fin m, c ≠ a ∨ d ≠ b →
      32 * ((m : ℤ) - 1) ≤
        gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d) -
          gramEnergy (tensorTrap B)) ∧
    ∃ a b c d : Fin 8 × Fin m, (c ≠ a ∨ d ≠ b) ∧
      gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d) -
        gramEnergy (tensorTrap B) = 32 * ((m : ℤ) - 1) := by sorry
theorem tensorTrap_zero_energy_competitor {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    ∃ C : Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ,
      Matrix.IsHadamard C ∧ gramEnergy C = 0 := by sorry
theorem tensorTrap_strict_local_minimum {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    0 < gramEnergy (tensorTrap B) ∧
    (∀ a b, gramEnergy (tensorTrap B) < gramEnergy (flipCell (tensorTrap B) a b)) ∧
    (∀ a b c d, c ≠ a ∨ d ≠ b → gramEnergy (tensorTrap B) <
      gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d)) := by sorry
theorem exists_power_two_hadamard (r : ℕ) :
    ∃ B : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ, Matrix.IsHadamard B := by sorry
theorem power_two_strict_traps (r : ℕ) (hr : 1 ≤ r) :
    ∃ H C : Matrix (Fin 8 × Fin (2 ^ r)) (Fin 8 × Fin (2 ^ r)) ℤ,
      IsSign H ∧ Matrix.IsHadamard C ∧ gramEnergy C = 0 ∧
      gramEnergy H = 152 * ((2 ^ r : ℕ) : ℤ) ^ 3 ∧
      0 < gramEnergy H ∧
      (∀ a b, gramEnergy H < gramEnergy (flipCell H a b)) ∧
      (∀ a b c d, c ≠ a ∨ d ≠ b →
        gramEnergy H < gramEnergy (flipCell (flipCell H a b) c d)) := by sorry
theorem repaired_pair_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (i j : ι) (hij : i ≠ j) :
    |rowGram H i j| ≤ 2 * ((rowChanges H K i : ℤ) + rowChanges H K j) := by sorry
theorem weighted_repair_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (Δ : ℝ) (hdegree : ∀ i, weightedDegree w i ≤ Δ) :
    (∑ i, ∑ j, w i j * |(rowGram H i j : ℝ)|) ≤
      2 * Δ * ∑ i, (rowChanges H K i : ℝ) := by sorry
theorem weighted_repair_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (Δ : ℝ) (hΔ : 0 < Δ) (hdegree : ∀ i, weightedDegree w i ≤ Δ) :
    (∑ i, ∑ j, w i j * |(rowGram H i j : ℝ)|) / (2 * Δ) ≤
      ∑ i, (rowChanges H K i : ℝ) := by sorry
theorem defect_graph_repair_lower_bound {n : ℕ}
    (H K : Matrix (Fin n) (Fin n) ℤ) (hH : IsSign H) (hK : Matrix.IsHadamard K)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (Δ : ℝ) (hΔ : 0 < Δ) (hdegree : ∀ i, weightedDegree (upperWeights w) i ≤ Δ) :
    (∑ i, ∑ j, if i < j then w i j * |(rowGram H i j : ℝ)| else 0) / (2 * Δ) ≤
      ∑ i, (rowChanges H K i : ℝ) := by sorry
theorem switchSigns_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (u v : ι → ℤ)
    (hu : ∀ i, (u i) ^ 2 = 1) (hv : ∀ j, (v j) ^ 2 = 1) :
    gramEnergy (switchSigns H u v) = gramEnergy H := by sorry
theorem switchSigns_flip {ι : Type*} [DecidableEq ι]
    (H : Matrix ι ι ℤ) (u v : ι → ℤ) (a b : ι) :
    switchSigns (flipCell H a b) u v = flipCell (switchSigns H u v) a b := by sorry
theorem normalizeSigns_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (hH : IsSign H) (o : ι) :
    IsSign (normalizeSigns H o) ∧
    (∀ j, normalizeSigns H o o j = 1) ∧
    (∀ i, normalizeSigns H o i o = 1) ∧
    gramEnergy (normalizeSigns H o) = gramEnergy H := by sorry
theorem order_four_local_minimum_iff (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hH : IsSign H) :
    (∀ a b, gramEnergy H ≤ gramEnergy (flipCell H a b)) ↔ Matrix.IsHadamard H := by sorry
theorem normalizedFourHadamards_card : normalizedFourHadamards.card = 6 := by sorry
theorem normalizedFourHadamards_exact (H : Matrix (Fin 4) (Fin 4) ℤ) :
    H ∈ normalizedFourHadamards ↔ Matrix.IsHadamard H ∧
      (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) := by sorry
theorem repairBase_isSign (k : Fin 5) : IsSign (repairBase k) := by sorry
theorem repairRowPath_isSign {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 4) (s : Fin (m + 1)) :
    IsSign (repairRowPath B k s) := by sorry
theorem repairBlock_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 5) :
    gramEnergy (repairBlock B k) = (m : ℤ) ^ 3 * repairEnergy k := by sorry
theorem repairBlock_strict {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) (k : Fin 4) :
    gramEnergy (repairBlock B k.succ) < gramEnergy (repairBlock B k.castSucc) := by sorry
theorem repairBlock_row_update {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin 4) (ir jq : Fin 8 × Fin m) :
    repairBlock B k.succ ir jq = if ir.1 = repairRow k then
      repairBase k.succ (repairRow k) jq.1 * B ir.2 jq.2
      else repairBlock B k.castSucc ir jq := by sorry
theorem repairBlock_endpoint {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) : Matrix.IsHadamard (repairBlock B (Fin.last 4)) := by sorry
theorem repairBlock_changed_count {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    (PhaseGeometry.changedPositions (repairBlock B 0) (repairBlock B (Fin.last 4))).card =
      7 * m ^ 2 := by sorry
theorem repairRowPath_endpoints {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (k : Fin 4) :
    repairRowPath B k 0 = repairBlock B k.castSucc ∧
    repairRowPath B k (Fin.last m) = repairBlock B k.succ := by sorry
theorem repairRowPath_one_row {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin 4) (s : Fin m) :
    repairRowPath B k s.succ = Function.update (repairRowPath B k s.castSucc)
      (repairRow k, s) (fun jq => repairBase k.succ (repairRow k) jq.1 * B s jq.2) := by sorry
theorem repairRowPath_cost {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 4) (s : Fin m) :
    gramEnergy (repairRowPath B k s.succ) - gramEnergy (repairRowPath B k s.castSucc) =
      (m : ℤ) ^ 2 * (repairEnergy k.succ - repairEnergy k.castSucc) := by sorry
theorem repairRowPath_strict {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 4) (s : Fin m) :
    gramEnergy (repairRowPath B k s.succ) < gramEnergy (repairRowPath B k s.castSucc) := by sorry
theorem repairRowPath_step_count (m : ℕ) : Fintype.card (Fin 4 × Fin m) = 4 * m := by sorry
theorem repairRowPath_join {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (k : Fin 3) :
    repairRowPath B k.castSucc (Fin.last m) = repairRowPath B k.succ 0 := by sorry
theorem repairRowPath_start {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    repairRowPath B 0 0 = tensorTrap B := by sorry
theorem repairRowPath_finish {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) :
    Matrix.IsHadamard (repairRowPath B (Fin.last 3) (Fin.last m)) := by sorry
end PhaseGeometry.Indexed
namespace PhaseGeometry
open scoped ComplexConjugate Matrix.Norms.Elementwise
noncomputable def phaseEntry (a x : ℝ) : ℂ := (a : ℂ)*Complex.exp ((x : ℂ)*Complex.I)
noncomputable def phaseMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (θ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i a => phaseEntry (H i a : ℝ) (θ i a)
noncomputable def phaseGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (θ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  phaseMatrix H θ*(phaseMatrix H θ).conjTranspose
noncomputable def phaseEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (θ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i,∑ j,Complex.normSq (phaseGram H θ i j-if i=j then (n : ℂ) else 0)
def rectangleVector {n : ℕ} (i j a b : Fin n) (p : Fin n × Fin n) : ℤ :=
  (if p=(i,a) then 1 else 0)+(if p=(j,b) then 1 else 0)-
    (if p=(i,b) then 1 else 0)-(if p=(j,a) then 1 else 0)
def rectangleWeightInt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j a b : Fin n) : ℤ :=
  (H i a*H j a)*(H i b*H j b)
theorem phase_integer_hessian_rectangle_formula {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) :
    (∀ θ,phaseEnergy H θ=∑ i,∑ j,‖(phaseMatrix H θ*(phaseMatrix H θ).conjTranspose-
      (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j‖^2) ∧
    ContDiff ℝ (2 : ℕ) (phaseEnergy H) ∧
    ∃ L : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ,
      L.transpose=L ∧
      (∀ p q,L p q= -4*(∑ i,∑ j,∑ a,∑ b,if i<j ∧ a<b then
        rectangleWeightInt H i j a b*rectangleVector i j a b p*rectangleVector i j a b q else 0)) ∧
      ∀ p q,deriv (fun s : ℝ => deriv (fun t : ℝ => phaseEnergy H
        (s • Matrix.single p.1 p.2 (1 : ℝ)+t • Matrix.single q.1 q.2 (1 : ℝ))) 0) 0=(L p q : ℝ) := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
def integerPhaseHessian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ := fun p q =>
  -4*(∑ i,∑ j,∑ a,∑ b,if i<j ∧ a<b then
    rectangleWeightInt H i j a b*rectangleVector i j a b p*rectangleVector i j a b q else 0)
noncomputable def rectangleAngle {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (i j a b : Fin n) : ℝ := (θ i a-θ j a)-(θ i b-θ j b)
noncomputable def rectangleWeight {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (i j a b : Fin n) : ℝ := ((H i a : ℝ)*(H j a : ℝ))*((H i b : ℝ)*(H j b : ℝ))
abbrev RectangleIndex (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)
theorem rectangleAngle_add {n : ℕ} (θ φ : Matrix (Fin n) (Fin n) ℝ) (i j a b : Fin n) :
    rectangleAngle (θ+φ) i j a b=rectangleAngle θ i j a b+rectangleAngle φ i j a b := by
  simp only [rectangleAngle,Matrix.add_apply]
  ring
theorem rectangleAngle_smul {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (i j a b : Fin n) :
    rectangleAngle (t • θ) i j a b=t*rectangleAngle θ i j a b := by
  simp only [rectangleAngle,Matrix.smul_apply,smul_eq_mul]
  ring
noncomputable def rectangleAngleLinear {n : ℕ} (i j a b : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun θ := rectangleAngle θ i j a b
  map_add' u v := rectangleAngle_add u v i j a b
  map_smul' c u := by
    simpa only [RingHom.id_apply,smul_eq_mul] using rectangleAngle_smul u c i j a b
noncomputable def phaseBilinearForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
  -(∑ r : RectangleIndex n,rectangleWeight H r.1.1 r.1.2 r.2.1 r.2.2 •
    (rectangleAngleLinear r.1.1 r.1.2 r.2.1 r.2.2).smulRight
      (rectangleAngleLinear r.1.1 r.1.2 r.2.1 r.2.2))
noncomputable def realRowGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℝ :=
  ∑ a,(H i a : ℝ)*(H j a : ℝ)
noncomputable def phaseFirstGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ a,(H i a : ℝ)*(H j a : ℝ)*(u i a-u j a)
noncomputable def phaseRowSecond {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ a,(H i a : ℝ)*(H j a : ℝ)*(u i a-u j a)*(v i a-v j a)
noncomputable def columnPairDirection {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := fun i c =>
  (if c = a then (H i a : ℝ) * (H i b : ℝ) else 0) +
  (if c = b then (H i a : ℝ) * (H i b : ℝ) else 0)
theorem phase_hessian_quadratic_identification {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (u : Matrix (Fin n) (Fin n) ℝ) :
    deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0=
      ∑ p : Fin n × Fin n,u p.1 p.2*(∑ q : Fin n × Fin n,(integerPhaseHessian H p q : ℝ)*u q.1 q.2) := by sorry
theorem phaseBilinearForm_row_value {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    phaseBilinearForm H u v=2*(∑ i : Fin n,∑ j : Fin n,(phaseFirstGram H u i j*phaseFirstGram H v i j - 
      realRowGram H i j*phaseRowSecond H u v i j)) := by sorry
theorem phase_energy_second_nonnegative_of_orthogonal {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (horth : ∀ i j, realRowGram H i j = if i = j then (n : ℝ) else 0)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0 := by sorry
theorem columnPairDirection_firstGram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b i j : Fin n) :
    phaseFirstGram H (columnPairDirection H a b) i j = 0 := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
noncomputable def rowCubic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (i a : Fin n) : ℝ := ∑ j, realRowGram H i j*(H j a : ℝ)
theorem columnPairDirection_quadratic_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b) :
    phaseBilinearForm H (columnPairDirection H a b) (columnPairDirection H a b) = 0 := by sorry
theorem phaseBilinearForm_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Matrix (Fin n) (Fin n) ℝ) :
    phaseBilinearForm H.transpose u.transpose v.transpose = phaseBilinearForm H u v := by sorry
theorem phase_psd_uniform_cubic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H)
    (hpos : ∀ u : Matrix (Fin n) (Fin n) ℝ, 0 ≤ phaseBilinearForm H u u)
    (o : Fin n) : ∃ l : ℝ, ∀ i a, rowCubic H i a = l*(H i a : ℝ) := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
theorem phase_strict_saddle_classification {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) :
    ((∀ u : Matrix (Fin n) (Fin n) ℝ,
      0 ≤ deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0) ↔ Matrix.IsHadamard H) ∧
    (¬Matrix.IsHadamard H → ∃ u : Matrix (Fin n) (Fin n) ℝ,
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • u))) 0 < 0) := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
def integerQuadratic {K : Type*} [Fintype K] (L : Matrix K K ℤ) (z : K → ℤ) : ℤ :=
  ∑ i,∑ j,L i j*z i*z j
def integerPhaseCast {n : ℕ} (z : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ := fun i a => (z i a : ℝ)
def negativeQuadraticCode {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (k : ℕ) : Prop :=
  match Encodable.decode (α := K → ℤ) k with
  | none => False
  | some z => integerQuadratic L z < 0
instance negativeQuadraticCode_decidable {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (k : ℕ) : Decidable (negativeQuadraticCode L k) := by
  unfold negativeQuadraticCode
  split <;> infer_instance
def firstNegativeQuadraticVector {K : Type*} [Fintype K] [Encodable K]
    (L : Matrix K K ℤ) (h : ∃ k, negativeQuadraticCode L k) : K → ℤ :=
  (Encodable.decode (α := K → ℤ) (Nat.find h)).getD (fun _ => 0)
theorem integer_phase_direction_exists {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ z : Matrix (Fin n) (Fin n) ℤ,
      integerQuadratic (integerPhaseHessian H) (fun p => z p.1 p.2)<0 ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast z))) 0<0 := by sorry
theorem integer_phase_escape_search {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ h : ∃ k, negativeQuadraticCode (integerPhaseHessian H) k,
      integerQuadratic (integerPhaseHessian H)
        (firstNegativeQuadraticVector (integerPhaseHessian H) h)<0 ∧
      (∀ k < Nat.find h, ¬negativeQuadraticCode (integerPhaseHessian H) k) ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast
        (fun i a => firstNegativeQuadraticVector (integerPhaseHessian H) h (i,a))))) 0<0 := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
def integerHessianImage {n : ℕ} (H z : Matrix (Fin n) (Fin n) ℤ)
    (p : Fin n × Fin n) : ℤ := ∑ q : Fin n × Fin n,integerPhaseHessian H p q*z q.1 q.2
def integerColumnPair {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i c =>
  (if c=a then H i a*H i b else 0)+(if c=b then H i a*H i b else 0)
def integerRowAbsBound {K : Type*} [Fintype K] (L : Matrix K K ℤ) : ℤ :=
  (Finset.univ.sup (fun i => (∑ j,|L i j|).toNat) : ℕ)
def columnPairEscape {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i c =>
  (integerRowAbsBound (integerPhaseHessian H)+1)*integerColumnPair H a b i c-
    integerHessianImage H (integerColumnPair H a b) (i,c)
def IsPairOrNullCertificate {n : ℕ} (H z : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∃ a b, a ≠ b ∧ integerHessianImage H (integerColumnPair H a b) ≠ 0 ∧
    z=columnPairEscape H a b) ∨
  (∃ a b, a ≠ b ∧ integerHessianImage H.transpose (integerColumnPair H.transpose a b) ≠ 0 ∧
    z=(columnPairEscape H.transpose a b).transpose) ∨
  (∃ u v : Fin n → ℤ, u ≠ 0 ∧ v ≠ 0 ∧ Matrix.mulVec H.transpose u=0 ∧ Matrix.mulVec H v=0 ∧
    z=(fun i a => H i a*u i*v a))
theorem integer_pair_kernel_escape {K : Type*} [Fintype K]
    (L : Matrix K K ℤ) (hs : ∀ i j,L i j=L j i)
    (v w : K → ℤ) (hw : ∀ i,w i=∑ j,L i j*v j)
    (hz : integerQuadratic L v=0) (hne : w ≠ 0)
    (bound : ℤ) (hb : 0 ≤ bound) (hbound : ∀ i,(∑ j,|L i j|) ≤ bound) :
    integerQuadratic L (fun i => (bound+1)*v i-w i)  ≤ 
      -(bound+2)*(∑ i,(w i)^2) ∧
    integerQuadratic L (fun i => (bound+1)*v i-w i)<0 := by sorry
theorem columnPairEscape_negative {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (a b : Fin n) (hab : a ≠ b)
    (hne : integerHessianImage H (integerColumnPair H a b) ≠ 0) :
    integerQuadratic (integerPhaseHessian H) (fun p => columnPairEscape H a b p.1 p.2)<0 ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast (columnPairEscape H a b)))) 0<0 := by sorry
theorem integer_pair_or_null_escape {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ z : Matrix (Fin n) (Fin n) ℤ,
      integerQuadratic (integerPhaseHessian H) (fun p => z p.1 p.2)<0 ∧
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • integerPhaseCast z))) 0<0 ∧
      IsPairOrNullCertificate H z := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped Matrix.Norms.Elementwise
local instance (priority := 3000) cayleyTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩
noncomputable def realCayleyEntry (h s t : ℝ) : ℂ :=
  (h : ℂ)*(((1-(t*s/2)^2)/(1+(t*s/2)^2) : ℝ)+
    ((2*(t*s/2)/(1+(t*s/2)^2) : ℝ) : ℂ)*Complex.I)
def rationalCayleyRe {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i a =>
  (H i a : ℚ)*(1-(t*s i a/2)^2)/(1+(t*s i a/2)^2)
def rationalCayleyIm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i a =>
  (H i a : ℚ)*(2*(t*s i a/2))/(1+(t*s i a/2)^2)
def rationalGramRe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : ℚ :=
  ∑ a,(A i a*A j a+B i a*B j a)
def rationalGramIm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : ℚ :=
  ∑ a,(B i a*A j a-A i a*B j a)
def rationalGramEnergy {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ i,∑ j,((rationalGramRe A B i j-(if i=j then (n : ℚ) else 0))^2+(rationalGramIm A B i j)^2)
noncomputable def rationalComplexMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℂ := fun i a => (A i a : ℂ)+(B i a : ℂ)*Complex.I
noncomputable def complexGramEnergy {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i,∑ j,Complex.normSq ((F*F.conjTranspose) i j-(if i=j then (n : ℂ) else 0))
def rationalPhaseCast {n : ℕ} (s : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i a => (s i a : ℝ)
def rationalCayleyEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : ℚ :=
  rationalGramEnergy (rationalCayleyRe H s t) (rationalCayleyIm H s t)
def rationalBacktrackingIndex {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ)
    (h : ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0) : ℕ :=
  Nat.find h
def BacktrackingCertificate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (s : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Prop :=
  rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0 ∧
  (∀ j<k,rationalCayleyEnergy H s 0 ≤ rationalCayleyEnergy H s ((1/2 : ℚ)^j)) ∧
  (∀ i a,‖rationalComplexMatrix (rationalCayleyRe H s ((1/2 : ℚ)^k))
      (rationalCayleyIm H s ((1/2 : ℚ)^k)) i a‖=1) ∧
  complexGramEnergy (rationalComplexMatrix (rationalCayleyRe H s ((1/2 : ℚ)^k))
      (rationalCayleyIm H s ((1/2 : ℚ)^k)))<phaseEnergy H 0
theorem rational_cayley_backtracking {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (s : Matrix (Fin n) (Fin n) ℚ)
    (hs : deriv (deriv (fun t : ℝ => phaseEnergy H (t • rationalPhaseCast s))) 0<0) :
    ∃ h : ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0,
      BacktrackingCertificate H s (rationalBacktrackingIndex H s h) := by sorry
theorem nonhadamard_rational_backtracking {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hnot : ¬Matrix.IsHadamard H) :
    ∃ s : Matrix (Fin n) (Fin n) ℚ,
      deriv (deriv (fun t : ℝ => phaseEnergy H (t • rationalPhaseCast s))) 0<0 ∧
      ∃ h : ∃ k : ℕ,rationalCayleyEnergy H s ((1/2 : ℚ)^k)<rationalCayleyEnergy H s 0,
        BacktrackingCertificate H s (rationalBacktrackingIndex H s h) := by sorry
theorem realCayleyEntry_quotient (h s t : ℝ) :
    realCayleyEntry h s t = (h : ℂ)*
      ((1+((t*s/2 : ℝ) : ℂ)*Complex.I)/(1-((t*s/2 : ℝ) : ℂ)*Complex.I)) := by sorry
end PhaseGeometry
namespace PhaseGeometry
def castRealMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)
def rectangleBase8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1;
    1, -1, 1, -1, 1, -1, 1, -1;
    1, 1, -1, -1, 1, 1, -1, -1;
    1, -1, -1, 1, 1, -1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, -1, -1, -1, -1, 1, 1;
    1, -1, -1, 1, -1, 1, 1, -1]
def rectangleFlip8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 1, -1, 1, 1, 1, 1, 1;
    -1, -1, -1, -1, 1, -1, 1, -1;
    1, 1, -1, -1, 1, 1, -1, -1;
    1, -1, -1, 1, 1, -1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, -1, -1, -1, -1, 1, 1;
    1, -1, -1, 1, -1, 1, 1, -1]
def rectangleBase12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1;
    1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1;
    1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1;
    1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1;
    1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1;
    1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1;
    1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1;
    1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1;
    1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1]
def rectangleFlip12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1;
    1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1;
    1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1;
    1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1;
    1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1;
    1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1;
    1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1;
    1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1;
    1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1;
    1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1;
    1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1]
def changedRowSet {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0<Indexed.rowChanges H K i)
noncomputable def ExactFourRepairExample {n : ℕ} (H base : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Indexed.IsSign H ∧ Matrix.IsHadamard base ∧
  (castRealMatrix H*(castRealMatrix H).transpose-(n : ℝ) •
    (1 : Matrix (Fin n) (Fin n) ℝ)).rank=2 ∧
  (changedPositions H base).card=4 ∧
  ∀ K : Matrix (Fin n) (Fin n) ℤ,Matrix.IsHadamard K →
    4 ≤ (changedPositions H K).card ∧ 2 ≤ (changedRowSet H K).card ∧
      2 ≤ (changedRowSet H.transpose K.transpose).card
theorem rank_two_nonlocal_repair_examples :
    ExactFourRepairExample rectangleFlip8 rectangleBase8 ∧
    ExactFourRepairExample rectangleFlip12 rectangleBase12 ∧
    (castRealMatrix rectangleFlip12).det ≠ 0 := by sorry
end PhaseGeometry
namespace PhaseGeometry
def symmetricOuter {n : ℕ} (u w : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => u i*w j+w i*u j
def rectangleSwitch {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (u v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ := fun i a => H i a-2*u i*v a
def gramDefectInt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Indexed.rowGram H i j-(if i=j then (n : ℤ) else 0)
theorem symmetricOuter_energy {n : ℕ} (u w : Fin n → ℤ) :
    (∑ i,∑ j,(symmetricOuter u w i j)^2)=
      2*(∑ i,(u i)^2)*(∑ j,(w j)^2)+2*(∑ i,u i*w i)^2 := by sorry
theorem symmetricOuter_disjoint_rank_two {n : ℕ} (u w : Fin n → ℤ)
    (hdisjoint : ∀ i,u i*w i=0) (i j : Fin n) (hui : u i ≠ 0) (hwj : w j ≠ 0) :
    (castRealMatrix (symmetricOuter u w)).rank=2 := by sorry
theorem rectangular_flip_rank_energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) :
    (∀ i a,rectangleSwitch H u v i a=if i ∈ R ∧ a ∈ C then -H i a else H i a) ∧
    Indexed.IsSign (rectangleSwitch H u v) ∧ R.card*C.card ≤ n ∧
    (∑ i,∑ j,(gramDefectInt (rectangleSwitch H u v) i j)^2)=
      8*((R.card : ℤ)*(C.card : ℤ))*((n : ℤ)-(R.card : ℤ)*(C.card : ℤ)) ∧
    (0<R.card*C.card → R.card*C.card<n →
      (castRealMatrix (rectangleSwitch H u v)*(castRealMatrix (rectangleSwitch H u v)).transpose-
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).rank=2) ∧
    (R.card*C.card=n → Matrix.IsHadamard (rectangleSwitch H u v)) := by sorry
end PhaseGeometry
namespace PhaseGeometry
theorem symmetric_rank_two_disjoint_factorization {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j,E i j=E j i)
    (hd : ∀ i,E i i=0) (hrank : E.rank=2) :
    ∃ u v : Fin n → ℝ,u ≠ 0 ∧ v ≠ 0 ∧ (∀ k,u k*v k=0) ∧
      (∀ k l,E k l=u k*v l+v k*u l) ∧
      ∀ k l,E k l ≠ 0 ↔ (u k ≠ 0 ∧ v l ≠ 0) ∨ (v k ≠ 0 ∧ u l ≠ 0) := by sorry
end PhaseGeometry
namespace PhaseGeometry
def rankTwoHalfEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : ℤ := ∑ i,∑ j,if i<j then (gramDefectInt H i j)^2 else 0
theorem rank_two_gram_determinant_identity {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank=2) : H.det^2=(n : ℤ)^(n-2)*((n : ℤ)^2-rankTwoHalfEnergy H) := by sorry
theorem rank_two_gram_discrete_quantization {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank=2) : ∃ A : ℤ,1 ≤ A ∧ 2*A ≤ (n : ℤ) ∧ (∑ i,∑ j,(gramDefectInt H i j)^2)=8*A*((n : ℤ)-A) ∧ |H.det|=(n : ℤ)^((n-2)/2)*((n : ℤ)-2*A) ∧ rankTwoHalfEnergy H=4*A*((n : ℤ)-A) := by sorry
end PhaseGeometry
namespace PhaseGeometry
local instance (priority := 3000) rankTwoTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩
theorem complete_rank_two_quantization {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank=2) : ∃ A : ℤ,1 ≤ A ∧ 2*A ≤ (n : ℤ) ∧ (∑ i,∑ j,(gramDefectInt H i j)^2)=8*A*((n : ℤ)-A) ∧ |H.det|=(n : ℤ)^((n-2)/2)*((n : ℤ)-2*A) ∧ (let r := 2*Real.sqrt ((A : ℝ)*((n : ℝ)-(A : ℝ))); 0<r ∧ ∀ l : ℝ,l ≠ 0 → (Module.End.HasEigenvalue (castRealMatrix (gramDefectInt H)).mulVecLin l ↔ l=r ∨ l= -r)) ∧ 8*((n : ℤ)-1) ≤ ∑ i,∑ j,(gramDefectInt H i j)^2 := by sorry
theorem complete_rank_two_attainment {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Matrix.IsHadamard H) (a : ℕ) (ha : 1 ≤ a) (hhalf : 2*a ≤ n) : ∃ K : Matrix (Fin n) (Fin n) ℤ,∃ o : Fin n,∃ C : Finset (Fin n), C.card=a ∧ (∀ i j,K i j=if i=o ∧ j ∈ C then -H i j else H i j) ∧ Indexed.IsSign K ∧ (castRealMatrix (gramDefectInt K)).rank=2 ∧ (∑ i,∑ j,(gramDefectInt K i j)^2)=8*(a : ℤ)*((n : ℤ)-(a : ℤ)) ∧ (changedPositions K H).card=a ∧ |K.det|=(n : ℤ)^((n-2)/2)*((n : ℤ)-2*(a : ℤ)) ∧ (let r := 2*Real.sqrt ((a : ℝ)*((n : ℝ)-(a : ℝ))); 0<r ∧ ∀ l : ℝ,l ≠ 0 → (Module.End.HasEigenvalue (castRealMatrix (gramDefectInt K)).mulVecLin l ↔ l=r ∨ l= -r)) := by sorry
end PhaseGeometry
namespace PhaseGeometry
theorem one_entry_hadamard_neighbor_unique {n : ℕ} (hn : 4 ≤ n) (H : Matrix (Fin n) (Fin n) ℤ) (a b c d : Fin n) (hfirst : Matrix.IsHadamard (flipCell H a b)) (hsecond : Matrix.IsHadamard (flipCell H c d)) : (a,b)=(c,d) := by sorry
theorem real_completion_missing_row {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hsign : ∀ i j,H i j=1 ∨ H i j= -1) (o : Fin n) (horth : ∀ i,i ≠ o → ∀ j,j ≠ o → (∑ a,H i a*H j a)=(n : ℝ)*(if i=j then 1 else 0)) : ∃ K : Matrix (Fin n) (Fin n) ℝ,Matrix.IsHadamard K ∧ ∀ i,i ≠ o → ∀ j,K i j=H i j := by sorry
end PhaseGeometry
namespace PhaseGeometry
def checkIntegerHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Bool := (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (H i j=1 ∨ H i j= -1))) && (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (rowGram H i j=if i=j then (n : ℤ) else 0)))
def oneEntryRepairCandidates {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => checkIntegerHadamard (flipCell H p.1 p.2)=true)
theorem integer_completion_missing_row {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hsign : Indexed.IsSign H) (o : Fin n) (horth : ∀ i,i ≠ o → ∀ j,j ≠ o → rowGram H i j=if i=j then (n : ℤ) else 0) : ∃ K : Matrix (Fin n) (Fin n) ℤ,Matrix.IsHadamard K ∧ ∀ i,i ≠ o → ∀ j,K i j=H i j := by sorry
theorem energy_threshold_star_structure {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (he : gramEnergy H=8*((n : ℤ)-1)) : ∃ o : Fin n, (∀ i,i ≠ o → ∀ j,j ≠ o → rowGram H i j=if i=j then (n : ℤ) else 0) ∧ ∀ j,j ≠ o → (rowGram H o j)^2=4 := by sorry
theorem energy_only_one_entry_repair {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (he : gramEnergy H=8*((n : ℤ)-1)) : ∃! p : Fin n × Fin n,Matrix.IsHadamard (flipCell H p.1 p.2) := by sorry
theorem low_rank_threshold_exact_repair {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank ≤ 2) (henergy : gramEnergy H ≤ 8*((n : ℤ)-1)) : Matrix.IsHadamard H ∨ ∃! p : Fin n × Fin n,Matrix.IsHadamard (flipCell H p.1 p.2) := by sorry
theorem checkIntegerHadamard_correct {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (o : Fin n) : checkIntegerHadamard H=true ↔ Matrix.IsHadamard H := by sorry
theorem threshold_repair_candidates_singleton {n : ℕ} (hn : 4 ∣ n) (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H) (he : gramEnergy H=8*((n : ℤ)-1)) : (oneEntryRepairCandidates H).card=1 := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate
def IsFourthRoot (z : ℂ) : Prop := z=1 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I
theorem fourth_root_iff (z : ℂ) : IsFourthRoot z ↔ z^4=1 := by sorry
def pivotDephase {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (k l i j : Fin n) : ℂ := F i j*conj (F k j)*conj (F i l)*F k l
theorem pivotDephase_unit {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (k l i j : Fin n) : ‖pivotDephase F k l i j‖=1 := by sorry
theorem fourth_power_cross_ratio_criterion {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (k l : Fin n) : (∀ i j,IsFourthRoot (pivotDephase F k l i j)) ↔ ∀ i j,(F i j)^4*(F k l)^4=(F k j)^4*(F i l)^4 := by sorry
theorem unit_mul_conj {z : ℂ} (hz : ‖z‖=1) : z*conj z=1 := by sorry
theorem pivotDephase_gram {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (k l i r : Fin n) : (∑ j,pivotDephase F k l i j*conj (pivotDephase F k l r j))= conj (F i l)*F r l*(∑ j,F i j*conj (F r j)) := by sorry
theorem pivotDephase_hadamard_gram {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i r,(∑ j,F i j*conj (F r j))=if i=r then (n : ℂ) else 0) (k l i r : Fin n) : (∑ j,pivotDephase F k l i j*conj (pivotDephase F k l r j))= if i=r then (n : ℂ) else 0 := by sorry
def HasFourPhaseGauge {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : Prop := ∃ r c : Fin n → ℂ,(∀ i,‖r i‖=1) ∧ (∀ j,‖c j‖=1) ∧ ∀ i j,IsFourthRoot (r i*F i j*c j)
theorem four_phase_gauge_iff_cross_ratios {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (k l : Fin n) : HasFourPhaseGauge F ↔ ∀ i j,(F i j)^4*(F k l)^4=(F k j)^4*(F i l)^4 := by sorry
def complexRowGram {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) : ℂ := ∑ j,M i j*conj (M k j)
theorem gram_normSq_four_cycles {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) : Complex.normSq (complexRowGram M i k)= ∑ j,∑ l,(M i j*conj (M k j)*conj (M i l)*M k l).re := by sorry
theorem pivot_fourth_error {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (k l i j : Fin n) : Complex.normSq ((pivotDephase F k l i j)^4-1)= 2-2*((F i j)^4*conj ((F k j)^4)*conj ((F i l)^4)*(F k l)^4).re := by sorry
def pivotFourthError {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (k l : Fin n) : ℝ := ∑ i,∑ j,Complex.normSq ((pivotDephase F k l i j)^4-1)
def fourthGramDeficit {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : ℝ := (n : ℝ)^4-∑ i,∑ k,Complex.normSq (complexRowGram (fun a b => (F a b)^4) i k)
theorem sum_four_reorder {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) : (∑ k,∑ l,∑ i,∑ j,f i k j l)=∑ i,∑ k,∑ j,∑ l,f i k j l := by sorry
theorem pivot_fourth_error_sum {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : (∑ k,∑ l,pivotFourthError F k l)=2*fourthGramDeficit F := by sorry
theorem fourthGramDeficit_nonneg {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : 0 ≤ fourthGramDeficit F := by sorry
theorem exists_pivot_fourth_error_le {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : ∃ k l,pivotFourthError F k l ≤ 2*fourthGramDeficit F/(n : ℝ)^2 := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate
theorem unit_fourth_normSq_error {z : ℂ} (hz : ‖z‖=1) : Complex.normSq (z^4-1)=16*z.re^2*z.im^2 := by sorry
theorem root_one_rounding_bound {z : ℂ} (hz : ‖z‖=1) (hx : 0 ≤ z.re) (hsector : z.im^2 ≤ z.re^2) : Complex.normSq (z-1) ≤ Complex.normSq (z^4-1)/4 := by sorry
theorem root_rounding_bound_from_sector {z q : ℂ} (hz : ‖z‖=1) (hq : IsFourthRoot q) (hx : 0 ≤ (z*conj q).re) (hs : (z*conj q).im^2 ≤ (z*conj q).re^2) : Complex.normSq (z-q) ≤ Complex.normSq (z^4-1)/4 := by sorry
theorem exists_fourth_root_rounding_bound {z : ℂ} (hz : ‖z‖=1) : ∃ q : ℂ,IsFourthRoot q ∧ Complex.normSq (z-q) ≤ Complex.normSq (z^4-1)/4 := by sorry
theorem exists_matrix_fourth_root_rounding {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : ∃ Q : Matrix (Fin n) (Fin n) ℂ,(∀ i j,IsFourthRoot (Q i j)) ∧ (∑ i,∑ j,Complex.normSq (F i j-Q i j)) ≤ (∑ i,∑ j,Complex.normSq ((F i j)^4-1))/4 := by sorry
theorem exists_pivot_fourth_root_rounding {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : ∃ k l,∃ Q : Matrix (Fin n) (Fin n) ℂ,(∀ i j,IsFourthRoot (Q i j)) ∧ (∑ i,∑ j,Complex.normSq (pivotDephase F k l i j-Q i j)) ≤ fourthGramDeficit F/(2*(n : ℝ)^2) := by sorry
theorem fourth_root_unit {z : ℂ} (hz : IsFourthRoot z) : ‖z‖=1 := by sorry
theorem fourth_root_mul_conj {z w : ℂ} (hz : IsFourthRoot z) (hw : IsFourthRoot w) : IsFourthRoot (z*conj w) := by sorry
theorem fourth_root_gaussian {z : ℂ} (hz : IsFourthRoot z) : ∃ a b : ℤ,z=(a : ℂ)+(b : ℂ)*Complex.I ∧ Even (a+b-1) := by sorry
theorem fourth_root_sum_gaussian {n : ℕ} (v : Fin n → ℂ) (hv : ∀ j,IsFourthRoot (v j)) : ∃ a b : ℤ,(∑ j,v j)=(a : ℂ)+(b : ℂ)*Complex.I ∧ Even (a+b-(n : ℤ)) := by sorry
theorem fourth_root_sum_small_zero {n : ℕ} (v : Fin n → ℂ) (hv : ∀ j,IsFourthRoot (v j)) (hsmall : Complex.normSq (∑ j,v j)<1) : (∑ j,v j)=0 := by sorry
theorem fourth_root_sum_even_small_zero {n : ℕ} (hn : Even n) (v : Fin n → ℂ) (hv : ∀ j,IsFourthRoot (v j)) (hsmall : Complex.normSq (∑ j,v j)<2) : (∑ j,v j)=0 := by sorry
theorem fourth_root_gram_small_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : ∀ i j,IsFourthRoot (Q i j)) (i k : Fin n) (hsmall : Complex.normSq (complexRowGram Q i k)<1) : complexRowGram Q i k=0 := by sorry
theorem fourth_root_even_gram_small_zero {n : ℕ} (hn : Even n) (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : ∀ i j,IsFourthRoot (Q i j)) (i k : Fin n) (hsmall : Complex.normSq (complexRowGram Q i k)<2) : complexRowGram Q i k=0 := by sorry
def rowRoundingError {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ := ∑ j,Complex.normSq (Q i j-F i j)
theorem rounded_row_gram_bound {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j, ‖Q i j‖=1) (i k : Fin n) (horth : complexRowGram F i k=0) : Complex.normSq (complexRowGram Q i k) ≤ 2*(n : ℝ)*(rowRoundingError F Q i+rowRoundingError F Q k) := by sorry
def totalRoundingError {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i,rowRoundingError F Q i
theorem rounded_gram_global_bound {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j, ‖Q i j‖=1) (i k : Fin n) (hik : i ≠ k) (horth : complexRowGram F i k=0) : Complex.normSq (complexRowGram Q i k) ≤ 2*(n : ℝ)*totalRoundingError F Q := by sorry
def IsQuaternaryHadamard {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) : Prop := (∀ i j,IsFourthRoot (Q i j)) ∧ ∀ i k,complexRowGram Q i k=if i=k then (n : ℂ) else 0
theorem rounded_exact_of_error_small {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j,IsFourthRoot (Q i j)) (horth : ∀ i k,i ≠ k → complexRowGram F i k=0) (hsmall : 2*(n : ℝ)*totalRoundingError F Q<1) : IsQuaternaryHadamard Q := by sorry
theorem rounded_exact_of_even_error_small {n : ℕ} (hn : Even n) (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j,IsFourthRoot (Q i j)) (horth : ∀ i k,i ≠ k → complexRowGram F i k=0) (hsmall : 2*(n : ℝ)*totalRoundingError F Q<2) : IsQuaternaryHadamard Q := by sorry
theorem rounding_error_swap {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) : totalRoundingError F Q=∑ i,∑ j,Complex.normSq (F i j-Q i j) := by sorry
theorem finite_dephasing_rounding_certificate {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hD : fourthGramDeficit F<(n : ℝ)) : ∃ k l,∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q ∧ totalRoundingError (fun i j => pivotDephase F k l i j) Q ≤ fourthGramDeficit F/(2*(n : ℝ)^2) := by sorry
theorem finite_dephasing_even_rounding_certificate {n : ℕ} (hn : 0<n) (heven : Even n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hD : fourthGramDeficit F<2*(n : ℝ)) : ∃ k l,∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q ∧ totalRoundingError (fun i j => pivotDephase F k l i j) Q ≤ fourthGramDeficit F/(2*(n : ℝ)^2) := by sorry
theorem no_quaternary_deficit_lower {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hno : ¬ ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q) : (n : ℝ) ≤ fourthGramDeficit F := by sorry
theorem no_quaternary_even_deficit_lower {n : ℕ} (hn : 0<n) (heven : Even n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hno : ¬ ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q) : 2*(n : ℝ) ≤ fourthGramDeficit F := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate
theorem row_gram_difference_bound {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j, ‖Q i j‖=1) (i k : Fin n) : Complex.normSq (complexRowGram Q i k-complexRowGram F i k) ≤ 2*(n : ℝ)*(rowRoundingError F Q i+rowRoundingError F Q k) := by sorry
theorem gram_difference_global_bound {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j, ‖Q i j‖=1) (i k : Fin n) (hik : i ≠ k) : Complex.normSq (complexRowGram Q i k-complexRowGram F i k) ≤ 2*(n : ℝ)*totalRoundingError F Q := by sorry
theorem rounded_gram_norm_approximation {n : ℕ} (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j, ‖Q i j‖=1) (i k : Fin n) (hik : i ≠ k) : ‖complexRowGram Q i k‖ ≤ ‖complexRowGram F i k‖+ Real.sqrt (2*(n : ℝ)*totalRoundingError F Q) := by sorry
theorem two_objective_rounding_certificate {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (beta : ℝ) (hbeta : ∀ i k,i ≠ k → ‖complexRowGram F i k‖ ≤ beta) (hboundary : beta+Real.sqrt (fourthGramDeficit F/(n : ℝ))< if Even n then Real.sqrt 2 else 1) : ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate Matrix
theorem complex_sum_mul_norm_sq_le {n : ℕ} (a b : Fin n → ℂ) : ‖∑ j,a j*b j‖^2 ≤ (∑ j,‖a j‖^2)*(∑ j,‖b j‖^2) := by sorry
theorem euclidean_matrix_apply_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A x).ofLp i=∑ j,A i j*x.ofLp j := by sorry
noncomputable def euclideanOperatorNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A‖
def matrixFrobeniusSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i,∑ j,Complex.normSq (A i j)
theorem euclidean_matrix_apply_sq_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A x‖^2 ≤ matrixFrobeniusSq A*‖x‖^2 := by sorry
theorem euclideanOperatorNorm_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : euclideanOperatorNorm A ≤ Real.sqrt (matrixFrobeniusSq A) := by sorry
theorem euclideanOperatorNorm_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : euclideanOperatorNorm (A*Aᴴ)=(euclideanOperatorNorm A)^2 := by sorry
def fourthPowerMatrix {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => (F i j)^4
noncomputable def rhoFourth {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : ℝ := euclideanOperatorNorm (fourthPowerMatrix F)/(n : ℝ)
theorem fourthGramDeficit_eq_matrix {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : fourthGramDeficit F=(n : ℝ)^4-matrixFrobeniusSq (fourthPowerMatrix F*(fourthPowerMatrix F)ᴴ) := by sorry
theorem fourthGramDeficit_operator_bound {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : fourthGramDeficit F ≤ (n : ℝ)^4-(euclideanOperatorNorm (fourthPowerMatrix F))^4 := by sorry
theorem fourthGramDeficit_rho_bound {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) : fourthGramDeficit F ≤ (n : ℝ)^4*(1-rhoFourth F^4) := by sorry
theorem deficit_lt_of_rho_threshold {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hs : 1-rhoFourth F^4<c/(n : ℝ)^3) : fourthGramDeficit F<c*(n : ℝ) := by sorry
theorem rho_finite_rounding_certificate {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hs : 1-rhoFourth F^4<1/(n : ℝ)^3) : ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q := by sorry
theorem rho_even_finite_rounding_certificate {n : ℕ} (hn : 0<n) (heven : Even n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hs : 1-rhoFourth F^4<2/(n : ℝ)^3) : ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q := by sorry
theorem no_quaternary_rho_separation {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hno : ¬ ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q) : 1/(n : ℝ)^3 ≤ 1-rhoFourth F^4 := by sorry
theorem no_quaternary_even_rho_separation {n : ℕ} (hn : 0<n) (heven : Even n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hno : ¬ ∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q) : 2/(n : ℝ)^3 ≤ 1-rhoFourth F^4 := by sorry
def IsNearestFourthRoot (z q : ℂ) : Prop := IsFourthRoot q ∧ ∀ r : ℂ,IsFourthRoot r → Complex.normSq (z-q) ≤ Complex.normSq (z-r)
theorem exists_nearest_fourth_root_bound {z : ℂ} (hz : ‖z‖=1) : ∃ q : ℂ,IsNearestFourthRoot z q ∧ Complex.normSq (z-q) ≤ Complex.normSq (z^4-1)/4 := by sorry
theorem exists_nearest_matrix_rounding {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : ∃ Q : Matrix (Fin n) (Fin n) ℂ,(∀ i j,IsNearestFourthRoot (F i j) (Q i j)) ∧ totalRoundingError F Q ≤ (∑ i,∑ j,Complex.normSq ((F i j)^4-1))/4 := by sorry
theorem finite_dephasing_nearest_rounding_certificate {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hD : fourthGramDeficit F<(if Even n then 2*(n : ℝ) else (n : ℝ))) : ∃ k l,∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q ∧ (∀ i j,IsNearestFourthRoot (pivotDephase F k l i j) (Q i j)) ∧ totalRoundingError (fun i j => pivotDephase F k l i j) Q ≤ fourthGramDeficit F/(2*(n : ℝ)^2) := by sorry
theorem rho_nearest_rounding_certificate {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) (hs : 1-rhoFourth F^4<(if Even n then 2 else 1)/(n : ℝ)^3) : ∃ k l,∃ Q : Matrix (Fin n) (Fin n) ℂ,IsQuaternaryHadamard Q ∧ ∀ i j,IsNearestFourthRoot (pivotDephase F k l i j) (Q i j) := by sorry
theorem pivot_search_card (n : ℕ) : Fintype.card (Fin n × Fin n)=n^2 := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate Matrix
theorem unit_fourth_power_lipschitz {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) : ‖z^4-w^4‖ ≤ 4*‖z-w‖ := by sorry
theorem fourth_root_power_error_bound {z q : ℂ} (hz : ‖z‖=1) (hq : IsFourthRoot q) : Complex.normSq (z^4-1) ≤ 16*Complex.normSq (z-q) := by sorry
theorem rhoFourth_le_one {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : rhoFourth F ≤ 1 := by sorry
theorem matrix_sum_norm_le_operator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ‖∑ i,∑ j,A i j‖ ≤ (n : ℝ)*euclideanOperatorNorm A := by sorry
theorem unit_matrix_error_identity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : ∀ i j, ‖M i j‖=1) : (∑ i,∑ j,Complex.normSq (M i j-1))=2*(n : ℝ)^2-2*(∑ i,∑ j,M i j).re := by sorry
theorem fourth_power_error_operator_lower {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : 2*(n : ℝ)^2-2*(n : ℝ)*euclideanOperatorNorm (fourthPowerMatrix F) ≤ ∑ i,∑ j,Complex.normSq ((F i j)^4-1) := by sorry
theorem quaternary_distance_lower_bound {n : ℕ} (hn : 0<n) (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j,IsFourthRoot (Q i j)) : (1-rhoFourth F)/8 ≤ totalRoundingError F Q/(n : ℝ)^2 := by sorry
def phaseTransform {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => r i*F i j*c j
theorem phase_diagonal_unitary {n : ℕ} (r : Fin n → ℂ) (hr : ∀ i,‖r i‖=1) : Matrix.diagonal r ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by sorry
theorem euclideanOperatorNorm_phase_transform {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n → ℂ) (hr : ∀ i,‖r i‖=1) (hc : ∀ j,‖c j‖=1) : euclideanOperatorNorm (phaseTransform F r c)=euclideanOperatorNorm F := by sorry
theorem rhoFourth_phase_invariant {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n → ℂ) (hr : ∀ i,‖r i‖=1) (hc : ∀ j,‖c j‖=1) : rhoFourth (phaseTransform F r c)=rhoFourth F := by sorry
def permuteMatrix {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (s t : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ := fun i j => F (s i) (t j)
theorem permutation_matrix_unitary {n : ℕ} (s : Equiv.Perm (Fin n)) : s.permMatrix ℂ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by sorry
theorem euclideanOperatorNorm_permute {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (s t : Equiv.Perm (Fin n)) : euclideanOperatorNorm (permuteMatrix F s t)=euclideanOperatorNorm F := by sorry
theorem rhoFourth_permutation_invariant {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (s t : Equiv.Perm (Fin n)) : rhoFourth (permuteMatrix F s t)=rhoFourth F := by sorry
theorem equivalent_quaternary_distance_lower {n : ℕ} (hn : 0<n) (F Q : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (hQ : ∀ i j,IsFourthRoot (Q i j)) (s t : Equiv.Perm (Fin n)) (r c : Fin n → ℂ) (hr : ∀ i,‖r i‖=1) (hc : ∀ j,‖c j‖=1) : (1-rhoFourth F)/8 ≤ totalRoundingError (phaseTransform (permuteMatrix F s t) r c) Q/(n : ℝ)^2 := by sorry
theorem ones_euclideanOperatorNorm {n : ℕ} (hn : 0<n) : euclideanOperatorNorm (fun _ _ : Fin n => (1 : ℂ))=(n : ℝ) := by sorry
theorem rhoFourth_one_iff_four_phase_gauge {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) : rhoFourth F=1 ↔ HasFourPhaseGauge F := by sorry
theorem rhoFourth_one_iff_quaternary_phase_equivalent {n : ℕ} (hn : 0<n) (F : Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i j, ‖F i j‖=1) (horth : ∀ i k,complexRowGram F i k=if i=k then (n : ℂ) else 0) : rhoFourth F=1 ↔ ∃ r c : Fin n → ℂ,(∀ i,‖r i‖=1) ∧ (∀ j,‖c j‖=1) ∧ IsQuaternaryHadamard (phaseTransform F r c) := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate Matrix
noncomputable def characterMatrix {n : ℕ} [NeZero n] (a : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ := fun i j => ZMod.stdAddChar (a*i*j)
theorem standard_character_sum {n : ℕ} [NeZero n] (t : ZMod n) : (∑ j : ZMod n,ZMod.stdAddChar (t*j))=if t=0 then (n : ℂ) else 0 := by sorry
theorem characterMatrix_unit {n : ℕ} [NeZero n] (a i j : ZMod n) : ‖characterMatrix a i j‖=1 := by sorry
theorem characterMatrix_gram {n : ℕ} [NeZero n] (a i k : ZMod n) : (∑ j,characterMatrix a i j*conj (characterMatrix a k j))= if a*(i-k)=0 then (n : ℂ) else 0 := by sorry
theorem fourier_fourth_power {n : ℕ} [NeZero n] (i j : ZMod n) : (characterMatrix (1 : ZMod n) i j)^4=characterMatrix (4 : ZMod n) i j := by sorry
theorem fourier_character_gram_matrix {n : ℕ} [NeZero n] : characterMatrix (1 : ZMod n)*(characterMatrix (1 : ZMod n))ᴴ=(n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by sorry
theorem fourier_character_rows_independent {n : ℕ} [NeZero n] : LinearIndependent ℂ (characterMatrix (1 : ZMod n)).row := by sorry
theorem characterMatrix_rank_image {n : ℕ} [NeZero n] (a : ZMod n) : (characterMatrix a).rank=(Finset.univ.image (fun i : ZMod n => a*i)).card := by sorry
theorem zmod_mul_image_card {n : ℕ} [NeZero n] (a : ZMod n) : (Finset.univ.image (fun i : ZMod n => a*i)).card=addOrderOf a := by sorry
theorem powered_fourier_character_rank {n : ℕ} [NeZero n] (b : ℕ) : (characterMatrix (b : ZMod n)).rank=n/Nat.gcd n b := by sorry
theorem fourth_fourier_character_rank {n : ℕ} [NeZero n] : Matrix.rank (fun i j : ZMod n => (characterMatrix (1 : ZMod n) i j)^4 : Matrix (ZMod n) (ZMod n) ℂ)= n/Nat.gcd n 4 := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate Matrix
noncomputable def finCharacterMatrix {n : ℕ} [NeZero n] (a : ZMod n) : Matrix (Fin n) (Fin n) ℂ := fun i j => characterMatrix a (ZMod.finEquiv n i) (ZMod.finEquiv n j)
theorem powered_fourier_operator_sq {n : ℕ} [NeZero n] (b : ℕ) : euclideanOperatorNorm (finCharacterMatrix (b : ZMod n))^2=(n : ℝ)*(Nat.gcd n b : ℝ) := by sorry
theorem powered_fourier_operator_norm {n : ℕ} [NeZero n] (b : ℕ) : euclideanOperatorNorm (finCharacterMatrix (b : ZMod n))=Real.sqrt ((n : ℝ)*(Nat.gcd n b : ℝ)) := by sorry
theorem fourier_rhoFourth {n : ℕ} [NeZero n] : rhoFourth (finCharacterMatrix (1 : ZMod n))=Real.sqrt ((Nat.gcd n 4 : ℝ)/(n : ℝ)) := by sorry
theorem fin_character_unit {n : ℕ} [NeZero n] (a : ZMod n) (i j : Fin n) : ‖finCharacterMatrix a i j‖=1 := by sorry
theorem fin_fourier_hadamard_gram {n : ℕ} [NeZero n] (i k : Fin n) : complexRowGram (finCharacterMatrix (1 : ZMod n)) i k=if i=k then (n : ℂ) else 0 := by sorry
theorem fin_powered_fourier_rank {n : ℕ} [NeZero n] (b : ℕ) : (finCharacterMatrix (b : ZMod n)).rank=n/Nat.gcd n b := by sorry
theorem fourier_phase_accessible_iff_dvd_four {n : ℕ} [NeZero n] : HasFourPhaseGauge (finCharacterMatrix (1 : ZMod n)) ↔ n ∣ 4 := by sorry
theorem fourier_rhoFourth_orbit {n : ℕ} [NeZero n] (s t : Equiv.Perm (Fin n)) (r c : Fin n → ℂ) (hr : ∀ i,‖r i‖=1) (hc : ∀ j,‖c j‖=1) : rhoFourth (phaseTransform (permuteMatrix (finCharacterMatrix (1 : ZMod n)) s t) r c)= Real.sqrt ((Nat.gcd n 4 : ℝ)/(n : ℝ)) := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate Matrix
def blockCoordinates (r m : ℕ) : Fin (r*m) ≃ Fin r × Fin m := finProdFinEquiv.symm
noncomputable def ditaMatrix {r m : ℕ} [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) : Matrix (Fin (r*m)) (Fin (r*m)) ℂ := fun s t => A (blockCoordinates r m s).1 (blockCoordinates r m t).1* u (blockCoordinates r m t).1 (blockCoordinates r m s).2* finCharacterMatrix (1 : ZMod m) (blockCoordinates r m s).2 (blockCoordinates r m t).2
theorem dita_unit {r m : ℕ} [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) (hA : ∀ a b,‖A a b‖=1) (hu : ∀ b i,‖u b i‖=1) (s t : Fin (r*m)) : ‖ditaMatrix A u s t‖=1 := by sorry
theorem dita_hadamard_gram {r m : ℕ} [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) (hu : ∀ b i,‖u b i‖=1) (horth : ∀ a b,complexRowGram A a b=if a=b then (r : ℂ) else 0) (s t : Fin (r*m)) : complexRowGram (ditaMatrix A u) s t=if s=t then ((r*m : ℕ) : ℂ) else 0 := by sorry
theorem dita_fourth_operator_sq_bound {r m : ℕ} [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) (hA : ∀ a b,‖A a b‖=1) (hu : ∀ b i,‖u b i‖=1) : euclideanOperatorNorm (fourthPowerMatrix (ditaMatrix A u))^2 ≤ (r : ℝ)^2*(m : ℝ)*(Nat.gcd m 4 : ℝ) := by sorry
theorem dita_rhoFourth_bound {r m : ℕ} (hr : 0<r) [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) (hA : ∀ a b,‖A a b‖=1) (hu : ∀ b i,‖u b i‖=1) : rhoFourth (ditaMatrix A u) ≤ Real.sqrt ((Nat.gcd m 4 : ℝ)/(m : ℝ)) := by sorry
theorem dita_equivalent_distance_bound {r m : ℕ} (hr : 0<r) [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) (hA : ∀ a b,‖A a b‖=1) (hu : ∀ b i,‖u b i‖=1) (Q : Matrix (Fin (r*m)) (Fin (r*m)) ℂ) (hQ : ∀ i j,IsFourthRoot (Q i j)) (s t : Equiv.Perm (Fin (r*m))) (v w : Fin (r*m) → ℂ) (hv : ∀ i,‖v i‖=1) (hw : ∀ j,‖w j‖=1) : (1-Real.sqrt ((Nat.gcd m 4 : ℝ)/(m : ℝ)))/8 ≤ totalRoundingError (phaseTransform (permuteMatrix (ditaMatrix A u) s t) v w) Q/((r*m : ℕ) : ℝ)^2 := by sorry
theorem dita_not_four_phase_accessible {r m : ℕ} (hr : 0<r) [NeZero m] (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → Fin m → ℂ) (hA : ∀ a b,‖A a b‖=1) (hu : ∀ b i,‖u b i‖=1) (hdiv : ¬ m ∣ 4) : ¬ HasFourPhaseGauge (ditaMatrix A u) := by sorry
end PhaseGeometry
namespace PhaseGeometry
open scoped ComplexConjugate Matrix
def signPermutationMatrix {ι : Type*} [DecidableEq ι] (s : Equiv.Perm ι) (e : ι → ℝ) : Matrix ι ι ℝ := fun i j => if j=s i then e i else 0
def IsSignedPermutation {ι : Type*} [DecidableEq ι] (J : Matrix ι ι ℝ) : Prop := ∃ s : Equiv.Perm ι,∃ e : ι → ℝ,(∀ i,e i=1 ∨ e i= -1) ∧ J=signPermutationMatrix s e
def complexRealification {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks (fun i j => (Z i j).re) (fun i j => -(Z i j).im) (fun i j => (Z i j).im) (fun i j => (Z i j).re)
def IsQuaternaryRealificationEquivalent {m : ℕ} (H : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) : Prop := ∃ P Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,IsSignedPermutation P ∧ IsSignedPermutation Q ∧ ∃ fr fc : (Fin m ⊕ Fin m) ≃ Fin (2*m),∃ B : Matrix (Fin m) (Fin m) ℂ, IsQuaternaryHadamard B ∧ (P*H*Q).submatrix fr fc=complexRealification ((1+Complex.I) • B)
theorem signed_intertwining_quaternary_forward {m : ℕ} (H Jr Jc : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (hH : Matrix.IsHadamard H) (hJr : IsSignedPermutation Jr) (hJc : IsSignedPermutation Jc) (hrsq : Jr*Jr= -1) (hcsq : Jc*Jc= -1) (hinter : H*Jc=Jr*H) : ∃ fr fc : (Fin m ⊕ Fin m) ≃ Fin (2*m),∃ B : Matrix (Fin m) (Fin m) ℂ, IsQuaternaryHadamard B ∧ H.submatrix fr fc=complexRealification ((1+Complex.I) • B) := by sorry
theorem signed_complex_structure_criterion {m : ℕ} (H : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (hH : Matrix.IsHadamard H) : IsQuaternaryRealificationEquivalent H ↔ ∃ Jr Jc : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,IsSignedPermutation Jr ∧ IsSignedPermutation Jc ∧ Jr*Jr= -1 ∧ Jc*Jc= -1 ∧ H*Jc=Jr*H := by sorry
end PhaseGeometry
