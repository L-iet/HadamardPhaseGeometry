module

public import PhaseGeometry.OrderFour

/-! # An explicit four-stage repair and its exact expanded entry count -/

@[expose] public section
namespace PhaseGeometry.Indexed
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

def repairBase : Fin 5 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![trap8, fromMasks ![84,44,30,2,133,73,111,51],
    fromMasks ![84,44,31,2,133,73,111,51],
    fromMasks ![84,44,31,2,133,73,103,51], repaired8]

def repairRow : Fin 4 → Fin 8 := ![3,2,6,7]

def repairEnergy : Fin 5 → ℤ := ![152,120,96,56,0]

set_option maxRecDepth 100000 in
theorem repairBase_certificate :
    (∀ k, gramEnergy (repairBase k) = repairEnergy k) ∧
    (∀ (k : Fin 4) (i j : Fin 8), repairBase k.succ i j =
      Function.update (repairBase k.castSucc)
        (repairRow k) ((repairBase k.succ) (repairRow k)) i j) ∧
    (∀ k : Fin 4, repairEnergy k.succ < repairEnergy k.castSucc) ∧
    (PhaseGeometry.changedPositions trap8 repaired8).card = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> decide
  · intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  · intro k; fin_cases k <;> decide
  · decide

theorem repairBase_row_update (k : Fin 4) :
    repairBase k.succ = Function.update (repairBase k.castSucc)
      (repairRow k) ((repairBase k.succ) (repairRow k)) := by
  funext i j
  exact repairBase_certificate.2.1 k i j

theorem repairBase_isSign (k : Fin 5) : IsSign (repairBase k) := by
  have h : ∀ masks : Fin 8 → ℕ, IsSign (fromMasks masks) := by
    intro masks i j
    unfold fromMasks
    split_ifs <;> simp
  fin_cases k <;> apply h

def repairBlock {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (k : Fin 5) :
    Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ := repairBase k ⊗ₖ B

theorem repairBlock_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 5) :
    gramEnergy (repairBlock B k) = (m : ℤ) ^ 3 * repairEnergy k := by
  unfold repairBlock
  rw [hadamard_tensor_energy _ _ hB, repairBase_certificate.1]
  simp

theorem repairBlock_strict {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) (k : Fin 4) :
    gramEnergy (repairBlock B k.succ) < gramEnergy (repairBlock B k.castSucc) := by
  rw [repairBlock_energy B hB, repairBlock_energy B hB]
  apply mul_lt_mul_of_pos_left (repairBase_certificate.2.2.1 k)
  positivity

theorem repairBlock_row_update {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin 4) (ir jq : Fin 8 × Fin m) :
    repairBlock B k.succ ir jq = if ir.1 = repairRow k then
      repairBase k.succ (repairRow k) jq.1 * B ir.2 jq.2
      else repairBlock B k.castSucc ir jq := by
  change repairBase k.succ ir.1 jq.1 * B ir.2 jq.2 = _
  have hp := congrArg (fun A => A ir.1 jq.1) (repairBase_row_update k)
  by_cases h : ir.1 = repairRow k
  · rw [ite_eq_left h]
    simp only [h]
  · rw [ite_eq_right h]
    have he : repairBase k.succ ir.1 jq.1 = repairBase k.castSucc ir.1 jq.1 := by
      simpa only [Function.update_of_ne h] using hp
    exact congrArg (fun x => x * B ir.2 jq.2) he

theorem repairBlock_endpoint {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) : Matrix.IsHadamard (repairBlock B (Fin.last 4)) := by
  exact repaired8_hadamard.kronecker hB

theorem tensor_changed_count {N m : ℕ}
    (A C : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ p q, B p q ≠ 0) :
    (PhaseGeometry.changedPositions (A ⊗ₖ B) (C ⊗ₖ B)).card =
      (PhaseGeometry.changedPositions A C).card * m ^ 2 := by
  have hneq : ∀ i j p q, A i j * B p q ≠ C i j * B p q ↔ A i j ≠ C i j := by
    intro i j p q
    exact not_congr (mul_left_inj' (hB p q))
  simp only [PhaseGeometry.changedPositions, Finset.card_filter,
    Fintype.sum_prod_type, Matrix.kronecker_apply, hneq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  ring

theorem repairBlock_changed_count {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    (PhaseGeometry.changedPositions (repairBlock B 0) (repairBlock B (Fin.last 4))).card =
      7 * m ^ 2 := by
  have hn : ∀ p q, B p q ≠ 0 := by
    intro p q
    rcases hadamard_isSign B hB p q with h | h <;> simp [h]
  change (PhaseGeometry.changedPositions (trap8 ⊗ₖ B) (repaired8 ⊗ₖ B)).card = _
  rw [tensor_changed_count _ _ _ hn, repairBase_certificate.2.2.2]

def repairLayers {m : ℕ} (k : Fin 4) (s : Fin (m + 1)) :
    Fin m → Matrix (Fin 8) (Fin 8) ℤ :=
  fun p => if p.val < s.val then repairBase k.succ else repairBase k.castSucc

def repairRowPath {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin 4) (s : Fin (m + 1)) :
    Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ :=
  PhaseGeometry.layeredMatrix (repairLayers k s) B

theorem repairRowPath_isSign {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 4) (s : Fin (m + 1)) :
    IsSign (repairRowPath B k s) := by
  have hA : ∀ p : Fin m, PhaseGeometry.IsSign (repairLayers k s p) := by
    intro p
    unfold repairLayers
    split_ifs <;> exact repairBase_isSign _
  exact fun i j => PhaseGeometry.layered_entry_isSign _ B hA (hadamard_isSign B hB) i j

theorem repairRowPath_endpoints {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (k : Fin 4) :
    repairRowPath B k 0 = repairBlock B k.castSucc ∧
    repairRowPath B k (Fin.last m) = repairBlock B k.succ := by
  constructor <;> funext ir jq
  · simp [repairRowPath, PhaseGeometry.layeredMatrix, repairLayers, repairBlock]
  · have hp : ir.2.val < m := ir.2.isLt
    simp [repairRowPath, PhaseGeometry.layeredMatrix, repairLayers, repairBlock, hp]

theorem repairLayers_successor {m : ℕ} (k : Fin 4) (s : Fin m) :
    repairLayers k s.succ = Function.update (repairLayers k s.castSucc) s
      (repairBase k.succ) := by
  funext p
  by_cases hp : p = s
  · subst p
    simp [repairLayers]
  · rw [Function.update_of_ne hp]
    have hval : p.val ≠ s.val := by intro h; exact hp (Fin.ext h)
    have heq : (p.val < s.succ.val) ↔ (p.val < s.castSucc.val) := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [repairLayers, heq]

theorem repairRowPath_one_row {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin 4) (s : Fin m) :
    repairRowPath B k s.succ = Function.update (repairRowPath B k s.castSucc)
      (repairRow k, s) (fun jq => repairBase k.succ (repairRow k) jq.1 * B s jq.2) := by
  have hs : repairLayers k s.castSucc s = repairBase k.castSucc := by simp [repairLayers]
  have hupdate : Function.update (repairLayers k s.castSucc) s (repairBase k.succ) =
      Function.update (repairLayers k s.castSucc) s
        (Function.update (repairLayers k s.castSucc s) (repairRow k)
          (repairBase k.succ (repairRow k))) := by
    rw [hs, ← repairBase_row_update]
  unfold repairRowPath
  rw [repairLayers_successor, hupdate]
  exact PhaseGeometry.layered_row_replacement _ B s (repairRow k) _

theorem repairRowPath_cost {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 4) (s : Fin m) :
    gramEnergy (repairRowPath B k s.succ) - gramEnergy (repairRowPath B k s.castSucc) =
      (m : ℤ) ^ 2 * (repairEnergy k.succ - repairEnergy k.castSucc) := by
  have hb : ∀ p q, PhaseGeometry.rowGram B p q = if p = q then (m : ℤ) else 0 := by
    intro p q
    simpa only [Fintype.card_fin, rowGram, PhaseGeometry.rowGram] using hadamard_rowGram B hB p q
  have hs : repairLayers k s.castSucc s = repairBase k.castSucc := by simp [repairLayers]
  change PhaseGeometry.energyOn (PhaseGeometry.layeredMatrix (repairLayers k s.succ) B) -
    PhaseGeometry.energyOn (PhaseGeometry.layeredMatrix (repairLayers k s.castSucc) B) = _
  rw [repairLayers_successor, PhaseGeometry.layer_update_energy_change _ _ hb, hs]
  change (m : ℤ) ^ 2 * (gramEnergy (repairBase k.succ) - gramEnergy (repairBase k.castSucc)) = _
  rw [repairBase_certificate.1, repairBase_certificate.1]

theorem repairRowPath_strict {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (k : Fin 4) (s : Fin m) :
    gramEnergy (repairRowPath B k s.succ) < gramEnergy (repairRowPath B k s.castSucc) := by
  have hm : 0 < m := Nat.zero_lt_of_lt s.isLt
  have hc := repairRowPath_cost B hB k s
  have hn : (m : ℤ) ^ 2 * (repairEnergy k.succ - repairEnergy k.castSucc) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (repairBase_certificate.2.2.1 k))
  omega

theorem repairRowPath_step_count (m : ℕ) : Fintype.card (Fin 4 × Fin m) = 4 * m := by simp

theorem repairRowPath_join {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (k : Fin 3) :
    repairRowPath B k.castSucc (Fin.last m) = repairRowPath B k.succ 0 := by
  rw [(repairRowPath_endpoints B k.castSucc).2, (repairRowPath_endpoints B k.succ).1]
  rfl

theorem repairRowPath_start {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    repairRowPath B 0 0 = tensorTrap B := by
  rw [(repairRowPath_endpoints B 0).1]
  rfl

theorem repairRowPath_finish {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) :
    Matrix.IsHadamard (repairRowPath B (Fin.last 3) (Fin.last m)) := by
  rw [(repairRowPath_endpoints B (Fin.last 3)).2]
  exact repairBlock_endpoint B hB

end PhaseGeometry.Indexed
