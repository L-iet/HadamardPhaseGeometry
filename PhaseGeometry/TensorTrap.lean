module

public import PhaseGeometry.TensorGeometry

/-! # Tensor lifts of the explicit order-eight trap -/

@[expose] public section
namespace PhaseGeometry.Indexed
open scoped Kronecker

def tensorTrap {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ := trap8 ⊗ₖ B

theorem gramEnergy_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    gramEnergy A = PhaseGeometry.gramEnergy A := by
  simp [gramEnergy, PhaseGeometry.gramEnergy, rowGram, PhaseGeometry.rowGram]

theorem tensorTrap_isSign {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) : IsSign (tensorTrap B) :=
  kronecker_isSign _ _ PhaseGeometry.trap8_isSign (hadamard_isSign B hB)

theorem tensorTrap_energy {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) : gramEnergy (tensorTrap B) = 152 * (m : ℤ) ^ 3 := by
  unfold tensorTrap
  rw [hadamard_tensor_energy _ _ hB, gramEnergy_fin, PhaseGeometry.trap8_energy]
  simp
  ring

theorem base_single_cost (a b : Fin 8) :
    gramEnergy (flipCell trap8 a b) - gramEnergy trap8 = trapCostTable a b := by
  change PhaseGeometry.gramEnergy (PhaseGeometry.flipCell trap8 a b) -
    PhaseGeometry.gramEnergy trap8 = trapCostTable a b
  exact PhaseGeometry.trap8_single_cost a b

theorem tensorTrap_single_cost {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : Matrix.IsHadamard B) (a b : Fin 8) (r t : Fin m) :
    gramEnergy (flipCell (tensorTrap B) (a, r) (b, t)) - gramEnergy (tensorTrap B) =
      (m : ℤ) * trapCostTable a b + 8 * ((m : ℤ) - 1) := by
  have h := single_flip_energy_change (tensorTrap_isSign B hB) (a, r) (b, t)
  have hcost := PhaseGeometry.trap8_cubic_cost_table a b
  change 8 * (2 * 8 - 1 - trap8 a b * cubicEntry trap8 a b) = trapCostTable a b at hcost
  have hsquare := sign_square (hadamard_isSign B hB r t)
  have hprod : tensorTrap B (a, r) (b, t) * cubicEntry (tensorTrap B) (a, r) (b, t) =
      (m : ℤ) * (trap8 a b * cubicEntry trap8 a b) := by
    unfold tensorTrap
    rw [Matrix.kronecker_apply, cubicEntry_kronecker, hadamard_cubicEntry B hB]
    simp only [Fintype.card_fin]
    have heq : (trap8 a b * B r t) * (cubicEntry trap8 a b * ((m : ℤ) * B r t)) =
        (m : ℤ) * (trap8 a b * cubicEntry trap8 a b) * (B r t) ^ 2 := by ring
    rw [heq, hsquare, mul_one]
  rw [hprod] at h
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  nlinarith

theorem tensorTrap_minimum_single_cost {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    (∀ a b : Fin 8 × Fin m, 16 * (m : ℤ) - 8 ≤
      gramEnergy (flipCell (tensorTrap B) a b) - gramEnergy (tensorTrap B)) ∧
    ∃ a b : Fin 8 × Fin m, gramEnergy (flipCell (tensorTrap B) a b) -
      gramEnergy (tensorTrap B) = 16 * (m : ℤ) - 8 := by
  constructor
  · rintro ⟨a, r⟩ ⟨b, t⟩
    rw [tensorTrap_single_cost B hB]
    have hbase := trap8_cost_at_least_eight a b
    have hmR : (0 : ℤ) ≤ m := by positivity
    nlinarith
  · let r : Fin m := ⟨0, by omega⟩
    refine ⟨(0, r), (0, r), ?_⟩
    rw [tensorTrap_single_cost B hB]
    have hbase : trapCostTable 0 0 = 8 := rfl
    rw [hbase]
    ring

theorem tensorTrap_same_fiber_row {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B)
    (a b d : Fin 8) (hd : d ≠ b) (r t : Fin m) :
    gramEnergy (flipCell (flipCell (tensorTrap B) (a, r) (b, t)) (a, r) (d, t)) -
        gramEnergy (tensorTrap B) =
      (m : ℤ) * (gramEnergy (flipCell (flipCell trap8 a b) a d) - gramEnergy trap8) +
        32 * ((m : ℤ) - 1) := by
  have hdistinct : (d, t) ≠ (b, t) := by intro h; exact hd (congrArg Prod.fst h)
  rw [two_flip_same_row (tensorTrap_isSign B hB) _ _ _ hdistinct,
    tensorTrap_single_cost B hB, tensorTrap_single_cost B hB,
    two_flip_same_row PhaseGeometry.trap8_isSign a b d hd,
    base_single_cost, base_single_cost]
  have hsquare := sign_square (hadamard_isSign B hB r t)
  have hinter : tensorTrap B (a, r) (b, t) * tensorTrap B (a, r) (d, t) *
      columnGram (tensorTrap B) (b, t) (d, t) =
      (m : ℤ) * (trap8 a b * trap8 a d * columnGram trap8 b d) := by
    unfold tensorTrap
    rw [columnGram_kronecker, hadamard_columnGram B hB]
    simp only [ite_true, Fintype.card_fin, Matrix.kronecker_apply]
    calc
      _ = (m : ℤ) * (trap8 a b * trap8 a d * columnGram trap8 b d) * (B r t) ^ 2 := by ring
      _ = _ := by rw [hsquare, mul_one]
  rw [hinter]
  ring

theorem tensorTrap_same_fiber_column {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B)
    (a b c : Fin 8) (hc : c ≠ a) (r t : Fin m) :
    gramEnergy (flipCell (flipCell (tensorTrap B) (a, r) (b, t)) (c, r) (b, t)) -
        gramEnergy (tensorTrap B) =
      (m : ℤ) * (gramEnergy (flipCell (flipCell trap8 a b) c b) - gramEnergy trap8) +
        32 * ((m : ℤ) - 1) := by
  have hdistinct : (c, r) ≠ (a, r) := by intro h; exact hc (congrArg Prod.fst h)
  rw [two_flip_same_column (tensorTrap_isSign B hB) _ _ _ hdistinct,
    tensorTrap_single_cost B hB, tensorTrap_single_cost B hB,
    two_flip_same_column PhaseGeometry.trap8_isSign a b c hc,
    base_single_cost, base_single_cost]
  have hsquare := sign_square (hadamard_isSign B hB r t)
  have hinter : tensorTrap B (a, r) (b, t) * tensorTrap B (c, r) (b, t) *
      rowGram (tensorTrap B) (a, r) (c, r) =
      (m : ℤ) * (trap8 a b * trap8 c b * rowGram trap8 a c) := by
    unfold tensorTrap
    rw [rowGram_kronecker, hadamard_rowGram B hB]
    simp only [ite_true, Fintype.card_fin, Matrix.kronecker_apply]
    calc
      _ = (m : ℤ) * (trap8 a b * trap8 c b * rowGram trap8 a c) * (B r t) ^ 2 := by ring
      _ = _ := by rw [hsquare, mul_one]
  rw [hinter]
  ring

theorem base_pair_cost_nonnegative (a b c d : Fin 8) :
    0 ≤ gramEnergy (flipCell (flipCell trap8 a b) c d) - gramEnergy trap8 := by
  change 0 ≤ PhaseGeometry.gramEnergy
    (PhaseGeometry.flipCell (PhaseGeometry.flipCell trap8 a b) c d) -
      PhaseGeometry.gramEnergy trap8
  have h := PhaseGeometry.trap8_every_two_flips_nonnegative a b c d
  rw [PhaseGeometry.trap8_energy]
  omega

theorem tensorTrap_two_flip_lower_bound {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B)
    (a b c d : Fin 8 × Fin m) (hdist : c ≠ a ∨ d ≠ b) :
    32 * ((m : ℤ) - 1) ≤
      gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d) -
        gramEnergy (tensorTrap B) := by
  have hsingle := (tensorTrap_minimum_single_cost hm B hB).1
  have hsign := tensorTrap_isSign B hB
  have hm0 : (0 : ℤ) ≤ m := by positivity
  rcases a with ⟨a, r⟩
  rcases b with ⟨b, t⟩
  rcases c with ⟨c, s⟩
  rcases d with ⟨d, u⟩
  by_cases hc : (c, s) = (a, r)
  · obtain ⟨hca, hsr⟩ := Prod.mk.inj hc
    subst c
    subst s
    have hd : (d, u) ≠ (b, t) := hdist.resolve_left (not_not_intro rfl)
    by_cases hu : u = t
    · subst u
      have hdb : d ≠ b := by intro h; subst d; exact hd rfl
      rw [tensorTrap_same_fiber_row B hB a b d hdb]
      nlinarith [base_pair_cost_nonnegative a b a d]
    · rw [two_flip_same_row hsign _ _ _ hd]
      have hcol : columnGram (tensorTrap B) (b, t) (d, u) = 0 := by
        unfold tensorTrap
        rw [columnGram_kronecker, hadamard_columnGram B hB]
        simp [Ne.symm hu]
      rw [hcol]
      nlinarith [hsingle (a, r) (b, t), hsingle (a, r) (d, u)]
  · by_cases hd : (d, u) = (b, t)
    · obtain ⟨hdb, hut⟩ := Prod.mk.inj hd
      subst d
      subst u
      by_cases hs : s = r
      · subst s
        have hca : c ≠ a := by intro h; subst c; exact hc rfl
        rw [tensorTrap_same_fiber_column B hB a b c hca]
        nlinarith [base_pair_cost_nonnegative a b c b]
      · rw [two_flip_same_column hsign _ _ _ hc]
        have hrow : rowGram (tensorTrap B) (a, r) (c, s) = 0 := by
          unfold tensorTrap
          rw [rowGram_kronecker, hadamard_rowGram B hB]
          simp [Ne.symm hs]
        rw [hrow]
        nlinarith [hsingle (a, r) (b, t), hsingle (c, s) (b, t)]
    · rw [two_flip_distinct_row_column hsign _ _ _ _ hc hd]
      have hp : -1 ≤ tensorTrap B (a, r) (b, t) * tensorTrap B (a, r) (d, u) *
          tensorTrap B (c, s) (b, t) * tensorTrap B (c, s) (d, u) := by
        rcases hsign (a, r) (b, t) with h1 | h1 <;>
          rcases hsign (a, r) (d, u) with h2 | h2 <;>
          rcases hsign (c, s) (b, t) with h3 | h3 <;>
          rcases hsign (c, s) (d, u) with h4 | h4 <;>
          simp [h1, h2, h3, h4]
      nlinarith [hsingle (a, r) (b, t), hsingle (c, s) (d, u)]

theorem base_neutral_row_pair :
    gramEnergy (flipCell (flipCell trap8 0 0) 0 5) - gramEnergy trap8 = 0 := by
  rw [two_flip_same_row PhaseGeometry.trap8_isSign 0 0 5 (by decide),
    base_single_cost, base_single_cost]
  have hcol : columnGram trap8 0 5 = 0 := by
    change PhaseGeometry.columnGram trap8 0 5 = 0
    rw [PhaseGeometry.trap8_column_gram_table]
    rfl
  rw [hcol]
  norm_num [trapCostTable]

theorem tensorTrap_minimum_two_cost {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    (∀ a b c d : Fin 8 × Fin m, c ≠ a ∨ d ≠ b →
      32 * ((m : ℤ) - 1) ≤
        gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d) -
          gramEnergy (tensorTrap B)) ∧
    ∃ a b c d : Fin 8 × Fin m, (c ≠ a ∨ d ≠ b) ∧
      gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d) -
        gramEnergy (tensorTrap B) = 32 * ((m : ℤ) - 1) := by
  refine ⟨tensorTrap_two_flip_lower_bound hm B hB, ?_⟩
  let r : Fin m := ⟨0, by omega⟩
  refine ⟨(0, r), (0, r), (0, r), (5, r), Or.inr ?_, ?_⟩
  · intro h
    have hbad := congrArg (fun x : Fin 8 × Fin m => (x.1 : ℕ)) h
    norm_num at hbad
  · rw [tensorTrap_same_fiber_row B hB 0 0 5 (by decide), base_neutral_row_pair]
    ring

theorem hadamard_energy_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (hH : Matrix.IsHadamard H) : gramEnergy H = 0 := by
  unfold gramEnergy
  simp_rw [hadamard_rowGram H hH]
  simp

theorem repaired8_hadamard : Matrix.IsHadamard repaired8 := by
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    unfold repaired8 fromMasks
    split_ifs <;> simp
  · ext i j
    have h := PhaseGeometry.repaired8_gram i j
    simpa [PhaseGeometry.rowGram, Matrix.mul_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply] using h
  · norm_num [isRegular_iff_ne_zero]

theorem tensorTrap_zero_energy_competitor {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    ∃ C : Matrix (Fin 8 × Fin m) (Fin 8 × Fin m) ℤ,
      Matrix.IsHadamard C ∧ gramEnergy C = 0 := by
  refine ⟨repaired8 ⊗ₖ B, repaired8_hadamard.kronecker hB, ?_⟩
  exact hadamard_energy_zero _ (repaired8_hadamard.kronecker hB)

theorem tensorTrap_strict_local_minimum {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : Matrix.IsHadamard B) :
    0 < gramEnergy (tensorTrap B) ∧
    (∀ a b, gramEnergy (tensorTrap B) < gramEnergy (flipCell (tensorTrap B) a b)) ∧
    (∀ a b c d, c ≠ a ∨ d ≠ b → gramEnergy (tensorTrap B) <
      gramEnergy (flipCell (flipCell (tensorTrap B) a b) c d)) := by
  have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorTrap_energy B hB]
    positivity
  · intro a b
    have h := (tensorTrap_minimum_single_cost hm B hB).1 a b
    omega
  · intro a b c d hdist
    have h := tensorTrap_two_flip_lower_bound hm B hB a b c d hdist
    omega

theorem two_hadamard : Matrix.IsHadamard (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) := by
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · norm_num [isRegular_iff_ne_zero]

theorem exists_power_two_hadamard (r : ℕ) :
    ∃ B : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ, Matrix.IsHadamard B := by
  induction r with
  | zero =>
    change ∃ B : Matrix (Fin 1) (Fin 1) ℤ, Matrix.IsHadamard B
    refine ⟨fun _ _ => 1, ?_⟩
    apply Matrix.IsHadamard.of_mul_conjTranspose
    · intro i j
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (Or.inl rfl)
    · decide
    · norm_num [isRegular_iff_ne_zero]
  | succ r ih =>
    obtain ⟨B, hB⟩ := ih
    rw [pow_succ, mul_comm (2 ^ r) 2]
    refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ B), ?_⟩
    exact (two_hadamard.kronecker hB).reindex _ _

theorem power_two_strict_traps (r : ℕ) (hr : 1 ≤ r) :
    ∃ H C : Matrix (Fin 8 × Fin (2 ^ r)) (Fin 8 × Fin (2 ^ r)) ℤ,
      IsSign H ∧ Matrix.IsHadamard C ∧ gramEnergy C = 0 ∧
      gramEnergy H = 152 * ((2 ^ r : ℕ) : ℤ) ^ 3 ∧
      0 < gramEnergy H ∧
      (∀ a b, gramEnergy H < gramEnergy (flipCell H a b)) ∧
      (∀ a b c d, c ≠ a ∨ d ≠ b →
        gramEnergy H < gramEnergy (flipCell (flipCell H a b) c d)) := by
  obtain ⟨B, hB⟩ := exists_power_two_hadamard r
  have hm : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  obtain ⟨C, hC, hCE⟩ := tensorTrap_zero_energy_competitor B hB
  obtain ⟨hpos, hsingle, hpair⟩ := tensorTrap_strict_local_minimum hm B hB
  exact ⟨tensorTrap B, C, tensorTrap_isSign B hB, hC, hCE,
    tensorTrap_energy B hB, hpos, hsingle, hpair⟩

end PhaseGeometry.Indexed
