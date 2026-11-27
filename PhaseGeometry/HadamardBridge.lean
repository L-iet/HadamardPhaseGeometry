/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module

public import PhaseGeometry.Layers
public import PhaseGeometry.FlipCalculus
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

@[expose] public section
namespace PhaseGeometry
universe u

set_option backward.isDefEq.respectTransparency false in
theorem integer_hadamard_iff_rows {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℤ) : H.IsHadamard ↔
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, gramOn H i j = if i = j then (Fintype.card ι : ℤ) else 0 := by
  constructor
  · intro hH
    refine ⟨fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), ?_⟩
    intro i j
    have hh := congrArg (fun M : Matrix ι ι ℤ => M i j) hH.mul_conjTranspose
    simpa [gramOn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul] using hh
  · rintro ⟨hs,hr⟩
    apply Matrix.IsHadamard.of_mul_conjTranspose
    · intro i j
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hs i j)
    · ext i j
      simpa [gramOn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul] using hr i j
    · apply isRegular_iff_ne_zero.mpr
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)

/-- The Hadamard iff assertion for independent row layers, stated using
mathlib's existing Hadamard predicate rather than a replacement definition. -/
theorem layered_hadamard_iff {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ p, IsSign (A p)) (hB : B.IsHadamard) :
    (layeredMatrix A B).IsHadamard ↔ ∀ p, (A p).IsHadamard := by
  letI : NeZero N := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  have hb := (integer_hadamard_iff_rows B).mp hB
  have hbr : ∀ p p', rowGram B p p' = if p = p' then (m : ℤ) else 0 := by
    simpa [gramOn, rowGram] using hb.2
  constructor
  · intro hh
    have hhrow := ((integer_hadamard_iff_rows (layeredMatrix A B)).mp hh).2
    have hhpaired : ∀ (i i' : Fin N) (p p' : Fin m),
        gramOn (layeredMatrix A B) (i,p) (i',p') =
          if i = i' ∧ p = p' then ((N*m : ℕ) : ℤ) else 0 := by
      intro i i' p p'
      simpa [Prod.mk.injEq, Fintype.card_prod] using hhrow (i,p) (i',p')
    have har := (layered_orthogonal_iff A B hbr).mp hhpaired
    intro p
    apply (integer_hadamard_iff_rows (A p)).mpr
    exact ⟨hA p, by simpa [gramOn, rowGram] using har p⟩
  · intro ha
    apply (integer_hadamard_iff_rows (layeredMatrix A B)).mpr
    constructor
    · rintro ⟨i,p⟩ ⟨j,q⟩
      rcases hA p i j with hs | hs <;> rcases hb.1 p q with ht | ht <;>
        simp [layeredMatrix, hs, ht]
    · have har : ∀ p i i', rowGram (A p) i i' = if i = i' then (N : ℤ) else 0 := by
        intro p
        simpa [gramOn, rowGram] using ((integer_hadamard_iff_rows (A p)).mp (ha p)).2
      have hr := (layered_orthogonal_iff A B hbr).mpr har
      rintro ⟨i,p⟩ ⟨i',p'⟩
      simpa [Prod.mk.injEq, Fintype.card_prod] using hr i i' p p'

def changedPositions {ι : Type u} [Fintype ι] [DecidableEq ι]
    (H K : Matrix ι ι ℤ) : Finset (ι × ι) :=
  Finset.univ.filter (fun ij => H ij.1 ij.2 ≠ K ij.1 ij.2)

def stripPositions {N m : ℕ} (a : Fin N) (p : Fin m) (b : Fin N) :
    Finset ((Fin N × Fin m) × (Fin N × Fin m)) :=
  (Finset.univ : Finset (Fin m)).map
    ⟨fun q => ((a,p),(b,q)), fun _ _ h => congrArg (fun ij => ij.2.2) h⟩

theorem mem_stripPositions {N m : ℕ} (a : Fin N) (p : Fin m) (b : Fin N)
    (ir jq : Fin N × Fin m) :
    (ir,jq) ∈ stripPositions a p b ↔ ir = (a,p) ∧ jq.1 = b := by
  simp only [stripPositions, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨(congrArg Prod.fst hq).symm, (congrArg (fun ij => ij.2.1) hq).symm⟩
  · rintro ⟨rfl,hj⟩
    exact ⟨jq.2, Prod.ext rfl (Prod.ext hj.symm rfl)⟩

theorem stripPositions_card {N m : ℕ} (a : Fin N) (p : Fin m) (b : Fin N) :
    (stripPositions a p b).card = m := by simp [stripPositions]

theorem layered_entry_isSign {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ p, IsSign (A p)) (hB : IsSign B) (ir jq : Fin N × Fin m) :
    layeredMatrix A B ir jq = 1 ∨ layeredMatrix A B ir jq = -1 := by
  rcases hA ir.2 ir.1 jq.1 with hs | hs <;>
    rcases hB ir.2 jq.2 with ht | ht <;> simp [layeredMatrix, hs, ht]

/-- Exactly m entries, in one actual row, change under a base-cell flip. -/
theorem layered_strip_changed_card {N m : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ p, IsSign (A p)) (hB : IsSign B) (p : Fin m) (a b : Fin N) :
    (changedPositions (stripFlip (layeredMatrix A B) a p b) (layeredMatrix A B)).card = m := by
  have hs : changedPositions (stripFlip (layeredMatrix A B) a p b) (layeredMatrix A B) =
      stripPositions a p b := by
    ext ij
    rcases ij with ⟨ir,jq⟩
    simp only [changedPositions, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_stripPositions]
    by_cases hh : ir = (a,p) ∧ jq.1 = b
    · have he := hh.1
      subst ir
      simp only [stripFlip, hh, ite_true]
      rcases layered_entry_isSign A B hA hB (a,p) jq with hv | hv <;> simp [hv]
    · simp [stripFlip, hh]
  rw [hs]
  exact stripPositions_card a p b

end PhaseGeometry
