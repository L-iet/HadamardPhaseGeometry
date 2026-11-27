/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.RectangleSwitch
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry

theorem symmetric_rank_two_pivot_formula {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j,E i j=E j i) (hd : ∀ i,E i i=0) (hrank : E.rank=2)
    (i j : Fin n) (hp : E i j ≠ 0) :
    ∀ k l,E k l*E i j=E k i*E j l+E k j*E i l := by
  let A : Matrix (Fin n) (Fin 2) ℝ := fun r c => if c=0 then E r i else E r j
  let ix : Fin 2 → Fin n := fun c => if c=0 then i else j
  have hminor : A.submatrix ix id=!![0,E i j;E i j,0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [A,ix,hd,hs j i]
  have hm : (A.submatrix ix id).det ≠ 0 := by
    rw [hminor]
    simpa [Matrix.det_fin_two] using (neg_ne_zero.mpr (mul_ne_zero hp hp))
  have ha : A.rank=2 := by
    have hu := Matrix.rank_le_width A
    have hl := Matrix.rank_submatrix_le A ix id
    rw [Matrix.rank_of_det_ne_zero hm] at hl
    simp only [Fintype.card_fin] at hl
    omega
  have hle : Submodule.span ℝ (Set.range A.col) ≤ Submodule.span ℝ (Set.range E.col) := by
    apply Submodule.span_le.mpr
    rintro x ⟨c,rfl⟩
    fin_cases c
    · exact Submodule.subset_span ⟨i,rfl⟩
    · exact Submodule.subset_span ⟨j,rfl⟩
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range A.col))=
      Module.finrank ℝ (Submodule.span ℝ (Set.range E.col)) := by
    rw [← Matrix.rank_eq_finrank_span_cols,← Matrix.rank_eq_finrank_span_cols,ha,hrank]
  have hspan := Submodule.eq_of_le_of_finrank_eq hle hdim
  have hcols : Set.range A.col={E.col i,E.col j} := by
    ext x
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨c,rfl⟩
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  intro k l
  have hmem : E.col l ∈ Submodule.span ℝ ({E.col i,E.col j} : Set (Fin n → ℝ)) := by
    rw [← hcols,hspan]
    exact Submodule.subset_span ⟨l,rfl⟩
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hmem
  have hi := congrFun hab i
  have hj := congrFun hab j
  have hk := congrFun hab k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,hd,hs j i,mul_zero,zero_add,add_zero] at hi hj hk
  linear_combination (E k i)*hj+(E k j)*hi-E i j*hk

theorem symmetric_rank_two_disjoint_factorization {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j,E i j=E j i)
    (hd : ∀ i,E i i=0) (hrank : E.rank=2) :
    ∃ u v : Fin n → ℝ,u ≠ 0 ∧ v ≠ 0 ∧ (∀ k,u k*v k=0) ∧
      (∀ k l,E k l=u k*v l+v k*u l) ∧
      ∀ k l,E k l ≠ 0 ↔ (u k ≠ 0 ∧ v l ≠ 0) ∨ (v k ≠ 0 ∧ u l ≠ 0) := by
  classical
  have hex : ∃ i j,E i j ≠ 0 := by
    by_contra h
    push Not at h
    have hz : E=0 := by ext i j; exact h i j
    rw [hz,Matrix.rank_zero] at hrank
    norm_num at hrank
  obtain ⟨i,j,hp⟩ := hex
  have hform := symmetric_rank_two_pivot_formula E hs hd hrank i j hp
  let u : Fin n → ℝ := fun k => E k i
  let v : Fin n → ℝ := fun k => E k j/E i j
  have huj : u j ≠ 0 := by dsimp [u]; rwa [hs j i]
  have hvi : v i=1 := by dsimp [v]; exact div_self hp
  have hu : u ≠ 0 := by intro h; exact huj (congrFun h j)
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h i
    rw [hvi] at hh
    norm_num at hh
  have hdisjoint (k : Fin n) : u k*v k=0 := by
    have hh := hform k k
    rw [hd k,zero_mul,hs j k,hs i k] at hh
    have hz : E k i*E k j=0 := by nlinarith
    dsimp [u,v]
    rw [← mul_div_assoc,hz,zero_div]
  have hfac (k l : Fin n) : E k l=u k*v l+v k*u l := by
    calc
      E k l=(E k i*E j l+E k j*E i l)/E i j := (eq_div_iff hp).mpr (hform k l)
      _ = _ := by
        dsimp [u,v]
        rw [hs j l,hs i l]
        field_simp
  refine ⟨u,v,hu,hv,hdisjoint,hfac,?_⟩
  intro k l
  by_cases huk : u k=0
  · simp [hfac,huk,mul_ne_zero_iff]
  · have hvk : v k=0 := (mul_eq_zero.mp (hdisjoint k)).resolve_left huk
    simp [hfac,hvk,huk,mul_ne_zero_iff]

end PhaseGeometry
