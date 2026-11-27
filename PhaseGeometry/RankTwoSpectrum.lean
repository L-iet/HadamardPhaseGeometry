/- Copyright (c) 2026 Joshua Mark. Released under Apache 2.0. -/
module
public import PhaseGeometry.RankTwoQuantization
public import PhaseGeometry.Quantization
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Embedding
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace PhaseGeometry
local instance (priority := 3000) rankTwoTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩

theorem realSymmetricOuter_mulVec {n : ℕ} (u v x : Fin n → ℝ) :
    Matrix.mulVec (realSymmetricOuter u v) x=
      fun i => u i*(∑ j,v j*x j)+v i*(∑ j,u j*x j) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,realSymmetricOuter]
  simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

theorem sum_weighted_pair {n : ℕ} (z u v : Fin n → ℝ) (a b : ℝ) :
    (∑ i,z i*(u i*a+v i*b))=(∑ i,z i*u i)*a+(∑ i,z i*v i)*b := by
  simp_rw [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul]

theorem realSymmetricOuter_eigenvalue_iff {n : ℕ} (u v : Fin n → ℝ)
    (hu : u ≠ 0) (hdisjoint : ∀ i,u i*v i=0) (l : ℝ) (hl : l ≠ 0) :
    Module.End.HasEigenvalue (realSymmetricOuter u v).mulVecLin l ↔
      l^2=(∑ i,(u i)^2)*(∑ i,(v i)^2) := by
  classical
  let U := ∑ i,(u i)^2
  let V := ∑ i,(v i)^2
  have huv : (∑ i,u i*v i)=0 := by simp_rw [hdisjoint]; simp
  have hvu : (∑ i,v i*u i)=0 := by simpa only [mul_comm] using huv
  have hU : 0<U := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    have he := hx.apply_eq_smul
    rw [Matrix.mulVecLin_apply,realSymmetricOuter_mulVec] at he
    let f := ∑ i,u i*x i
    let g := ∑ i,v i*x i
    have hpoint (i : Fin n) : u i*g+v i*f=l*x i := congrFun he i
    have hcu : U*g=l*f := by
      calc
        U*g=∑ i,u i*(u i*g+v i*f) := by
          rw [sum_weighted_pair,huv,zero_mul,add_zero]
          simp only [U,pow_two]
        _ = ∑ i,u i*(l*x i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hpoint]
        _ = l*f := by
          dsimp [f]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hcv : V*f=l*g := by
      calc
        V*f=∑ i,v i*(u i*g+v i*f) := by
          rw [sum_weighted_pair,hvu,zero_mul,zero_add]
          simp only [V,pow_two]
        _ = ∑ i,v i*(l*x i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hpoint]
        _ = l*g := by
          dsimp [g]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hf : f ≠ 0 := by
      intro hfzero
      have hgzero : g=0 := by
        have hh : U*g=0 := by simpa only [hfzero,mul_zero] using hcu
        exact (mul_eq_zero.mp hh).resolve_left hU.ne'
      have hxzero : x=0 := by
        funext i
        have hh := hpoint i
        simp only [hfzero,hgzero,mul_zero,add_zero] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left hl
      exact hx.2 hxzero
    have hprod : f*(l^2-U*V)=0 := by
      linear_combination -l*hcu-U*hcv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hf)
  · intro hlambda
    let x : Fin n → ℝ := fun i => u i*l+v i*U
    have hx : x ≠ 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
      have hvi : v i=0 := (mul_eq_zero.mp (hdisjoint i)).resolve_left hi
      intro hzero
      have hh := congrFun hzero i
      dsimp [x] at hh
      simp only [hvi,zero_mul,add_zero,Pi.zero_apply] at hh
      exact mul_ne_zero hi hl hh
    have hdotv : (∑ i,v i*x i)=U*V := by
      dsimp [x]
      rw [sum_weighted_pair,hvu,zero_mul,zero_add]
      simp only [V,pow_two,mul_comm]
    have hdotu : (∑ i,u i*x i)=l*U := by
      dsimp [x]
      rw [sum_weighted_pair,huv,zero_mul,add_zero]
      simp only [U,pow_two,mul_comm]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
    rw [Matrix.mulVecLin_apply,realSymmetricOuter_mulVec]
    funext i
    simp only [hdotv,hdotu,Pi.smul_apply,smul_eq_mul,x]
    change u i*(U*V)+v i*(l*U)=l*(u i*l+v i*U)
    rw [← hlambda]
    ring

theorem symmetric_rank_two_eigenvalue_square {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j,E i j=E j i) (hd : ∀ i,E i i=0) (hrank : E.rank=2)
    (l : ℝ) (hl : l ≠ 0) :
    Module.End.HasEigenvalue E.mulVecLin l ↔ l^2=(∑ i,∑ j,(E i j)^2)/2 := by
  obtain ⟨u,v,hu,_,hdisjoint,hfac,_⟩ := symmetric_rank_two_disjoint_factorization E hs hd hrank
  have he : E=realSymmetricOuter u v := by ext i j; exact hfac i j
  have henergy : (∑ i,∑ j,(E i j)^2)=2*(∑ i,(u i)^2)*(∑ i,(v i)^2) := by
    rw [he,realSymmetricOuter_energy]
    simp_rw [hdisjoint]
    simp
  rw [he,realSymmetricOuter_eigenvalue_iff u v hu hdisjoint l hl,← he,henergy]
  congr 1
  ring

theorem rank_two_gram_eigenvalues {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Indexed.IsSign H) (hrank : (castRealMatrix (gramDefectInt H)).rank=2)
    (A : ℤ) (hA : 1 ≤ A) (hhalf : 2*A ≤ (n : ℤ))
    (hQ : rankTwoHalfEnergy H=4*A*((n : ℤ)-A)) :
    let r := 2*Real.sqrt ((A : ℝ)*((n : ℝ)-(A : ℝ)))
    0<r ∧ ∀ l : ℝ,l ≠ 0 →
      (Module.End.HasEigenvalue (castRealMatrix (gramDefectInt H)).mulVecLin l ↔ l=r ∨ l= -r) := by
  let E := castRealMatrix (gramDefectInt H)
  have hs (i j : Fin n) : E i j=E j i := by
    dsimp [E,castRealMatrix]
    rw [signGramDefect_symmetric H i j]
  have hd (i : Fin n) : E i i=0 := by
    dsimp [E,castRealMatrix]
    rw [signGramDefect_diagonal H hH i,Int.cast_zero]
  have ha : (0 : ℝ)<(A : ℝ) := by exact_mod_cast (by omega : 0<A)
  have hb : (0 : ℝ)<(n : ℝ)-(A : ℝ) := by
    have hh : 0<(n : ℤ)-A := by omega
    exact_mod_cast hh
  have hprod : 0<(A : ℝ)*((n : ℝ)-(A : ℝ)) := mul_pos ha hb
  have hroot : (2*Real.sqrt ((A : ℝ)*((n : ℝ)-(A : ℝ))))^2=
      4*(A : ℝ)*((n : ℝ)-(A : ℝ)) := by
    rw [mul_pow,Real.sq_sqrt (le_of_lt hprod)]
    ring
  refine ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr hprod),?_⟩
  intro l hl
  have henergy : (∑ i,∑ j,(E i j)^2)=2*(rankTwoHalfEnergy H : ℝ) := by
    dsimp [E,castRealMatrix]
    exact_mod_cast signGramDefect_energy_twice_half H hH
  have hqr : (rankTwoHalfEnergy H : ℝ)=4*(A : ℝ)*((n : ℝ)-(A : ℝ)) := by exact_mod_cast hQ
  rw [symmetric_rank_two_eigenvalue_square E hs hd hrank l hl,henergy]
  have hh : 2*(rankTwoHalfEnergy H : ℝ)/2=
      (2*Real.sqrt ((A : ℝ)*((n : ℝ)-(A : ℝ))))^2 := by rw [hqr,hroot]; ring
  rw [hh,sq_eq_sq_iff_eq_or_eq_neg]

theorem rectangle_switch_change_count {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (R C : Finset (Fin n)) (u v : Fin n → ℤ)
    (hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0)
    (hv : ∀ a,(v a)^2=if a ∈ C then 1 else 0)
    (hrect : ∀ i ∈ R,∀ a ∈ C,H i a=u i*v a) :
    (changedPositions (rectangleSwitch H u v) H).card=R.card*C.card := by
  have he : changedPositions (rectangleSwitch H u v) H=R.product C := by
    ext p
    simp only [changedPositions,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
    rw [rectangle_switch_entries H R C u v hu hv hrect]
    have hh := Indexed.hadamard_isSign H hH p.1 p.2
    by_cases h : p.1 ∈ R ∧ p.2 ∈ C <;> rcases hh with hh | hh <;> simp [h,hh]
  rw [he]
  exact Finset.card_product R C

theorem rank_two_energy_attainment {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : Matrix.IsHadamard H) (a : ℕ) (ha : 1 ≤ a) (hhalf : 2*a ≤ n) :
    ∃ K : Matrix (Fin n) (Fin n) ℤ,∃ o : Fin n,∃ C : Finset (Fin n),
      C.card=a ∧ (∀ i j,K i j=if i=o ∧ j ∈ C then -H i j else H i j) ∧
      Indexed.IsSign K ∧
      (castRealMatrix K*(castRealMatrix K).transpose-(n : ℝ) •
        (1 : Matrix (Fin n) (Fin n) ℝ)).rank=2 ∧
      (∑ i,∑ j,(gramDefectInt K i j)^2)=8*(a : ℤ)*((n : ℤ)-(a : ℤ)) ∧
      (changedPositions K H).card=a := by
  classical
  let o : Fin n := ⟨0,by omega⟩
  have han : a ≤ n := by omega
  let C : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb han)
  have hc : C.card=a := by simp [C]
  let R : Finset (Fin n) := {o}
  let u : Fin n → ℤ := fun i => if i=o then 1 else 0
  let v : Fin n → ℤ := fun j => if j ∈ C then H o j else 0
  have hu : ∀ i,(u i)^2=if i ∈ R then 1 else 0 := by intro i; simp [u,R]
  have hv : ∀ j,(v j)^2=if j ∈ C then 1 else 0 := by
    intro j
    have hs := Indexed.hadamard_isSign H hH o j
    by_cases hj : j ∈ C <;> rcases hs with hs | hs <;> simp [v,hj,hs]
  have hrect : ∀ i ∈ R,∀ j ∈ C,H i j=u i*v j := by
    intro i hi j hj
    have hio : i=o := by simpa [R] using hi
    subst i
    simp [u,v,hj]
  have hmain := rectangular_flip_rank_energy H hH R C u v hu hv hrect
  let K := rectangleSwitch H u v
  refine ⟨K,o,C,hc,?_,hmain.2.1,?_,?_,?_⟩
  · intro i j
    simpa only [R,Finset.mem_singleton] using hmain.1 i j
  · apply hmain.2.2.2.2.1
    · simp only [R,Finset.card_singleton,hc,one_mul]; omega
    · simp only [R,Finset.card_singleton,hc,one_mul]; omega
  · have he := hmain.2.2.2.1
    simpa [R,hc] using he
  · rw [rectangle_switch_change_count H hH R C u v hu hv hrect]
    simp [R,hc]

theorem complete_rank_two_quantization {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Indexed.IsSign H)
    (hrank : (castRealMatrix (gramDefectInt H)).rank=2) :
    ∃ A : ℤ,1 ≤ A ∧ 2*A ≤ (n : ℤ) ∧
      (∑ i,∑ j,(gramDefectInt H i j)^2)=8*A*((n : ℤ)-A) ∧
      |H.det|=(n : ℤ)^((n-2)/2)*((n : ℤ)-2*A) ∧
      (let r := 2*Real.sqrt ((A : ℝ)*((n : ℝ)-(A : ℝ)))
       0<r ∧ ∀ l : ℝ,l ≠ 0 →
         (Module.End.HasEigenvalue (castRealMatrix (gramDefectInt H)).mulVecLin l ↔ l=r ∨ l= -r)) ∧
      8*((n : ℤ)-1) ≤ ∑ i,∑ j,(gramDefectInt H i j)^2 := by
  obtain ⟨A,hA,hhalf,henergy,hdet,hQ⟩ := rank_two_gram_discrete_quantization hn H hH hrank
  refine ⟨A,hA,hhalf,henergy,hdet,rank_two_gram_eigenvalues H hH hrank A hA hhalf hQ,?_⟩
  have hdim : (2 : ℤ) ≤ (n : ℤ) := by
    have hh := Matrix.rank_le_width (castRealMatrix (gramDefectInt H))
    exact_mod_cast (by omega : 2 ≤ n)
  rw [henergy]
  exact quantized_energy_minimum hdim hA hhalf

theorem quantized_parameter_unique {n A B : ℤ} (hA : 2*A ≤ n) (hB : 2*B ≤ n)
    (he : A*(n-A)=B*(n-B)) : A=B := by
  have hp : (A-B)*(n-A-B)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hp with h | h
  · omega
  · omega

theorem complete_rank_two_attainment {n : ℕ} (hn : 4 ∣ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : Matrix.IsHadamard H)
    (a : ℕ) (ha : 1 ≤ a) (hhalf : 2*a ≤ n) :
    ∃ K : Matrix (Fin n) (Fin n) ℤ,∃ o : Fin n,∃ C : Finset (Fin n),
      C.card=a ∧ (∀ i j,K i j=if i=o ∧ j ∈ C then -H i j else H i j) ∧
      Indexed.IsSign K ∧ (castRealMatrix (gramDefectInt K)).rank=2 ∧
      (∑ i,∑ j,(gramDefectInt K i j)^2)=8*(a : ℤ)*((n : ℤ)-(a : ℤ)) ∧
      (changedPositions K H).card=a ∧
      |K.det|=(n : ℤ)^((n-2)/2)*((n : ℤ)-2*(a : ℤ)) ∧
      (let r := 2*Real.sqrt ((a : ℝ)*((n : ℝ)-(a : ℝ)))
       0<r ∧ ∀ l : ℝ,l ≠ 0 →
         (Module.End.HasEigenvalue (castRealMatrix (gramDefectInt K)).mulVecLin l ↔ l=r ∨ l= -r)) := by
  obtain ⟨K,o,C,hc,hflip,hs,hr,he,hchange⟩ := rank_two_energy_attainment H hH a ha hhalf
  have hrank : (castRealMatrix (gramDefectInt K)).rank=2 := by
    rw [gramDefectInt_cast]
    exact hr
  obtain ⟨A,hA,hAhalf,henergy,hdet,heig,_⟩ := complete_rank_two_quantization hn K hs hrank
  have hhalfI : 2*(a : ℤ) ≤ (n : ℤ) := by exact_mod_cast hhalf
  have hsame : A=(a : ℤ) := quantized_parameter_unique hAhalf hhalfI (by nlinarith only [he,henergy])
  subst A
  refine ⟨K,o,C,hc,hflip,hs,hrank,he,hchange,hdet,?_⟩
  simpa only [Int.cast_natCast] using heig

end PhaseGeometry
