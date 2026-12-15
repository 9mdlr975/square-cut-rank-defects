import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SquareCutRank.Defs

/-!
# Rank lemmas for the six flattenings
A split factorization controls tensor products and diagonal blocks. Deleting
mixed tags from a flattening preserves the span of its nonzero columns.
-/

namespace SquareCutRank

open Matrix

namespace Rank

open scoped Classical

open scoped Kronecker

variable {K : Type} [Field K]

theorem factor {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b K) :
    SplitFactorization M (Fin M.rank) := by
  let f := Matrix.toLin' M
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi, Fintype.card_fin]
      unfold f
      rw [Matrix.toLin'_apply']
      rfl)
  let g := f.range.subtype.comp e.symm.toLinearMap
  let h := e.toLinearMap.comp f.rangeRestrict
  have gin : Function.Injective g := f.range.injective_subtype.comp e.symm.injective
  have hon : Function.Surjective h := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨l, hl⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr gin)
  obtain ⟨r, hr⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hon)
  have gh : g.comp h = f := by
    ext x i
    simp [g, h]
  refine ⟨LinearMap.toMatrix' g, LinearMap.toMatrix' h, LinearMap.toMatrix' l,
    LinearMap.toMatrix' r, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, gh, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

theorem measure {a b i : Type} [Fintype a] [Fintype b] [Fintype i] [DecidableEq i]
    {M : Matrix a b K} (h : SplitFactorization M i) : M.rank = Fintype.card i := by
  obtain ⟨A, B, C, D, e, ca, bd⟩ := h
  have one : C * M * D = 1 := by
    rw [e, ← Matrix.mul_assoc, ca, Matrix.one_mul, bd]
  apply le_antisymm
  · rw [e]
    exact (rank_mul_le_left A B).trans A.rank_le_card_width
  · rw [← Matrix.rank_one (R := K), ← one]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem tensorRank {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : Matrix A B K) (Q : Matrix C D K) :
    (P ⊗ₖ Q).rank = P.rank * Q.rank := by
  obtain ⟨U,V,S,T,h,e,f⟩ := factor P
  obtain ⟨W,Z,R,H,g,k,l⟩ := factor Q
  have hs : SplitFactorization (P ⊗ₖ Q) (Fin P.rank × Fin Q.rank) := by
    refine ⟨U ⊗ₖ W,V ⊗ₖ Z,S ⊗ₖ R,T ⊗ₖ H,?_,?_,?_⟩
    · rw [← Matrix.mul_kronecker_mul,← h,← g]
    · rw [← Matrix.mul_kronecker_mul,e,k,Matrix.one_kronecker_one]
    · rw [← Matrix.mul_kronecker_mul,f,l,Matrix.one_kronecker_one]
  simpa only [Fintype.card_prod,Fintype.card_fin] using measure hs

theorem project {K A B : Type} [Field K] [Fintype A] [Fintype B] (M : Matrix A B K) :
    ∃ (P : Matrix A (Fin M.rank) K) (Q : Matrix (Fin M.rank) A K), P * (Q * M) = M := by
  obtain ⟨U,V,S,T,h,e,_⟩ := factor M
  refine ⟨U,S,?_⟩
  conv_lhs => arg 2; arg 2; rw [h]
  rw [← Matrix.mul_assoc S, e, Matrix.one_mul, ← h]

theorem positive {K A B : Type} [Field K] [Fintype A] [Fintype B] {M : Matrix A B K}
    (i : A) (j : B) (h : M i j ≠ 0) : 0 < M.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  have e : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have z : M = 0 := Matrix.toLin'.injective (by rw [Matrix.toLin'_apply', e, map_zero])
  exact h (by rw [z]; rfl)

theorem rankThree {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    (T : A → B → C → K) :
    (cubeMatrix T).rank ≤ (cubeMatrix fun b c a => T a b c).rank * (cubeMatrix fun c a b => T a b c).rank := by
  let Y := cubeMatrix fun b c a => T a b c
  let Z := cubeMatrix fun c a b => T a b c
  obtain ⟨P, Q, py⟩ := project Y
  obtain ⟨R, S, rz⟩ := project Z
  let J := Fin Y.rank × Fin Z.rank
  let U : Matrix A J K := Matrix.of fun a ij => ∑ b, Q ij.1 b * (S * Z) ij.2 (a, b)
  let V : Matrix J (B × C) K := Matrix.of fun ij bc => P bc.1 ij.1 * R bc.2 ij.2
  have recover (a : A) (i : Fin Y.rank) (c : C) :
      ∑ j, R c j * U a (i,j) = (Q * Y) i (c,a) := by
    simp only [U, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Matrix.mul_apply (M := Q)]
    refine Finset.sum_congr rfl ?_
    intro b _
    calc
      _ = Q i b * ∑ j, R c j * (S * Z) j (a,b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = _ := by rw [← Matrix.mul_apply, rz]; rfl
  have fac : cubeMatrix T = U * V := by
    apply Matrix.ext
    rintro a ⟨b,c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = (P * (Q * Y)) b (c,a) := by rw [py]; rfl
      _ = _ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← recover, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        change P b i * (R c j * U a (i,j)) = U a (i,j) * (P b i * R c j)
        ac_rfl
  rw [fac]
  refine (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans ?_)
  unfold J
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem tri {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    (T : A → B → C → K) :
    Bounds (cubeMatrix T).rank (cubeMatrix fun b c a => T a b c).rank (cubeMatrix fun c a b => T a b c).rank :=
  ⟨rankThree T, by rw [Nat.mul_comm]; exact rankThree (fun b c a => T a b c),rankThree (fun c a b => T a b c)⟩

theorem face {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) :
    Bounds (oneCut X).rank (oneCut (turnArray X)).rank (twoCut X).rank := by
  have h := tri (fun i j (kl : C × D) => X i j kl.1 kl.2)
  have left : (cubeMatrix (fun j (kl : C × D) i => X i j kl.1 kl.2)).rank =
      (oneCut (turnArray X)).rank :=
    Matrix.rank_submatrix (oneCut (turnArray X)) (Equiv.refl B) (Equiv.prodAssoc C D A)
  have right : (cubeMatrix (fun (kl : C × D) i j => X i j kl.1 kl.2)).rank =
      (twoCut X).rank := Matrix.rank_transpose (twoCut X)
  rw [left, right] at h
  exact h

theorem opposite {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) :
    (twoCut (turnArray (turnArray X))).rank = (twoCut X).rank := Matrix.rank_transpose (twoCut X)

theorem retain {K I J J' : Type} [Field K] [Fintype I] [Fintype J] [Fintype J']
    (M : Matrix I J K) (f : J' → J) (covers : ∀ j, (∀ i, M i j = 0) ∨ ∃ k, f k = j) :
    M.rank = (M.submatrix id f).rank := by
  refine le_antisymm ?_ (M.rank_submatrix_le id f)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rcases covers j with z | ⟨k, rfl⟩
  · rw [show M.col j = 0 from funext z]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨k, rfl⟩

theorem trim {K I J I' J' : Type} [Field K] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (M : Matrix I J K) (r : I' → I) (c : J' → J)
    (rows : ∀ i, (∀ j, M i j = 0) ∨ ∃ k, r k = i)
    (cols : ∀ j, (∀ i, M i j = 0) ∨ ∃ k, c k = j) :
    M.rank = (M.submatrix r c).rank := by
  rw [retain M c cols, ← Matrix.rank_transpose (M.submatrix id c),
    ← Matrix.rank_transpose (M.submatrix r c)]
  exact retain (M.submatrix id c).transpose r (fun i =>
    (rows i).imp_left fun h j => h (c j))

theorem blocks {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix m n K) (Y : Matrix p q K) :
    (Matrix.fromBlocks X 0 0 Y).rank = X.rank + Y.rank := by
  obtain ⟨A, B, C, D, ex, ca, bd⟩ := factor X
  obtain ⟨U, V, W, Z, ey, wu, vz⟩ := factor Y
  have hs : SplitFactorization (fromBlocks X 0 0 Y) (Fin X.rank ⊕ Fin Y.rank) := by
    refine ⟨fromBlocks A 0 0 U, fromBlocks B 0 0 V, fromBlocks C 0 0 W,
      fromBlocks D 0 0 Z, ?_, ?_, ?_⟩
    · simp [fromBlocks_multiply, ← ex, ← ey]
    · simp [fromBlocks_multiply, ca, wu, fromBlocks_one]
    · simp [fromBlocks_multiply, bd, vz, fromBlocks_one]
  simpa only [Fintype.card_sum, Fintype.card_fin] using measure hs

theorem rotated {A B C D E F G H : Type}
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    turnArray (blockSum X Y) = blockSum (turnArray X) (turnArray Y) := by
  funext b c d a
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem singles {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    (oneCut (blockSum X Y)).rank = (oneCut X).rank + (oneCut Y).rank := by
  have sub : (oneCut (blockSum X Y)).submatrix id pureTriples =
      Matrix.fromBlocks (oneCut X) 0 0 (oneCut Y) := by
    apply Matrix.ext
    rintro (a|e) (⟨b,c,d⟩|⟨f,g,h⟩) <;> rfl
  rw [← blocks, ← sub]
  apply retain
  rintro ⟨b|f, c|g, d|h⟩
  · exact .inr ⟨.inl (b,c,d), rfl⟩
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · exact .inr ⟨.inr (f,g,h), rfl⟩

theorem pairs {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    (twoCut (blockSum X Y)).rank = (twoCut X).rank + (twoCut Y).rank := by
  have sub : (twoCut (blockSum X Y)).submatrix purePairs purePairs =
      Matrix.fromBlocks (twoCut X) 0 0 (twoCut Y) := by
    apply Matrix.ext
    rintro (⟨a,b⟩|⟨e,f⟩) (⟨c,d⟩|⟨g,h⟩) <;> rfl
  rw [← blocks, ← sub]
  apply trim
  · rintro ⟨a|e,b|f⟩
    · exact .inr ⟨.inl (a,b), rfl⟩
    · left; rintro ⟨c|g,d|h⟩ <;> rfl
    · left; rintro ⟨c|g,d|h⟩ <;> rfl
    · exact .inr ⟨.inr (e,f), rfl⟩
  · rintro ⟨c|g,d|h⟩
    · exact .inr ⟨.inl (c,d), rfl⟩
    · left; rintro ⟨a|e,b|f⟩ <;> rfl
    · left; rintro ⟨a|e,b|f⟩ <;> rfl
    · exact .inr ⟨.inr (g,h), rfl⟩

theorem addCuts {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) (i : Fin 6) :
    rawRanks (blockSum X Y) i = rawRanks X i + rawRanks Y i := by
  unfold rawRanks
  simp only [rotated, singles, pairs]
  fin_cases i <;> rfl

theorem ordinary {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X Y : A → B → C → D → K) (i : Fin 6) :
    rawRanks (X + Y) i ≤ rawRanks X i + rawRanks Y i := by
  have addRank {U V : Type} [Fintype U] [Fintype V] (P Q : Matrix U V K) :
      (P + Q).rank ≤ P.rank + Q.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add, ← Submodule.finrank_sup_add_finrank_inf_eq]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Nat.le_add_right _ _)
  fin_cases i
  · exact addRank (oneCut X) (oneCut Y)
  · exact addRank (oneCut (turnArray X)) (oneCut (turnArray Y))
  · exact addRank (oneCut (turnArray (turnArray X))) (oneCut (turnArray (turnArray Y)))
  · exact addRank (oneCut (turnArray (turnArray (turnArray X))))
      (oneCut (turnArray (turnArray (turnArray Y))))
  · exact addRank (twoCut X) (twoCut Y)
  · exact addRank (twoCut (turnArray X)) (twoCut (turnArray Y))

end Rank

end SquareCutRank
