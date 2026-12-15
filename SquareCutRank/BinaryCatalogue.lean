import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import SquareCutRank.RankLemmas

/-!
# Binary four-party ranks
The four-qubit SLOCC literature includes Verstraete et al. (2002), Li and Li
(2012), and Gharahi, Mancini and Ottaviani (2020). Here the invariant is the
ordered tuple of six planar ranks. Explicit binary entries work over every field.
-/

namespace SquareCutRank

open Matrix

open scoped Kronecker
open Rank

namespace Binary

abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def profile {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (X : A → B → C → D → K) : Shape :=
  let p := rawRanks X
  (p 0, p 1, p 2, p 3, p 4, p 5)

def catalogue : List Shape :=
  [(1,1,1,1,1,1),
   (1,1,2,2,1,2),
   (1,2,1,2,2,2),
   (1,2,2,1,2,1),
   (1,2,2,2,2,2),
   (2,1,1,2,2,1),
   (2,1,2,1,2,2),
   (2,1,2,2,2,2),
   (2,2,1,1,1,2),
   (2,2,1,2,2,2),
   (2,2,2,1,2,2),
   (2,2,2,2,1,4),
   (2,2,2,2,2,2),
   (2,2,2,2,2,3),
   (2,2,2,2,2,4),
   (2,2,2,2,3,2),
   (2,2,2,2,3,3),
   (2,2,2,2,3,4),
   (2,2,2,2,4,1),
   (2,2,2,2,4,2),
   (2,2,2,2,4,3),
   (2,2,2,2,4,4)]

abbrev Fits (n : ℕ) (p : Shape) : Prop :=
  let (a,b,c,d,u,v) := p
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧
  Bounds a b u ∧ Bounds c d u ∧ Bounds b c v ∧ Bounds d a v ∧
  (u = 1 → v = a*c) ∧ (v = 1 → u = b*d)

def passes (x : Shape) : Bool :=
  let (a,b,c,d,u,v) := x
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2) &&
    decide (Bounds a b u ∧ Bounds c d u) && decide (Bounds b c v ∧ Bounds d a v) &&
    decide ((u = 1 → v = a*c) ∧ (v = 1 → u = b*d))

def covered (x : Shape) : Bool := !passes x || decide (x ∈ catalogue)

abbrev Bit := Fin 2

abbrev Box (K : Type) := Bit → Bit → Bit → Bit → K

def pattern (n : ℕ) : Box Bool := fun a b c d =>
  n.testBit (8*a.val+4*b.val+2*c.val+d.val)

def val (K : Type) [Field K] (z : Bool) : K := if z then 1 else 0

def sample (K : Type) [Field K] (n : ℕ) : Box K :=
  fun a b c d => val K (pattern n a b c d)

abbrev Pivots {m n : Type} (M : Matrix m n Bool) {r : ℕ}
    (R : Fin r → m) (C : Fin r → n) : Prop :=
  (∀ i, (∀ j, M i j = false) ∨ ∃ k, ∀ j, M i j = M (R k) j) ∧
  (∀ i, M (R i) (C i) = true) ∧
  (∀ i j, i < j → M (R i) (C j) = false)

theorem binary_four_party_rank_profiles :
    (∀ (K A B C D : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (n : ℕ) (X : A → B → C → D → K),
      Fintype.card A ≤ n → Fintype.card B ≤ n → Fintype.card C ≤ n → Fintype.card D ≤ n →
      (∃ a b c d, X a b c d ≠ 0) → Fits n (profile X)) ∧
    (∀ p : Shape, p ∈ catalogue ↔ Fits 2 p) ∧ catalogue.toFinset.card = 22 ∧
    (∀ (K : Type) [Field K] (p : Shape), p ∈ catalogue →
      ∃ n : ℕ, (∃ i j k l, sample K n i j k l ≠ 0) ∧ profile (sample K n) = p) := by
  refine ⟨?_,?_,by decide,?_⟩
  · intro K A B C D _ _ _ _ _
    have general {K : Type} [Field K] {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
        (n : ℕ) (X : A → B → C → D → K)
        (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
        (hc : Fintype.card C ≤ n) (hd : Fintype.card D ≤ n)
        (hn : ∃ a b c d, X a b c d ≠ 0) : Fits n (profile X) := by
      classical
      have productRule {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
          (T : A → B → C → D → K) (ne : ∃ a b c d, T a b c d ≠ 0) (h : (twoCut T).rank = 1) :
          (twoCut (turnArray T)).rank = (oneCut T).rank * (oneCut (turnArray (turnArray T))).rank := by
        have h1 := factor (twoCut T)
        rw [h] at h1
        obtain ⟨U,V,_,_,e,_,_⟩ := h1
        let P : Matrix A B K := Matrix.of fun i j => U (i,j) 0
        let Q : Matrix C D K := Matrix.of fun k l => V 0 (k,l)
        have x (a b c d) : T a b c d = P a b * Q c d := by
          have h := congrArg (fun M : Matrix (A × B) (C × D) K => M (a,b) (c,d)) e
          simpa [twoCut,Matrix.mul_apply,P,Q] using h
        obtain ⟨a,b,c,d,ne⟩ := ne
        rw [x] at ne
        obtain ⟨pn,qn⟩ := mul_ne_zero_iff.mp ne
        have each {E F G H : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype H]
            (Y : E → F → G → H → K) (M : Matrix E F K) (N : Matrix G H K)
            (v : ∀ i j k l, Y i j k l = M i j * N k l) (g h) (w : N g h ≠ 0) :
            (oneCut Y).rank = M.rank := by
          let B : Matrix (Fin 1) (G × H) K := Matrix.of fun _ t => N t.1 t.2
          have small : B.rank = 1 := le_antisymm
            (B.rank_le_card_height.trans_eq (Fintype.card_fin 1))
            (positive (M := B) 0 (g,h) w)
          have eq : oneCut Y = (M ⊗ₖ B).submatrix (Equiv.prodUnique E (Fin 1)).symm
              (Equiv.refl (F × G × H)) := by
            ext i j
            exact v i j.1 j.2.1 j.2.2
          rw [eq,Matrix.rank_submatrix,tensorRank,small,Nat.mul_one]
        have rest : twoCut (turnArray T) =
            (P.transpose ⊗ₖ Q).submatrix (Equiv.refl (B × C)) (Equiv.prodComm D A) := by
          ext i j
          exact x j.2 i.1 i.2 j.1
        rw [rest,Matrix.rank_submatrix,tensorRank,Matrix.rank_transpose,each T P Q x c d qn,
          each (turnArray (turnArray T)) Q P (fun i j k l => (x k l i j).trans (mul_comm _ _)) a b pn]
      obtain ⟨a,b,c,d,ne⟩ := hn
      have u := face (turnArray (turnArray X))
      have v := face (turnArray (turnArray (turnArray X)))
      rw [opposite] at u
      rw [opposite (turnArray X)] at v
      have f := productRule (turnArray X) ⟨b,c,d,a,ne⟩
      rw [opposite X] at f
      exact ⟨positive (M := oneCut X) a (b,c,d) ne,
        positive (M := oneCut (turnArray X)) b (c,d,a) ne,
        positive (M := oneCut (turnArray (turnArray X))) c (d,a,b) ne,
        positive (M := oneCut (turnArray (turnArray (turnArray X)))) d (a,b,c) ne,
        (oneCut X).rank_le_card_height.trans ha,(oneCut (turnArray X)).rank_le_card_height.trans hb,
        (oneCut (turnArray (turnArray X))).rank_le_card_height.trans hc,
        (oneCut (turnArray (turnArray (turnArray X)))).rank_le_card_height.trans hd,
        face X,u,face (turnArray X),v,productRule X ⟨a,b,c,d,ne⟩,f⟩
    exact general
  · have test (x : Shape) : passes x = true ↔ Fits 2 x := by
      rcases x with ⟨a,b,c,d,u,v⟩
      simp only [passes,Bool.and_eq_true,decide_eq_true_eq,Fits,and_assoc]
    have lift (x : Shape) : covered x = true → Fits 2 x → x ∈ catalogue := by
      intro h f
      simpa [covered,(test x).mpr f] using h
    rintro ⟨a,b,c,d,u,v⟩
    constructor
    · intro member
      have validate : catalogue.all passes = true := by decide
      exact (test _).mp (List.all_eq_true.mp validate _ member)
    · intro h
      have finiteCheck : ∀ a b c d : Fin 2, ∀ u v : Fin 4,
          covered (a.val+1,b.val+1,c.val+1,d.val+1,u.val+1,v.val+1) = true := by decide
      have ⟨pa,pb,pc,pd,sa,sb,sc,sd,i,_,j,_⟩ := h
      have up : 0 < u := Nat.pos_of_ne_zero fun e => by
        have h := i.1
        rw [e,mul_zero] at h
        exact pa.not_ge h
      have vp : 0 < v := Nat.pos_of_ne_zero fun e => by
        have h := j.1
        rw [e,mul_zero] at h
        exact pb.not_ge h
      have ub : u ≤ 4 := i.2.2.trans (Nat.mul_le_mul sa sb)
      have vb : v ≤ 4 := j.2.2.trans (Nat.mul_le_mul sb sc)
      have ans := finiteCheck ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ ⟨c-1,by omega⟩ ⟨d-1,by omega⟩
        ⟨u-1,by omega⟩ ⟨v-1,by omega⟩
      simp only [Nat.sub_add_cancel pa,Nat.sub_add_cancel pb,Nat.sub_add_cancel pc,
        Nat.sub_add_cancel pd,Nat.sub_add_cancel up,Nat.sub_add_cancel vp] at ans
      exact lift _ ans h
  · intro K _
    have check {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n Bool)
        (r : ℕ) (R : Fin r → m) (C : Fin r → n) (h : Pivots M R C) :
        (M.map (val K)).rank = r := by
      obtain ⟨covers,diag,tri⟩ := h
      let A := M.map (val K)
      let B := A.submatrix R C
      have lt : B.IsLowerTriangular := by
        intro i j ij
        change val K (M (R i) (C j)) = 0
        rw [tri i j ij]
        rfl
      have unit : ∀ i, B.diag i ≠ 0 := by
        intro i
        change val K (M (R i) (C i)) ≠ 0
        rw [diag]
        exact one_ne_zero
      have low := B.rank_mul_eq_right_of_isLowerTriangular (1 : Matrix (Fin r) (Fin r) K) lt unit
      rw [Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at low
      refine le_antisymm ?_ (low.ge.trans (A.rank_submatrix_le R C))
      have up : A.rank ≤ (A.submatrix R id).rank := by
        rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
        apply Submodule.finrank_mono
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        rcases covers i with z | ⟨k,w⟩
        · have hz : A.row i = 0 := by
            funext j
            change val K (M i j) = 0
            rw [z j]
            rfl
          rw [hz]
          exact Submodule.zero_mem _
        · apply Submodule.subset_span
          refine ⟨k,?_⟩
          funext j
          exact congrArg (val K) (w j).symm
      exact up.trans ((A.submatrix R id).rank_le_card_height.trans_eq (Fintype.card_fin r))
    have profileOf (tag a b c d u v : ℕ)
        (e0 : ((oneCut (pattern tag)).map (val K)).rank = a)
        (e1 : ((oneCut (turnArray (pattern tag))).map (val K)).rank = b)
        (e2 : ((oneCut (turnArray (turnArray (pattern tag)))).map (val K)).rank = c)
        (e3 : ((oneCut (turnArray (turnArray (turnArray (pattern tag))))).map (val K)).rank = d)
        (e4 : ((twoCut (pattern tag)).map (val K)).rank = u)
        (e5 : ((twoCut (turnArray (pattern tag))).map (val K)).rank = v) :
        profile (sample K tag) = (a,b,c,d,u,v) := by
      exact congrArg₂ Prod.mk e0 (congrArg₂ Prod.mk e1 (congrArg₂ Prod.mk e2
        (congrArg₂ Prod.mk e3 (congrArg₂ Prod.mk e4 e5))))
    have at111111 : profile (sample K 1) = (1,1,1,1,1,1) := by
      refine profileOf 1 1 1 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 1)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 1))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 1)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 1))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 1)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 1))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at112212 : profile (sample K 9) = (1,1,2,2,1,2) := by
      refine profileOf 9 1 1 2 2 1 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 9)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 9))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 9)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 9))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 9)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 9))) 2 ![(0,0),(0,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at121222 : profile (sample K 33) = (1,2,1,2,2,2) := by
      refine profileOf 33 1 2 1 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 33)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 33))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 33)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 33))))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 33)) 2 ![(0,0),(0,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 33))) 2 ![(0,0),(1,0)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at122121 : profile (sample K 65) = (1,2,2,1,2,1) := by
      refine profileOf 65 1 2 2 1 2 1 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 65)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 65))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 65)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 65))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 65)) 2 ![(0,0),(0,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 65))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at122222 : profile (sample K 129) = (1,2,2,2,2,2) := by
      refine profileOf 129 1 2 2 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 129)) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 129))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 129)))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 129))))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 129)) 2 ![(0,0),(0,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 129))) 2 ![(0,0),(1,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at211221 : profile (sample K 513) = (2,1,1,2,2,1) := by
      refine profileOf 513 2 1 1 2 2 1 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 513)) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 513))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 513)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 513))))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 513)) 2 ![(0,0),(1,0)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 513))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at212122 : profile (sample K 1025) = (2,1,2,1,2,2) := by
      refine profileOf 1025 2 1 2 1 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 1025)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 1025))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 1025)))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 1025))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 1025)) 2 ![(0,0),(1,0)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 1025))) 2 ![(0,0),(0,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at212222 : profile (sample K 2049) = (2,1,2,2,2,2) := by
      refine profileOf 2049 2 1 2 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 2049)) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 2049))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 2049)))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 2049))))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 2049)) 2 ![(0,0),(1,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 2049))) 2 ![(0,0),(0,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at221112 : profile (sample K 4097) = (2,2,1,1,1,2) := by
      refine profileOf 4097 2 2 1 1 1 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 4097)) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 4097))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 4097)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 4097))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 4097)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 4097))) 2 ![(0,0),(1,0)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at221222 : profile (sample K 8193) = (2,2,1,2,2,2) := by
      refine profileOf 8193 2 2 1 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 8193)) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 8193))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 8193)))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 8193))))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 8193)) 2 ![(0,0),(1,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 8193))) 2 ![(0,0),(1,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222122 : profile (sample K 16385) = (2,2,2,1,2,2) := by
      refine profileOf 16385 2 2 2 1 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 16385)) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 16385))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 16385)))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 16385))))) 1 ![0] ![(0,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 16385)) 2 ![(0,0),(1,1)] ![(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 16385))) 2 ![(0,0),(1,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222214 : profile (sample K 36873) = (2,2,2,2,1,4) := by
      refine profileOf 36873 2 2 2 2 1 4 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 36873)) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 36873))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 36873)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 36873))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 36873)) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 36873))) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(0,1),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222222 : profile (sample K 32769) = (2,2,2,2,2,2) := by
      refine profileOf 32769 2 2 2 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 32769)) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 32769))) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 32769)))) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 32769))))) 2 ![0,1] ![(0,0,0),(1,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 32769)) 2 ![(0,0),(1,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 32769))) 2 ![(0,0),(1,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222223 : profile (sample K 4105) = (2,2,2,2,2,3) := by
      refine profileOf 4105 2 2 2 2 2 3 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 4105)) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 4105))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 4105)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 4105))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 4105)) 2 ![(1,1),(0,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 4105))) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(1,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222224 : profile (sample K 24585) = (2,2,2,2,2,4) := by
      refine profileOf 24585 2 2 2 2 2 4 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 24585)) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 24585))) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 24585)))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 24585))))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 24585)) 2 ![(0,0),(1,1)] ![(0,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 24585))) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(1,1),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222232 : profile (sample K 577) = (2,2,2,2,3,2) := by
      refine profileOf 577 2 2 2 2 3 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 577)) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 577))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 577)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 577))))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 577)) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(1,0),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 577))) 2 ![(1,1),(0,0)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222233 : profile (sample K 1057) = (2,2,2,2,3,3) := by
      refine profileOf 1057 2 2 2 2 3 3 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 1057)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 1057))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 1057)))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 1057))))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 1057)) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(0,1),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 1057))) 3 ![(0,0),(0,1),(1,0)] ![(0,0),(0,1),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at222234 : profile (sample K 9283) = (2,2,2,2,3,4) := by
      refine profileOf 9283 2 2 2 2 3 4 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 9283)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 9283))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 9283)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 9283))))) 2 ![0,1] ![(0,0,0),(1,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 9283)) 3 ![(0,1),(1,1),(0,0)] ![(1,0),(0,1),(0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 9283))) 4 ![(0,1),(1,0),(1,1),(0,0)] ![(0,1),(1,1),(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at222241 : profile (sample K 33345) = (2,2,2,2,4,1) := by
      refine profileOf 33345 2 2 2 2 4 1 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 33345)) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 33345))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 33345)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 33345))))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 33345)) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(0,1),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 33345))) 1 ![(0,0)] ![(0,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at222242 : profile (sample K 10305) = (2,2,2,2,4,2) := by
      refine profileOf 10305 2 2 2 2 4 2 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 10305)) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 10305))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 10305)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 10305))))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 10305)) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(1,0),(1,1),(0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 10305))) 2 ![(0,0),(0,1)] ![(0,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    have at222243 : profile (sample K 10307) = (2,2,2,2,4,3) := by
      refine profileOf 10307 2 2 2 2 4 3 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 10307)) 2 ![0,1] ![(0,0,0),(0,1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 10307))) 2 ![0,1] ![(0,0,0),(1,0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 10307)))) 2 ![0,1] ![(0,0,0),(0,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 10307))))) 2 ![0,1] ![(0,0,0),(1,0,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 10307)) 4 ![(0,1),(1,0),(1,1),(0,0)] ![(1,0),(1,1),(0,1),(0,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 10307))) 3 ![(0,1),(1,1),(0,0)] ![(1,1),(0,0),(1,0)] (by simp only [Pivots,Prod.forall]; decide)
    have at222244 : profile (sample K 33825) = (2,2,2,2,4,4) := by
      refine profileOf 33825 2 2 2 2 4 4 ?_ ?_ ?_ ?_ ?_ ?_
      · exact check (oneCut (pattern 33825)) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (pattern 33825))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (pattern 33825)))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (oneCut (turnArray (turnArray (turnArray (pattern 33825))))) 2 ![0,1] ![(0,0,0),(0,1,0)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (pattern 33825)) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(0,1),(1,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
      · exact check (twoCut (turnArray (pattern 33825))) 4 ![(0,0),(0,1),(1,0),(1,1)] ![(0,0),(0,1),(1,0),(1,1)] (by simp only [Pivots,Prod.forall]; decide)
    intro p h
    simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,⟨0,0,0,0,one_ne_zero⟩,at111111⟩
    · exact ⟨9,⟨0,0,0,0,one_ne_zero⟩,at112212⟩
    · exact ⟨33,⟨0,0,0,0,one_ne_zero⟩,at121222⟩
    · exact ⟨65,⟨0,0,0,0,one_ne_zero⟩,at122121⟩
    · exact ⟨129,⟨0,0,0,0,one_ne_zero⟩,at122222⟩
    · exact ⟨513,⟨0,0,0,0,one_ne_zero⟩,at211221⟩
    · exact ⟨1025,⟨0,0,0,0,one_ne_zero⟩,at212122⟩
    · exact ⟨2049,⟨0,0,0,0,one_ne_zero⟩,at212222⟩
    · exact ⟨4097,⟨0,0,0,0,one_ne_zero⟩,at221112⟩
    · exact ⟨8193,⟨0,0,0,0,one_ne_zero⟩,at221222⟩
    · exact ⟨16385,⟨0,0,0,0,one_ne_zero⟩,at222122⟩
    · exact ⟨36873,⟨0,0,0,0,one_ne_zero⟩,at222214⟩
    · exact ⟨32769,⟨0,0,0,0,one_ne_zero⟩,at222222⟩
    · exact ⟨4105,⟨0,0,0,0,one_ne_zero⟩,at222223⟩
    · exact ⟨24585,⟨0,0,0,0,one_ne_zero⟩,at222224⟩
    · exact ⟨577,⟨0,0,0,0,one_ne_zero⟩,at222232⟩
    · exact ⟨1057,⟨0,0,0,0,one_ne_zero⟩,at222233⟩
    · exact ⟨9283,⟨0,0,0,0,one_ne_zero⟩,at222234⟩
    · exact ⟨33345,⟨0,0,0,0,one_ne_zero⟩,at222241⟩
    · exact ⟨10305,⟨0,0,0,0,one_ne_zero⟩,at222242⟩
    · exact ⟨10307,⟨0,0,0,0,one_ne_zero⟩,at222243⟩
    · exact ⟨33825,⟨0,0,0,0,one_ne_zero⟩,at222244⟩

end Binary

end SquareCutRank
