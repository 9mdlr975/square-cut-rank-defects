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
import SquareCutRank.RankLemmas

/-!
# The planar six-cut cone
For the rank inequalities we credit Cadney, Huber, Linden and Winter (2014)
and Song, Chen, Sun and Hu (2023). The finite construction covers each
coordinate separately, then adds six arrays after rounding up in bits.
-/

namespace SquareCutRank

open Matrix Real Set Filter Topology

open scoped Kronecker
open Rank

def Limiting (K : Type) [Field K] (x : CutProfile) :=
  ∃ p : ℕ → Ranks, (∀ n, Realized K (p n) ∧ ∀ i, 0 < p n i) ∧
    ∀ i, Tendsto (fun n => log (p n i)/(n:ℝ)) atTop (𝓝 (x i))

def rotate (x : Ranks) : Ranks := ![x 1,x 2,x 3,x 0,x 5,x 4]

def Bits (K : Type) [Field K] (x : Ranks) := Realized K (fun i => 2^x i)

def load (a b c d e f : ℕ) : Ranks :=
  ![a+d+e,a+b+f,b+c+e,c+d+f,b+d+e+f,a+c+e+f]

def tensor {K A B C D E F G H : Type} [Field K]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    A × E → B × F → C × G → D × H → K :=
  fun a b c d => X a.1 b.1 c.1 d.1 * Y a.2 b.2 c.2 d.2

def Hit (K : Type) [Field K] (x : Ranks) (i : Fin 6) :=
  ∃ y : Ranks, Bits K y ∧ y ≤ x ∧ y i = x i

theorem exact_six_cut_cone (K : Type) [Field K] :
    (∀ p : Ranks, Realized K p → (∀ i, 0 < p i) → Cone (fun i => log (p i))) ∧
    (∀ x : CutProfile, Cone x → ∃ p : Ranks, Realized K p ∧
      ∀ i, exp (x i) ≤ p i ∧ (p i:ℝ) < 12*exp (x i)) ∧
    (∀ x : CutProfile, Limiting K x ↔ Cone x) := by
  classical
  -- Select an actual column basis of AB|CD. The B slices of each
  -- selected column factor through the other balanced flattening.
  have crossing {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (X : A → B → C → D → K) :
      (oneCut X).rank ≤ (twoCut X).rank * (twoCut (turnArray X)).rank := by
    let U := twoCut X
    let V := twoCut (turnArray X)
    obtain ⟨J,f,inj,span,lin⟩ := exists_linearIndependent' K U.col
    let : Fintype J := Fintype.ofInjective f inj
    have count : Fintype.card J = U.rank := by
      rw [Matrix.rank_eq_finrank_span_cols,← span,finrank_span_eq_card lin]
    have col (cd : C × D) : U.col cd ∈ Submodule.span K (Set.range (U.col ∘ f)) :=
      span.symm ▸ Submodule.subset_span ⟨cd,rfl⟩
    choose g hg using fun cd => (Submodule.mem_span_range_iff_exists_fun K).mp (col cd)
    obtain ⟨P,Q,_,_,eq,_,_⟩ := factor V
    let M : Matrix A (J × Fin V.rank) K := Matrix.of fun a ij => Q ij.2 ((f ij.1).2,a)
    let N : Matrix (J × Fin V.rank) (B × C × D) K :=
      Matrix.of fun ij bcd => g bcd.2 ij.1 * P (bcd.1,(f ij.1).1) ij.2
    have fac : oneCut X = M*N := by
      apply Matrix.ext
      rintro a ⟨b,c,d⟩
      rw [Matrix.mul_apply,Fintype.sum_prod_type]
      change U.col (c,d) (a,b) = _
      rw [← hg,Finset.sum_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      change g (c,d) i * V (b,(f i).1) ((f i).2,a) = _
      conv_lhs => rw [eq]
      rw [Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [M,N,Matrix.of_apply]; ac_rfl
    rw [fac]
    refine (rank_mul_le_left M N).trans (M.rank_le_card_width.trans ?_)
    rw [Fintype.card_prod,count,Fintype.card_fin]
  have laws (p : Ranks) (h : Realized K p) (pos : ∀ i, 0 < p i) : Cone (fun i => log (p i)) := by
    refine ⟨fun i => Real.log_nonneg (by exact_mod_cast pos i),?_⟩
    have lin {a b c : ℕ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (h : a ≤ b*c) :
        log a ≤ log b+log c := by
      rw [← Real.log_mul (Nat.cast_pos.mpr pb).ne' (Nat.cast_pos.mpr pc).ne',← Nat.cast_mul]
      exact Real.log_le_log (Nat.cast_pos.mpr pa) (Nat.cast_le.mpr h)
    have pair {a b c : ℕ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (h : Bounds a b c) :
        Triangle (log a) (log b) (log c) :=
      ⟨lin pa pb pc h.1,lin pb pa pc h.2.1,lin pc pa pb h.2.2⟩
    obtain ⟨A,B,C,D,_,_,_,_,X,rfl⟩ := h
    have u := face (turnArray (turnArray X))
    have v := face (turnArray (turnArray (turnArray X)))
    have w := crossing (turnArray X)
    have a := crossing (turnArray (turnArray X))
    have b := crossing (turnArray (turnArray (turnArray X)))
    rw [opposite] at u
    rw [opposite (turnArray X)] at v
    rw [opposite X,Nat.mul_comm] at w
    rw [opposite X,opposite (turnArray X)] at a
    rw [opposite (turnArray X),opposite (turnArray (turnArray X)),opposite X,Nat.mul_comm] at b
    exact ⟨pair (pos 0) (pos 1) (pos 4) (face X),pair (pos 2) (pos 3) (pos 4) u,
      pair (pos 1) (pos 2) (pos 5) (face (turnArray X)),pair (pos 3) (pos 0) (pos 5) v,
      lin (pos 0) (pos 4) (pos 5) (crossing X),lin (pos 1) (pos 4) (pos 5) w,
      lin (pos 2) (pos 4) (pos 5) a,lin (pos 3) (pos 4) (pos 5) b⟩
  have addition {p q : Ranks} (hp : Realized K p) (hq : Realized K q) :
      Realized K (fun i => p i+q i) := by
    obtain ⟨A,B,C,D,_,_,_,_,X,rfl⟩ := hp
    obtain ⟨E,F,G,H,_,_,_,_,Y,rfl⟩ := hq
    exact ⟨_,_,_,_,_,_,_,_,blockSum X Y,funext (addCuts X Y)⟩
  have multOne {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C]
      [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
      (X : A → B → C → D → K) (Y : E → F → G → H → K) :
      (oneCut (tensor X Y)).rank = (oneCut X).rank * (oneCut Y).rank := by
    let col : (B × F) × (C × G) × (D × H) ≃ (B × C × D) × (F × G × H) :=
      ⟨fun p => ((p.1.1,p.2.1.1,p.2.2.1),(p.1.2,p.2.1.2,p.2.2.2)),
       fun p => ((p.1.1,p.2.1),(p.1.2.1,p.2.2.1),(p.1.2.2,p.2.2.2)),fun _ => rfl,fun _ => rfl⟩
    exact (Matrix.rank_submatrix (oneCut X ⊗ₖ oneCut Y) (Equiv.refl (A×E)) col).trans
      (tensorRank _ _)
  have multTwo {A B C D E F G H : Type} [Fintype A] [Fintype B] [Fintype C]
      [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
      (X : A → B → C → D → K) (Y : E → F → G → H → K) :
      (twoCut (tensor X Y)).rank = (twoCut X).rank * (twoCut Y).rank := by
    let flip := fun A B C D : Type => (show (A × C) × (B × D) ≃ (A × B) × (C × D) from
      ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),
       fun _ => rfl,fun _ => rfl⟩)
    exact (Matrix.rank_submatrix (twoCut X ⊗ₖ twoCut Y) (flip A B E F) (flip C D G H)).trans
      (tensorRank _ _)
  have times {p q : Ranks} (hp : Bits K p) (hq : Bits K q) : Bits K (fun i => p i+q i) := by
    obtain ⟨A,B,C,D,_,_,_,_,X,hX⟩ := hp
    obtain ⟨E,F,G,H,_,_,_,_,Y,hY⟩ := hq
    refine ⟨A×E,B×F,C×G,D×H,inferInstance,inferInstance,inferInstance,inferInstance,tensor X Y,?_⟩
    have rot {A B C D E F G H : Type} (T : A → B → C → D → K) (U : E → F → G → H → K) :
        turnArray (tensor T U) = tensor (turnArray T) (turnArray U) := rfl
    have vals (i : Fin 6) : rawRanks (tensor X Y) i = rawRanks X i * rawRanks Y i := by
      unfold rawRanks
      simp only [rot,multOne,multTwo]
      fin_cases i <;> rfl
    funext i
    rw [vals,hX,hY,pow_add]
  have turn {p : Ranks} (hp : Bits K p) : Bits K (rotate p) := by
    obtain ⟨A,B,C,D,_,_,_,_,X,hX⟩ := hp
    refine ⟨B,C,D,A,inferInstance,inferInstance,inferInstance,inferInstance,turnArray X,?_⟩
    have eq : rawRanks (turnArray X) = rotate (rawRanks X) := by
      have cyc : turnArray (turnArray (turnArray (turnArray X))) = X := rfl
      simp [rawRanks,rotate,cyc,opposite]
    rw [eq,hX]
    funext i; fin_cases i <;> rfl
  have pick {A B : Type} [Fintype A] [Fintype B] (M : Matrix A B K) (n : ℕ)
      (f : Fin n → A) (g : Fin n → B) (card : Fintype.card A = n)
      (eq : ∀ i j, M (f i) (g j) = if i=j then 1 else 0) : M.rank = n := by
    have sub : M.submatrix f g = 1 := by
      ext i j; rw [Matrix.submatrix_apply,Matrix.one_apply]; exact eq i j
    have le := M.rank_submatrix_le f g
    rw [sub,Matrix.rank_one,Fintype.card_fin] at le
    exact le_antisymm (M.rank_le_card_height.trans_eq card) le
  have side (n : ℕ) : Bits K ![n,n,0,0,0,n] := by
    let r := 2^n
    let z : Fin r := ⟨0,by unfold r; positivity⟩
    let X : Fin r → Fin r → Fin 1 → Fin 1 → K := fun a b _ _ => if a=b then 1 else 0
    refine ⟨Fin r,Fin r,Fin 1,Fin 1,inferInstance,inferInstance,inferInstance,inferInstance,X,?_⟩
    funext i
    fin_cases i
    · exact pick (oneCut X) r id (fun j => (j,0,0)) (Fintype.card_fin _) (fun _ _ => rfl)
    · exact pick (oneCut (turnArray X)) r id (fun j => (0,0,j)) (Fintype.card_fin _)
        (fun i j => by
          change (if j=i then (1:K) else 0) = if i=j then 1 else 0
          by_cases e : i=j <;> simp [e,Ne.symm])
    · exact pick (oneCut (turnArray (turnArray X))) 1 id (fun _ => (0,z,z)) (Fintype.card_fin _)
        (fun i j => by
          change (if z=z then (1:K) else 0) = if i=j then 1 else 0
          simp [Subsingleton.elim i j])
    · exact pick (oneCut (turnArray (turnArray (turnArray X)))) 1 id (fun _ => (z,z,0)) (Fintype.card_fin _)
        (fun i j => by
          change (if z=z then (1:K) else 0) = if i=j then 1 else 0
          simp [Subsingleton.elim i j])
    · change (twoCut X).rank = 1
      rw [← Matrix.rank_transpose]
      exact pick (twoCut X).transpose 1 (fun _ => (0,0)) (fun _ => (z,z)) (by simp)
        (fun i j => by
          change (if z=z then (1:K) else 0) = if i=j then 1 else 0
          simp [Subsingleton.elim i j])
    · exact pick (twoCut (turnArray X)) r (fun j => (j,0)) (fun j => (0,j)) (by simp)
        (fun i j => by
          change (if j=i then (1:K) else 0) = if i=j then 1 else 0
          by_cases e : i=j <;> simp [e,Ne.symm])
  have diagonal (n : ℕ) : Bits K ![n,0,n,0,n,n] := by
    let r := 2^n
    let z : Fin r := ⟨0,by unfold r; positivity⟩
    let X : Fin r → Fin 1 → Fin r → Fin 1 → K := fun a _ c _ => if a=c then 1 else 0
    refine ⟨Fin r,Fin 1,Fin r,Fin 1,inferInstance,inferInstance,inferInstance,inferInstance,X,?_⟩
    funext i
    fin_cases i
    · exact pick (oneCut X) r id (fun j => (0,j,0)) (Fintype.card_fin _) (fun _ _ => rfl)
    · exact pick (oneCut (turnArray X)) 1 id (fun _ => (z,0,z)) (Fintype.card_fin _)
        (fun i j => by
          change (if z=z then (1:K) else 0) = if i=j then 1 else 0
          simp [Subsingleton.elim i j])
    · exact pick (oneCut (turnArray (turnArray X))) r id (fun j => (0,j,0)) (Fintype.card_fin _)
        (fun i j => by
          change (if j=i then (1:K) else 0) = if i=j then 1 else 0
          by_cases e : i=j <;> simp [e,Ne.symm])
    · exact pick (oneCut (turnArray (turnArray (turnArray X)))) 1 id (fun _ => (z,0,z)) (Fintype.card_fin _)
        (fun i j => by
          change (if z=z then (1:K) else 0) = if i=j then 1 else 0
          simp [Subsingleton.elim i j])
    · exact pick (twoCut X) r (fun j => (j,0)) (fun j => (j,0)) (by simp) (fun _ _ => rfl)
    · exact pick (twoCut (turnArray X)) r (fun j => (0,j)) (fun j => (0,j)) (by simp)
        (fun i j => by
          change (if j=i then (1:K) else 0) = if i=j then 1 else 0
          by_cases e : i=j <;> simp [e,Ne.symm])
  have graph (a b c d e f : ℕ) : Bits K (load a b c d e f) := by
    have ready := times (times (times (times (times (side a) (turn (turn (turn (side b)))))
      (turn (turn (side c)))) (turn (side d))) (diagonal e)) (turn (diagonal f))
    convert ready using 1
    funext i
    fin_cases i <;> simp [load,rotate]
  have packStar (a b c d u v : ℕ)
      (ab : a ≤ b+u) (cd : u ≤ c+d) (ad : a ≤ d+v) (both : a ≤ u+v) :
      ∃ p q r, p+q+r = a ∧ p ≤ b ∧ r ≤ c ∧ q ≤ d ∧ q+r ≤ u ∧ p+r ≤ v := by
    let p := min b (min a v)
    let q := min d (a-p)
    have pb : p ≤ b := min_le_left _ _
    have pa : p ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have pv : p ≤ v := (min_le_right _ _).trans (min_le_right _ _)
    have qa : q ≤ a-p := min_le_right _ _
    have qd : q ≤ d := min_le_left _ _
    have e : a ≤ p+u := by
      unfold p; rw [← min_add_add_right,← min_add_add_right]
      exact le_min ab (le_min (Nat.le_add_right _ _) (by omega))
    have f : a ≤ q+v := by
      unfold q; rw [← min_add_add_right]
      exact le_min ad (by omega)
    have g : a ≤ p+c+d := by omega
    have k : a ≤ p+q+c := by
      unfold q; rw [← min_add_add_left,← min_add_add_right]
      exact le_min (by omega) (by omega)
    refine ⟨p,q,a-p-q,?_,pb,?_,qd,?_,?_⟩ <;> omega
  have star (x : Ranks) (hx : Region x) : Hit K x 0 := by
    obtain ⟨a,b,_,d,e,_⟩ := hx
    obtain ⟨p,q,r,total,pb,rc,qd,u,v⟩ := packStar _ _ _ _ _ _ a.1 b.2.2 d.2.1 e
    refine ⟨_,graph p 0 0 q r 0,?_,by simpa [load] using total⟩
    intro i
    fin_cases i
    · simpa [load] using total.le
    · simpa [load] using pb
    · simpa [load] using rc
    · simpa [load] using qd
    · simpa [load] using u
    · simpa [load] using v
  -- The transport plan on AB|CD uses exactly u labels. Matching the
  -- required A and D marginals leaves at most v diagonal labels.
  have plan (a b c d u v : ℕ) (ab : u ≤ a+b) (cd : u ≤ c+d)
      (bc : b ≤ c+v) (cb : c ≤ b+v) :
      ∃ j k p q, k+p ≤ a ∧ j+q ≤ b ∧ j+p ≤ c ∧ k+q ≤ d ∧ j+k+p+q = u ∧ p+q ≤ v := by
    let e := u-b
    let f := u-c
    have ea : e ≤ a := by omega
    have fd : f ≤ d := by omega
    have eu : e ≤ u := Nat.sub_le _ _
    have fu : f ≤ u := Nat.sub_le _ _
    have eb : u ≤ e+b := by omega
    have fc : u ≤ f+c := by omega
    have ef : e ≤ f+v := by omega
    have fe : f ≤ e+v := by omega
    rcases le_total e f with h|h
    · exact ⟨u-f,e,0,f-e,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨u-e,f,e-f,0,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have band (x : Ranks) (hx : Region x) : Hit K x 4 := by
    obtain ⟨a,b,c,_⟩ := hx
    obtain ⟨j,k,p,q,i,l,o,m,u,v⟩ := plan _ _ _ _ _ _ a.2.2 b.2.2 c.1 c.2.1
    refine ⟨_,graph 0 j 0 k p q,?_,by simpa [load] using u⟩
    intro z
    fin_cases z
    · simpa [load] using i
    · simpa [load] using l
    · simpa [load] using o
    · simpa [load] using m
    · simpa [load] using u.le
    · simpa [load] using v
  have turnReg (x : Ranks) (hx : Region x) : Region (rotate x) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := hx
    refine ⟨c,d,b,a,?_,?_,?_,?_⟩ <;> simp only [rotate] <;> first
      | exact f.trans_eq (Nat.add_comm _ _)
      | exact g.trans_eq (Nat.add_comm _ _)
      | exact h.trans_eq (Nat.add_comm _ _)
      | exact e.trans_eq (Nat.add_comm _ _)
  have back {x : Ranks} (i j : Fin 6) (h : ∀ z, rotate z i=z j)
      (w : Hit K (rotate x) i) : Hit K x j := by
    obtain ⟨y,b,le,r⟩ := w
    have mono : Monotone rotate := by
      intro a b hab n
      fin_cases n
      · exact hab 1
      · exact hab 2
      · exact hab 3
      · exact hab 0
      · exact hab 5
      · exact hab 4
    have four (a : Ranks) : rotate (rotate (rotate (rotate a))) = a := by
      funext n; fin_cases n <;> rfl
    refine ⟨_,turn (turn (turn b)),(mono (mono (mono le))).trans_eq (four x),?_⟩
    rw [← h (rotate (rotate (rotate y))),four,r,h x]
  have cover (x : Ranks) (hx : Region x) (i : Fin 6) : Hit K x i := by
    have p := turnReg _ hx
    have q := turnReg _ p
    have r := turnReg _ q
    fin_cases i
    · exact star _ hx
    · exact back 0 1 (fun _ => rfl) (star _ p)
    · exact back 1 2 (fun _ => rfl) (back 0 1 (fun _ => rfl) (star _ q))
    · exact back 2 3 (fun _ => rfl) (back 1 2 (fun _ => rfl) (back 0 1 (fun _ => rfl) (star _ r)))
    · exact band _ hx
    · exact back 4 5 (fun _ => rfl) (band _ p)
  have encode (x : Ranks) (hx : Region x) :
      ∃ p : Ranks, Realized K p ∧ ∀ i, 2^x i ≤ p i ∧ p i ≤ 6*2^x i := by
    choose y b l e using fun i => show ∃ z, Bits K z ∧ z ≤ x ∧ z i=x i from cover x hx i
    let row := fun j : Fin 6 => fun i => 2^y j i
    have realizable (s : Finset (Fin 6)) (ne : s.Nonempty) :
        Realized K (fun i => ∑ j ∈ s, row j i) := by
      induction s using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty ne).elim
      | @insert a s n ih =>
        by_cases h : s.Nonempty
        · simp only [Finset.sum_insert n]
          exact addition (b a) (ih h)
        rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp only [Finset.sum_insert (Finset.notMem_empty _),Finset.sum_empty,add_zero]
        exact b a
    refine ⟨_,realizable Finset.univ Finset.univ_nonempty,fun i => ?_⟩
    constructor
    · have t := Finset.single_le_sum (f := fun j => row j i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      unfold row at *
      rw [e] at t
      exact t
    · have t := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (l j i))
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using t
  have mapReg {A B : Type} [LE A] [Add A] [LE B] [Add B] (f : A → B)
      (tr : ∀ a b c, a ≤ b+c → f a ≤ f b + f c) {x : Fin 6 → A} (h : Region x) :
      Region (fun i => f (x i)) := by
    have triangle {a b c : A} (g : Triangle a b c) : Triangle (f a) (f b) (f c) :=
      ⟨tr _ _ _ g.1,tr _ _ _ g.2.1,tr _ _ _ g.2.2⟩
    obtain ⟨a,b,c,d,i,j,k,l⟩ := h
    exact ⟨triangle a,triangle b,triangle c,triangle d,tr _ _ _ i,tr _ _ _ j,tr _ _ _ k,tr _ _ _ l⟩
  -- Ceiling in bits preserves all the subadditive inequalities.
  have approx (x : CutProfile) (h : Cone x) :
      ∃ p : Ranks, Realized K p ∧ ∀ i, exp (x i) ≤ p i ∧ (p i:ℝ) < 12*exp (x i) := by
    have lp : 0 < log 2 := Real.log_pos (by norm_num)
    let k := fun a : ℝ => ⌈a/log 2⌉₊
    have round : Region (fun i => k (x i)) := by
      refine mapReg k ?_ h.2
      intro a b c le
      unfold k
      exact (Nat.ceil_mono (div_le_div_of_nonneg_right le lp.le)).trans
        (by rw [add_div]; exact Nat.ceil_add_le _ _)
    obtain ⟨p,ok,b⟩ := encode _ round
    refine ⟨p,ok,fun i => ?_⟩
    have l : x i/log 2 ≤ (k (x i):ℝ) := Nat.le_ceil _
    have u : (k (x i):ℝ) < x i/log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg (h.1 i) lp.le)
    rw [div_le_iff₀ lp] at l
    have g : (k (x i):ℝ)*log 2 < x i+log 2 := by
      have e := mul_lt_mul_of_pos_right u lp
      rw [add_mul,div_mul_cancel₀ _ lp.ne',one_mul] at e
      exact e
    have left : (2:ℝ)^(k (x i)) ≤ p i := by exact_mod_cast (b i).1
    have right : (p i:ℝ) ≤ 6*(2:ℝ)^(k (x i)) := by exact_mod_cast (b i).2
    have el := Real.exp_le_exp.mpr l
    have eu := Real.exp_lt_exp.mpr g
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at el
    rw [Real.exp_nat_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at eu
    exact ⟨el.trans left,by linarith only [right,eu]⟩
  refine ⟨laws,approx,?_⟩
  intro x
  constructor
  · rintro ⟨p,ok,lim⟩
    have good (n : ℕ) := laws (p n) (ok n).1 (ok n).2
    have nonneg (i : Fin 6) : 0 ≤ x i := by
      apply ge_of_tendsto (lim i)
      exact Eventually.of_forall fun n => div_nonneg ((good n).1 i) (Nat.cast_nonneg _)
    let y := fun (n : ℕ) (i : Fin 6) => log (p n i)
    have tr (i j k : Fin 6) (h : ∀ n, y n i ≤ y n j+y n k) : x i ≤ x j+x k := by
      refine le_of_tendsto_of_tendsto (lim i) ((lim j).add (lim k)) ?_
      exact Eventually.of_forall fun n => by
        change y n i / n ≤ y n j / n + y n k / n
        rw [← add_div]
        exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)
    have f (i j k : Fin 6) (h : ∀ n, Triangle (y n i) (y n j) (y n k)) : Triangle (x i) (x j) (x k) :=
      ⟨tr _ _ _ (fun n => (h n).1),tr _ _ _ (fun n => (h n).2.1),tr _ _ _ (fun n => (h n).2.2)⟩
    have g (n) : Region (y n) := (good n).2
    exact ⟨nonneg,f 0 1 4 (fun n => (g n).1),f 2 3 4 (fun n => (g n).2.1),
      f 1 2 5 (fun n => (g n).2.2.1),f 3 0 5 (fun n => (g n).2.2.2.1),
      tr 0 4 5 (fun n => (g n).2.2.2.2.1),tr 1 4 5 (fun n => (g n).2.2.2.2.2.1),
      tr 2 4 5 (fun n => (g n).2.2.2.2.2.2.1),tr 3 4 5 (fun n => (g n).2.2.2.2.2.2.2)⟩
  · intro hx
    have scaled (n : ℕ) : Cone (fun i => (n:ℝ)*x i) := by
      refine ⟨fun i => mul_nonneg (Nat.cast_nonneg _) (hx.1 i),mapReg ((n:ℝ)*·) ?_ hx.2⟩
      intro a b c h
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    choose p ok b using fun n => approx _ (scaled n)
    have pos (n : ℕ) (i : Fin 6) : 0 < (p n i:ℝ) := (Real.exp_pos _).trans_le (b n i).1
    refine ⟨p,fun n => ⟨ok n,fun i => Nat.cast_pos.mp (pos n i)⟩,?_⟩
    intro i
    have z : Tendsto (fun n : ℕ => log 12 / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have lower : Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i)) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower
      (show Tendsto (fun n : ℕ => log 12 / n + x i) atTop (𝓝 (x i)) by
        simpa only [zero_add] using z.add lower) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have a := Real.log_le_log (Real.exp_pos _) (b n i).1
      rw [Real.log_exp,mul_comm] at a
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr a
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have a := Real.log_le_log (pos n i) (b n i).2.le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at a
      have u : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      simpa only [add_div,mul_div_cancel_left₀ _ u.ne'] using div_le_div_of_nonneg_right a u.le

end SquareCutRank
