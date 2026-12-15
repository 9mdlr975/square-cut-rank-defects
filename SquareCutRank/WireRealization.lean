import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SquareCutRank.RankLemmas

/-!
# Wire arrays
Two equality constraints give both orientations of a matching. With three
summands in dimension four, replacing a repeated matching by one side
strictly increases the spectral defect.
-/

namespace SquareCutRank

open Real Matrix

open Rank
open scoped Classical

noncomputable def logRanks (r : Fin 6 → ℕ) : Fin 6 → ℝ := fun i => log (r i)

noncomputable def wirePrice {K A B C D : Type} [Field K] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (X : A → B → C → D → K) :=
  squarePrice (logRanks (rawRanks X))

noncomputable def packedProfile (L v : ℝ) : Fin 6 → ℝ :=
  ![max 0 (v-L),max 0 (v-L),min L v,min L v,0,v]

noncomputable def tripleDefect {K A B C D E F G H I J M N : Type} [Field K]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
    [Fintype H] [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) (Z : I → J → M → N → K) : ℝ :=
  wirePrice (blockSum (blockSum X Y) Z) - 2*log (exp (wirePrice X/2)+exp (wirePrice Y/2)+exp (wirePrice Z/2))

theorem wire_realization_and_three_input_separation (K : Type) [Field K] :
    (∀ m n : ℕ, 0 < m → 0 < n →
      rawRanks (wireTensor K m n) = ![m,m,n,n,1,m*n]) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      rawRanks (turnArray (wireTensor K m n)) = ![m,n,n,m,m*n,1]) ∧
    (∀ (L v : ℝ) (m n d : ℕ), 0 ≤ v → v ≤ 2*L →
      (m : ℝ) = exp (max 0 (v-L)) → (n : ℝ) = exp (min L v) → (d : ℝ) = exp L →
      m ≤ d ∧ n ≤ d ∧ logRanks (rawRanks (wireTensor K m n)) = packedProfile L v ∧
      logRanks (rawRanks (turnedWire K d)) = ![L,L,L,L,2*L,0] ∧
      logRanks (rawRanks (blockSum (wireTensor K m n) (turnedWire K d))) =
        (fun i => log (exp (packedProfile L v i)+exp (![L,L,L,L,2*L,0] i)))) ∧
    tripleDefect (wireTensor K 4 4) (turnedWire K 4) (wireTensor K 4 4) =
      tripleDefect (wireTensor K 4 4) (turnedWire K 4) (turnedWire K 4) ∧
    tripleDefect (wireTensor K 4 4) (turnedWire K 4) (wireTensor K 1 4) -
      tripleDefect (wireTensor K 4 4) (turnedWire K 4) (wireTensor K 4 4) =
        log (27/25) - (√2-1)*log (33/28) ∧
    tripleDefect (wireTensor K 4 4) (turnedWire K 4) (wireTensor K 4 4) <
      tripleDefect (wireTensor K 4 4) (turnedWire K 4) (wireTensor K 1 4) := by
  classical
  have first (m n : ℕ) (hn : 0 < n) : (oneCut (wireTensor K m n)).rank = m := by
    let j : Fin n := ⟨0,hn⟩
    let M := oneCut (wireTensor K m n)
    have eq : M.submatrix id (fun a => (a,j,j)) = 1 := by
      ext a b
      simp [M,oneCut,cubeMatrix,wireTensor,Matrix.one_apply]
    have le := M.rank_submatrix_le id (fun a => (a,j,j))
    rw [eq,Matrix.rank_one,Fintype.card_fin] at le
    exact le_antisymm (M.rank_le_card_height.trans (Fintype.card_fin _).le) le
  have second (m n : ℕ) (hn : 0 < n) : (oneCut (turnArray (wireTensor K m n))).rank = m := by
    let j : Fin n := ⟨0,hn⟩
    let M := oneCut (turnArray (wireTensor K m n))
    have eq : M.submatrix id (fun a => (j,j,a)) = 1 := by
      ext a b
      simp [M,oneCut,cubeMatrix,turnArray,wireTensor,Matrix.one_apply,eq_comm]
    have le := M.rank_submatrix_le id (fun a => (j,j,a))
    rw [eq,Matrix.rank_one,Fintype.card_fin] at le
    exact le_antisymm (M.rank_le_card_height.trans (Fintype.card_fin _).le) le
  have low (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      (twoCut (wireTensor K m n)).rank = 1 := by
    let M := twoCut (wireTensor K m n)
    let w (q : ℕ) (ij : Fin q × Fin q) : K := if ij.1 = ij.2 then 1 else 0
    have eq : M = Matrix.vecMulVec (w m) (w n) := by
      apply Matrix.ext
      rintro ⟨a,b⟩ ⟨c,d⟩
      by_cases ab : a=b <;> by_cases cd : c=d <;>
        simp [M,twoCut,wireTensor,w,Matrix.vecMulVec_apply,ab,cd]
    let i : Fin m := ⟨0,hm⟩
    let j : Fin n := ⟨0,hn⟩
    have pos : 0 < M.rank := positive (M := M) (i,i) (j,j)
      (by simp [M,twoCut,wireTensor])
    change M.rank = 1
    exact le_antisymm (eq.symm ▸ Matrix.rank_vecMulVec_le (w m) (w n)) pos
  have high (m n : ℕ) :
      (twoCut (turnArray (wireTensor K m n))).rank = m*n := by
    have eq : twoCut (turnArray (wireTensor K m n)) =
        (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) K).submatrix
          (Equiv.refl _) (Equiv.prodComm _ _) := by
      apply Matrix.ext
      rintro ⟨b,c⟩ ⟨d,a⟩
      simp [twoCut,turnArray,wireTensor,Matrix.one_apply,Prod.ext_iff,eq_comm]
    rw [eq,Matrix.rank_submatrix,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have twice (m n : ℕ) : turnArray (turnArray (wireTensor K m n)) = wireTensor K n m := by
    funext c d a b
    simp [turnArray,wireTensor,and_comm]
  have xs (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      rawRanks (wireTensor K m n) = ![m,m,n,n,1,m*n] := by
    unfold rawRanks
    rw [twice, first m n hn, second m n hn, first n m hm, second n m hm, low m n hm hn, high]
  have rotatedRanks (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      rawRanks (turnArray (wireTensor K m n)) = ![m,n,n,m,m*n,1] := by
    unfold rawRanks
    simp only [twice,first n m hm,first m n hn,second n m hm,second m n hn,low n m hn hm,high]
  have ys (n : ℕ) (hn : 0 < n) :
      rawRanks (turnedWire K n) = ![n,n,n,n,n^2,1] := by
    rw [turnedWire,rotatedRanks n n hn hn,pow_two]
  have block (L v : ℝ) (m n d : ℕ) (hv : 0 ≤ v) (vl : v ≤ 2*L)
      (em : (m:ℝ) = exp (max 0 (v-L))) (en : (n:ℝ) = exp (min L v)) (ed : (d:ℝ) = exp L) :
      m ≤ d ∧ n ≤ d ∧ logRanks (rawRanks (wireTensor K m n)) = packedProfile L v ∧
      logRanks (rawRanks (turnedWire K d)) = ![L,L,L,L,2*L,0] ∧
      logRanks (rawRanks (blockSum (wireTensor K m n) (turnedWire K d))) =
        (fun i => log (exp (packedProfile L v i)+exp (![L,L,L,L,2*L,0] i))) := by
    have m0 : 0 < m := Nat.cast_pos.mp (em.symm ▸ Real.exp_pos _)
    have n0 : 0 < n := Nat.cast_pos.mp (en.symm ▸ Real.exp_pos _)
    have d0 : 0 < d := Nat.cast_pos.mp (ed.symm ▸ Real.exp_pos _)
    have eq : max 0 (v-L)+min L v = v := by
      rcases le_total L v with e|e
      · rw [max_eq_right (sub_nonneg.mpr e), min_eq_left e, sub_add_cancel]
      · rw [max_eq_left (sub_nonpos.mpr e), min_eq_right e, zero_add]
    have x := xs m n m0 n0
    have y := ys d d0
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply Nat.cast_le (α := ℝ) |>.mp
      rw [em,ed,Real.exp_le_exp]
      exact max_le (by linarith only [hv,vl]) (by linarith only [vl])
    · apply Nat.cast_le (α := ℝ) |>.mp
      rw [en,ed,Real.exp_le_exp]
      exact min_le_left _ _
    · rw [x]
      funext i
      fin_cases i <;> simp [logRanks,packedProfile,em,en,← Real.exp_add,eq]
    · rw [y]
      funext i
      fin_cases i <;> simp [logRanks,ed,pow_two,← Real.exp_add,two_mul]
    · funext i
      rw [logRanks,addCuts,x,y,Nat.cast_add]
      fin_cases i <;> simp [packedProfile,em,en,ed,pow_two,← Real.exp_add,eq,two_mul]
  refine ⟨xs,rotatedRanks,block,?_⟩
  let X := wireTensor K 4 4
  let Y := turnedWire K 4
  let Z := wireTensor K 1 4
  let t : ℝ := √2-1
  have rx : rawRanks X = ![4,4,4,4,1,16] := xs 4 4 (by decide) (by decide)
  have ry : rawRanks Y = ![4,4,4,4,16,1] := ys 4 (by decide)
  have rz : rawRanks Z = ![1,1,4,4,1,4] := xs 1 4 (by decide) (by decide)
  have stackX : rawRanks (blockSum (blockSum X Y) X) = ![12,12,12,12,18,33] := by
    funext i
    rw [addCuts,addCuts,rx,ry]
    fin_cases i <;> rfl
  have stackY : rawRanks (blockSum (blockSum X Y) Y) = ![12,12,12,12,33,18] := by
    funext i
    rw [addCuts,addCuts,rx,ry]
    fin_cases i <;> rfl
  have stackZ : rawRanks (blockSum (blockSum X Y) Z) = ![9,9,12,12,18,21] := by
    funext i
    rw [addCuts,addCuts,rx,ry,rz]
    fin_cases i <;> rfl
  have l4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have l16 : log 16 = 2*log 4 := by
    rw [show (16:ℝ) = 4^2 by norm_num,Real.log_pow]; norm_num
  have ex : exp (wirePrice X/2) = 4 := by
    have p : wirePrice X = 2*log 4 := by
      rw [wirePrice,rx]
      norm_num [squarePrice,siteSum,s,SquareCutRank.t,logRanks,l16]
      ring
    rw [p,mul_div_cancel_left₀ _ two_ne_zero,Real.exp_log (by norm_num)]
  have ey : exp (wirePrice Y/2) = 4 := by
    have p : wirePrice Y = 2*log 4 := by
      rw [wirePrice,ry]
      norm_num [squarePrice,siteSum,s,SquareCutRank.t,logRanks,l16]
      ring
    rw [p,mul_div_cancel_left₀ _ two_ne_zero,Real.exp_log (by norm_num)]
  have ez : exp (wirePrice Z/2) = 2 := by
    have p : wirePrice Z = 2*log 2 := by
      rw [wirePrice,rz]
      norm_num [squarePrice,siteSum,s,SquareCutRank.t,logRanks,l4]
      ring
    rw [p,mul_div_cancel_left₀ _ two_ne_zero,Real.exp_log (by norm_num)]
  have same : tripleDefect X Y X = tripleDefect X Y Y := by
    rw [tripleDefect,tripleDefect,ex,ey,wirePrice,wirePrice,stackX,stackY]
    norm_num [squarePrice,siteSum,s,SquareCutRank.t,logRanks,add_comm]
  have diff : tripleDefect X Y Z - tripleDefect X Y X = log (27/25)-t*log (33/28) := by
    have e : log (27/25) = log 9 + log 12 - 2*log 10 := by
      have h : (27/25:ℝ) = 9 * 12 / (10^2) := by norm_num
      rw [h,Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    have f : log (33/28) = log 33 + log 9 - log 21 - log 12 := by
      have h : (33/28:ℝ) = 33*9/21/12 := by norm_num
      rw [h,Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    rw [tripleDefect,tripleDefect,ex,ey,ez,wirePrice,wirePrice,stackZ,stackX,e,f]
    norm_num [squarePrice,siteSum,s,SquareCutRank.t,logRanks,t]
    ring
  have gain : t*log (33/28) < log (27/25) := by
    have h := Real.log_lt_log (by positivity : (0:ℝ) < (33/28)^5)
      (show (33/28:ℝ)^5 < (27/25)^12 by norm_num)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    have t' : t ≤ 5/12 := by
      unfold t
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 17/12)).mpr
        (by norm_num)]
    linarith only [h,mul_le_mul_of_nonneg_right t' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 33/28))]
  exact ⟨same,diff,sub_pos.mp (diff.symm ▸ sub_pos.mpr gain)⟩

theorem valid_wire (K : Type) [Field K] (n i j : ℕ) (ip : 0 < i) (jp : 0 < j) (il : i ≤ n) (jl : j ≤ n) :
    ValidArray n (pack (wireTensor K i j)) ∧ ValidArray n (pack (turnArray (wireTensor K i j))) := by
  have ne : wireTensor K i j ⟨0,ip⟩ ⟨0,ip⟩ ⟨0,jp⟩ ⟨0,jp⟩ ≠ 0 := by simp [wireTensor]
  constructor
  · change ValidInput n (wireTensor K i j)
    refine ⟨⟨_,_,_,_,ne⟩,?_⟩
    simp only [Fintype.card_fin]
    exact ⟨il,il,jl,jl⟩
  change ValidInput n (turnArray (wireTensor K i j))
  refine ⟨⟨⟨0,ip⟩,⟨0,jp⟩,⟨0,jp⟩,⟨0,ip⟩,ne⟩,?_⟩
  simp only [Fintype.card_fin]
  exact ⟨il,jl,jl,il⟩

theorem realize_full_wire (K : Type) [Field K] (n : ℕ) (p : 0 < n) (x : CutProfile) (hx : FullWire (log n) x) :
    ∃ T : Array4 K, (ValidArray n T ∧ WireArray n T) ∧ logProfile T = x := by
  obtain ⟨xs,rotatedRanks,_⟩ := wire_realization_and_three_input_separation K
  have one (i j : ℕ) (ip : 0 < i) (jp : 0 < j) :
      logProfile (pack (wireTensor K i j)) = ![log i,log i,log j,log j,0,log i+log j] := by
    change (fun k => log (rawRanks (wireTensor K i j) k)) = _
    rw [xs _ _ ip jp]
    funext k
    fin_cases k <;> simp [Real.log_mul (Nat.cast_pos.mpr ip).ne' (Nat.cast_pos.mpr jp).ne']
  have two (i j : ℕ) (ip : 0 < i) (jp : 0 < j) :
      logProfile (pack (turnArray (wireTensor K i j))) = ![log i,log j,log j,log i,log i+log j,0] := by
    change (fun k => log (rawRanks (turnArray (wireTensor K i j)) k)) = _
    rw [rotatedRanks _ _ ip jp]
    funext k
    fin_cases k <;> simp [Real.log_mul (Nat.cast_pos.mpr ip).ne' (Nat.cast_pos.mpr jp).ne']
  have a := valid_wire K n n 1 p (by decide) le_rfl p
  have b := valid_wire K n 1 n (by decide) p p le_rfl
  have c := valid_wire K n n n p p le_rfl le_rfl
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,⟨c.1,n,n,.inl ⟨rfl,rfl⟩,.inl rfl⟩,by rw [one _ _ p p]; simp [horizontalProfile,two_mul]⟩
  · exact ⟨_,⟨c.2,n,n,.inl ⟨rfl,rfl⟩,.inr rfl⟩,by rw [two _ _ p p]; simp [verticalProfile,two_mul]⟩
  · exact ⟨_,⟨a.1,n,1,.inr (.inl ⟨rfl,rfl⟩),.inl rfl⟩,by rw [one _ _ p (by decide)]; simp [ab]⟩
  · exact ⟨_,⟨b.2,1,n,.inr (.inr ⟨rfl,rfl⟩),.inr rfl⟩,by rw [two _ _ (by decide) p]; simp [bc]⟩
  · exact ⟨_,⟨b.1,1,n,.inr (.inr ⟨rfl,rfl⟩),.inl rfl⟩,by rw [one _ _ (by decide) p]; simp [cd]⟩
  exact ⟨_,⟨a.2,n,1,.inr (.inl ⟨rfl,rfl⟩),.inr rfl⟩,by rw [two _ _ p (by decide)]; simp [da]⟩

theorem realize_pure_profile (K : Type) [Field K] (n : ℕ) (p : 0 < n) (i : Fin 4) :
    (∃ X : Array4 K, ValidArray n X ∧ logProfile X = side (log n) i) ∧
    (∃ X : Array4 K, ValidArray n X ∧ logProfile X = pair (log n) i) := by
  have lift (x : CutProfile) (h : FullWire (log n) x) :
      ∃ X : Array4 K, ValidArray n X ∧ logProfile X = x := by
    obtain ⟨X, ⟨ok, _⟩, hx⟩ := realize_full_wire K n p x h
    exact ⟨X, ok, hx⟩
  constructor <;> apply lift <;> fin_cases i <;>
    simp [FullWire, side, pair, ab, bc, cd, da, horizontalProfile, verticalProfile]

end SquareCutRank
