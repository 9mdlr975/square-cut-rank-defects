import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SquareCutRank.RankLemmas

/-!
# Crofton weights and direct sums
The six ranks determine admissible log profiles. The two-input inequalities
control the maximum and the spectral normalization separately. Integrating
threshold lengths gives the square weights and transfers the bounds to arrays.
-/

namespace SquareCutRank

open Real Set

open Rank
open scoped Classical

/-! ## Two inputs on the real square -/

noncomputable def wireProfile (a b c d e f : ℝ) : CutProfile :=
  ![a+d+e, a+b+f, b+c+e, c+d+f, b+d+e+f, a+c+e+f]

noncomputable def stackTwo (x y : CutProfile) : CutProfile :=
  fun i => log (exp (x i) + exp (y i))

noncomputable def drift (x y : CutProfile) : ℝ :=
  |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|

noncomputable def gapTwo (x y : CutProfile) : ℝ :=
  squarePrice (stackTwo x y) - max (squarePrice x) (squarePrice y)

noncomputable def slopeTwo (L : ℝ) : ℝ := log (cosh L) / (2*L)

noncomputable def sharpTwo (L : ℝ) : ℝ := 2*log 2 + 2*t*log (cosh L)

def matchingTensor (K : Type) [Field K] (q : ℕ) (a b c d : Fin q) : K :=
  if a = d ∧ b = c then 1 else 0

noncomputable def halfPriceDiff (x y : CutProfile) : ℝ := |squarePrice x - squarePrice y| / 2

noncomputable def moment (F : ℝ → ℝ) (x y : CutProfile) : ℝ :=
  s * (F |x 0-y 0| + F |x 1-y 1| + F |x 2-y 2| + F |x 3-y 3|) +
    t * (F |x 4-y 4| + F |x 5-y 5|)

noncomputable def spectralTwo (x y : CutProfile) : ℝ :=
  squarePrice (stackTwo x y) - 2 * log (exp (squarePrice x / 2) + exp (squarePrice y / 2))

noncomputable def hinge (m a : ℝ) : ℝ := max (a - m) 0

noncomputable def hingeSum (m a b c d : ℝ) : ℝ :=
  hinge m |a| + hinge m |b| + hinge m |c| + hinge m |d|

theorem pin {L : ℝ} (z : CutProfile) (hz : Admissible L z) (r s : ℝ)
    (hr : z 4 = r) (hs : z 5 = s) (top : r = 2*L ∨ s = 2*L) :
    z = ![L, L, L, L, r, s] := by
  obtain ⟨⟨a,b,c,d⟩, u, u', v, v'⟩ := hz
  have both {i j : ℝ} (p : i ≤ L) (q : j ≤ L) (h : 2*L ≤ i+j) : i = L ∧ j = L := by
    constructor <;> linarith only [p, q, h]
  have sites : z 0 = L ∧ z 1 = L ∧ z 2 = L ∧ z 3 = L := by
    rcases top with e | e
    · obtain ⟨i,j⟩ := both a.2 b.2 ((hr.trans e).ge.trans u.2)
      exact ⟨i,j,both c.2 d.2 ((hr.trans e).ge.trans u'.2)⟩
    · obtain ⟨j,k⟩ := both b.2 c.2 ((hs.trans e).ge.trans v.2)
      obtain ⟨l,i⟩ := both d.2 a.2 ((hs.trans e).ge.trans v'.2)
      exact ⟨i,j,k,l⟩
  funext i
  fin_cases i
  · exact sites.1
  · exact sites.2.1
  · exact sites.2.2.1
  · exact sites.2.2.2
  · exact hr
  · exact hs

theorem logmul {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ≤ b*c) :
    log a ≤ log b + log c := by
  rw [← Real.log_mul (Nat.cast_pos.mpr hb).ne' (Nat.cast_pos.mpr hc).ne', ← Nat.cast_mul]
  exact Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

theorem logTriangle {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    (T : A → B → C → K) (a : A) (b : B) (c : C) (ne : T a b c ≠ 0) :
    Face (log (cubeMatrix T).rank) (log (cubeMatrix fun b c a => T a b c).rank)
      (log (cubeMatrix fun c a b => T a b c).rank) := by
  have p := positive (M := cubeMatrix T) a (b,c) ne
  have q := positive (M := cubeMatrix fun b c a => T a b c) b (c,a) ne
  have r := positive (M := cubeMatrix fun c a b => T a b c) c (a,b) ne
  have le₁ := logmul p q r (rankThree T)
  have le₂ := logmul q r p (rankThree (fun b c a => T a b c))
  exact ⟨abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr le₁, sub_le_iff_le_add.mpr le₂⟩,
    logmul r p q (rankThree (fun c a b => T a b c))⟩

theorem logFace {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) (a : A) (b : B) (c : C) (d : D) (ne : X a b c d ≠ 0) :
    Face (log (oneCut X).rank) (log (oneCut (turnArray X)).rank) (log (twoCut X).rank) := by
  have h := logTriangle (fun i j (kl : C × D) => X i j kl.1 kl.2) a b (c,d) ne
  have left : (cubeMatrix (fun j (kl : C × D) i => X i j kl.1 kl.2)).rank =
      (oneCut (turnArray X)).rank :=
    Matrix.rank_submatrix (oneCut (turnArray X)) (Equiv.refl B) (Equiv.prodAssoc C D A)
  have right : (cubeMatrix (fun (kl : C × D) i j => X i j kl.1 kl.2)).rank =
      (twoCut X).rank := Matrix.rank_transpose (twoCut X)
  rw [left, right] at h
  exact h

theorem admissible_rawProfile (K A B C D : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) (L : ℝ) (ne : ∃ a b c d, X a b c d ≠ 0)
    (ha : log (Fintype.card A) ≤ L) (hb : log (Fintype.card B) ≤ L)
    (hc : log (Fintype.card C) ≤ L) (hd : log (Fintype.card D) ≤ L) :
    Admissible L (rawProfile X) ∧ (∀ i, exp (rawProfile X i) = (rawRanks X i : ℝ)) := by
  obtain ⟨a,b,c,d,h⟩ := ne
  have p₀ := positive (M := oneCut X) a (b,c,d) h
  have p₁ := positive (M := oneCut (turnArray X)) b (c,d,a) h
  have p₂ := positive (M := oneCut (turnArray (turnArray X))) c (d,a,b) h
  have p₃ := positive (M := oneCut (turnArray (turnArray (turnArray X)))) d (a,b,c) h
  have cap {U V : Type} [Fintype U] [Fintype V] {M : Matrix U V K} (p : 0 < M.rank)
      (up : log (Fintype.card U) ≤ L) : log M.rank ∈ Icc 0 L :=
    ⟨Real.log_natCast_nonneg _, (Real.log_le_log (Nat.cast_pos.mpr p)
      (Nat.cast_le.mpr M.rank_le_card_height)).trans up⟩
  have h₂ := logFace (turnArray (turnArray X)) c d a b h
  have h₃ := logFace (turnArray (turnArray (turnArray X))) d a b c h
  rw [opposite X] at h₂
  rw [opposite (turnArray X)] at h₃
  refine ⟨⟨⟨cap p₀ ha, cap p₁ hb, cap p₂ hc, cap p₃ hd⟩, logFace X a b c d h, h₂,
    logFace (turnArray X) b c d a h, h₃⟩, ?_⟩
  intro i
  apply Real.exp_log
  apply Nat.cast_pos.mpr
  fin_cases i
  · exact p₀
  · exact p₁
  · exact p₂
  · exact p₃
  · exact positive (M := twoCut X) (a,b) (c,d) h
  · exact positive (M := twoCut (turnArray X)) (b,c) (d,a) h

theorem matching_profiles (K : Type) [Field K] (q : ℕ) (hq : 1 < q) :
    rawProfile (matchingTensor K q) = verticalProfile (log q) ∧
    rawProfile (turnArray (matchingTensor K q)) = horizontalProfile (log q) := by
  let M := matchingTensor K q
  let i : Fin q := ⟨0, Nat.zero_lt_of_lt hq⟩
  have hi : M i i i i ≠ 0 := by simp [M, matchingTensor]
  have cap : log (Fintype.card (Fin q)) ≤ log q := by simp
  have valid := (admissible_rawProfile K _ _ _ _ M _ ⟨i,i,i,i,hi⟩ cap cap cap cap).1
  have valid' := (admissible_rawProfile K _ _ _ _ (turnArray M) _ ⟨i,i,i,i,hi⟩ cap cap cap cap).1
  have perm : twoCut M =
      (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) K).submatrix
        (Equiv.refl _) (Equiv.prodComm _ _) := by
    apply Matrix.ext
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [twoCut, M, matchingTensor, Matrix.one_apply, Prod.ext_iff]
  have high : log (twoCut M).rank = 2 * log q := by
    rw [perm, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  let w := fun p : Fin q × Fin q => if p.1 = p.2 then (1 : K) else 0
  have outer : twoCut (turnArray M) = Matrix.vecMulVec w w := by
    apply Matrix.ext
    rintro ⟨b,c⟩ ⟨d,a⟩
    by_cases h : b = c <;> by_cases e : a = d <;>
      simp [twoCut, turnArray, M, matchingTensor, Matrix.vecMulVec_apply, w, h, e, Ne.symm]
  have low : log (twoCut (turnArray M)).rank = 0 := by
    have pos := positive (M := twoCut (turnArray M)) (i,i) (i,i) hi
    have small : (twoCut (turnArray M)).rank ≤ 1 := outer.symm ▸ Matrix.rank_vecMulVec_le w w
    rw [le_antisymm small pos, Nat.cast_one, Real.log_one]
  have high' : log (twoCut (turnArray (turnArray M))).rank = 2*log q := by
    rw [opposite, high]
  exact ⟨pin _ valid _ _ high low (.inl rfl), pin _ valid' _ _ low high' (.inr rfl)⟩

theorem sharp_square_trace_defect :
    (∀ (K A B C D : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
        (X : A → B → C → D → K) (L : ℝ), (∃ a b c d, X a b c d ≠ 0) →
      log (Fintype.card A) ≤ L → log (Fintype.card B) ≤ L →
      log (Fintype.card C) ≤ L → log (Fintype.card D) ≤ L →
      Admissible L (rawProfile X) ∧ (∀ i, exp (rawProfile X i) = (rawRanks X i : ℝ))) ∧
    (∀ (K : Type) [Field K] (q : ℕ), 1 < q →
      rawProfile (matchingTensor K q) = verticalProfile (log q) ∧
      rawProfile (turnArray (matchingTensor K q)) = horizontalProfile (log q)) ∧
    (∀ (K A B C D : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
        (X Y : A → B → C → D → K), (∃ a b c d, X a b c d ≠ 0) →
      (∃ a b c d, Y a b c d ≠ 0) → (∃ a b c d, (X + Y) a b c d ≠ 0) →
      squarePrice (rawProfile (X + Y)) ≤ squarePrice (stackTwo (rawProfile X) (rawProfile Y))) ∧
    (∀ u v : ℝ, 2*u + v = 1 → 2*u + 2*v = √2 → u = s ∧ v = t) ∧
    (∀ L a b c d e f : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
      Sites L (wireProfile a b c d e f) → Admissible L (wireProfile a b c d e f)) ∧
    (∀ (q n : ℕ), 1 < q → 0 < n →
      sharpTwo (n * log q) = 2*log 2 + 2*(√2 - 1) *
        log (((q : ℝ)^(2*n) + 1) / (2 * (q : ℝ)^n))) ∧
    (∀ L : ℝ, 0 < L →
      0 < slopeTwo L ∧ slopeTwo L < 1/2 ∧ 2*log 2 < sharpTwo L ∧
      wireProfile 0 L 0 L 0 0 = verticalProfile L ∧ wireProfile L 0 L 0 0 0 = horizontalProfile L ∧
      Admissible L (verticalProfile L) ∧ Admissible L (horizontalProfile L) ∧
      gapTwo (verticalProfile L) (horizontalProfile L) = sharpTwo L ∧
      ∀ x y : CutProfile, Admissible L x → Admissible L y →
        gapTwo x y + (1/2 - slopeTwo L) * |squarePrice x - squarePrice y| +
          (t - s) * slopeTwo L * drift x y ≤ sharpTwo L ∧
        gapTwo x y ≤ sharpTwo L ∧
        (gapTwo x y = sharpTwo L ↔
          (x = verticalProfile L ∧ y = horizontalProfile L) ∨ (x = horizontalProfile L ∧ y = verticalProfile L))) := by
  classical
  have realization := admissible_rawProfile
  have matchings := matching_profiles
  refine ⟨realization, matchings, ?_⟩
  have tw : 0 < t := by
    unfold t
    exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have sw : 0 < s := by
    unfold s t
    linarith only [(Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (by norm_num)]
  have st : s < t := by
    unfold s t
    linarith only [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)).mpr (by norm_num : (4 / 3 : ℝ)^2 < 2)]
  -- Ordinary sums can only lower the six cut ranks relative to the block sum.
  refine ⟨?_, ?_⟩
  · intro K A B C D _ _ _ _ _ X Y nx ny nz
    have addCuts := ordinary X Y
    let cap := max (max (log (Fintype.card A)) (log (Fintype.card B)))
      (max (log (Fintype.card C)) (log (Fintype.card D)))
    have back (M : A → B → C → D → K) (hn : ∃ a b c d, M a b c d ≠ 0) :=
      (realization K A B C D M cap hn ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))).2
    have step (i : Fin 6) : rawProfile (X + Y) i ≤ stackTwo (rawProfile X) (rawProfile Y) i := by
      rw [stackTwo, back X nx i, back Y ny i, ← Nat.cast_add]
      have hp : (0 : ℝ) < rawRanks (X+Y) i := (Real.exp_pos _).trans_eq (back _ nz i)
      exact Real.log_le_log hp (Nat.cast_le.mpr (addCuts i))
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (step 0) (step 1)) (step 2)) (step 3)) sw.le)
      (mul_le_mul_of_nonneg_left (add_le_add (step 4) (step 5)) tw.le)
  have wires (L a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (cap : Sites L (wireProfile a b c d e f)) :
      Admissible L (wireProfile a b c d e f) := by
    refine ⟨cap, ?_⟩
    simp [Face, abs_le, wireProfile]
    repeat' apply And.intro
    all_goals linarith only [ha, hb, hc, hd, he, hf]
  refine ⟨?_, wires, ?_, ?_⟩
  · intro u v h₁ h₂
    unfold s t
    constructor <;> linarith only [h₁, h₂]
  · intro q n hq _
    have qpos : 0 < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
    unfold sharpTwo t
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log qpos,
      mul_comm 2 n, pow_mul]
    have pos : 0 < (q : ℝ)^n := pow_pos qpos n
    rw [show ((q : ℝ)^n + ((q : ℝ)^n)⁻¹) / 2 =
      (((q : ℝ)^n)^2 + 1) / (2 * (q : ℝ)^n) by field_simp]
  intro L hL
  have large : 1 < exp L := Real.one_lt_exp_iff.mpr hL
  have cpos : 0 < log (cosh L) := by
    apply Real.log_pos
    rw [Real.cosh_eq, Real.exp_neg]
    have h := sq_pos_of_pos (sub_pos.mpr large)
    have ep := Real.exp_pos L
    field_simp
    linarith only [h]
  have csmall : log (cosh L) < L := by
    have h : cosh L < exp L := by
      rw [Real.cosh_eq]
      linarith only [Real.exp_lt_exp.mpr (show -L < L by linarith only [hL])]
    exact (Real.log_lt_log (Real.cosh_pos L) h).trans_eq (Real.log_exp L)
  have kpos : 0 < slopeTwo L := div_pos cpos (by positivity)
  have ksmall : slopeTwo L < 1/2 := by
    rw [slopeTwo, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [csmall]
  have scale : slopeTwo L * (2 * L) = log (cosh L) :=
    div_mul_cancel₀ _ (by positivity : 2 * L ≠ 0)
  have barrier : 2*log 2 < sharpTwo L := lt_add_of_pos_right _ (by positivity)
  have expId : log (exp (2*L) + 1) = log 2 + L + log (cosh L) := by
    have iden : exp (2*L) + 1 = 2 * exp L * cosh L := by
      rw [two_mul, Real.exp_add, Real.cosh_eq, Real.exp_neg]
      field_simp
    rw [iden, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hP : wireProfile 0 L 0 L 0 0 = verticalProfile L := by
    simp [wireProfile, verticalProfile, two_mul]
  have hC : wireProfile L 0 L 0 0 0 = horizontalProfile L := by
    simp [wireProfile, horizontalProfile, two_mul]
  have okP : Admissible L (verticalProfile L) := by
    simp [Admissible, Sites, Face, verticalProfile, hL.le, two_mul]
  have okC : Admissible L (horizontalProfile L) := by
    simp [Admissible, Sites, Face, horizontalProfile, hL.le, two_mul]
  have attain : gapTwo (verticalProfile L) (horizontalProfile L) = sharpTwo L := by
    have dbl : log (exp L + exp L) = log 2 + L := by
      rw [← two_mul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    simp [gapTwo, squarePrice, siteSum, stackTwo, verticalProfile, horizontalProfile, sharpTwo, dbl,
      Real.exp_zero, add_comm (1 : ℝ) (exp (2*L)), expId, s]
    ring
  refine ⟨kpos, ksmall, barrier, hP, hC, okP, okC, attain, ?_⟩
  -- Interpolate the log of a two-term sum on differences of size at most 2L.
  let f := fun r : ℝ => log (exp r + 1)
  have der (r : ℝ) : HasDerivAt f (exp r / (exp r + 1)) r :=
    ((Real.hasDerivAt_exp r).add_const 1).log (by positivity)
  have cv : ConvexOn ℝ univ f := by
    have diff : Differentiable ℝ f := fun r => (der r).differentiableAt
    refine MonotoneOn.convexOn_of_deriv convex_univ diff.continuous.continuousOn
      diff.differentiableOn ?_
    intro a _ b _ ab
    rw [(der a).deriv, (der b).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Real.exp_le_exp.mpr ab]
  have chord (d : ℝ) (lo : 0 ≤ d) (hi : d ≤ 2*L) :
      f d ≤ log 2 + d/2 + slopeTwo L * d := by
    have pos : 0 < 2*L := by positivity
    have hd := div_le_one_of_le₀ hi pos.le
    have h := cv.2 (Set.mem_univ 0) (Set.mem_univ (2*L))
      (sub_nonneg.mpr hd) (div_nonneg lo pos.le) (sub_add_cancel 1 (d/(2*L)))
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      div_mul_cancel₀ _ pos.ne', show f 0 = log 2 by simp [f, one_add_one_eq_two],
      show f (2*L) = _ from expId] at h
    refine h.trans_eq ?_
    unfold slopeTwo
    field_simp
    ring
  have directed (a b : ℝ) (le : b ≤ a) (d : a - b ≤ 2*L) :
      log (exp a + exp b) ≤ log 2 + (a+b)/2 + slopeTwo L * |a-b| := by
    have iden : exp a + exp b = exp b * (exp (a-b) + 1) := by
      rw [Real.exp_sub, mul_add, mul_div_cancel₀ _ (Real.exp_pos b).ne', mul_one]
    rw [iden, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      abs_of_nonneg (sub_nonneg.mpr le)]
    change b + f (a-b) ≤ _
    linarith only [chord _ (sub_nonneg.mpr le) d]
  have mix {a b : ℝ} (ha : a ∈ Icc 0 (2*L)) (hb : b ∈ Icc 0 (2*L)) :
      log (exp a + exp b) ≤ log 2 + (a+b)/2 + slopeTwo L * |a-b| := by
    rcases le_total b a with h | h
    · exact directed a b h ((sub_le_self _ hb.1).trans ha.2)
    · rw [add_comm (exp a), add_comm a, abs_sub_comm]
      exact directed b a h ((sub_le_self _ ha.1).trans hb.2)
  -- Each band uses two disjoint pairs of sites. On either pair we can pay for the
  -- absolute differences unless both site ranks increase in the same direction.
  have side {a b c d u v : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
      (hu : Face a b u) (hv : Face c d v) :
      u-v + |a-c| + |b-d| ≤ 2*L ∨ |a-c| + |b-d| = a-c + (b-d) := by
    have ub := hu.2
    obtain ⟨lb, rb⟩ := abs_le.mp hv.1
    rcases le_total a c with ac | ac <;> rcases le_total b d with bd | bd
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr ac), abs_of_nonpos (sub_nonpos.mpr bd)]
      linarith only [ub, hc, hd, lb, rb]
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr ac), abs_of_nonneg (sub_nonneg.mpr bd)]
      linarith only [ub, hb, rb]
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr ac), abs_of_nonpos (sub_nonpos.mpr bd)]
      linarith only [ub, ha, lb]
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr ac), abs_of_nonneg (sub_nonneg.mpr bd)]
  have axis {a b c d e f g h u v : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
      (he : e ≤ L) (hf : f ≤ L) (hg : g ≤ L) (hh : h ≤ L)
      (hu : Face a b u) (hu' : Face c d u) (hv : Face e f v) (hv' : Face g h v)
      (order : a+b+c+d ≤ e+f+g+h) :
      2*(u-v) + (|a-e| + |b-f| + |c-g| + |d-h|) ≤ 4*L := by
    rcases side ha hb he hf hu hv with ab | ab <;>
      rcases side hc hd hg hh hu' hv' with cd | cd
    · linarith only [ab, cd]
    · linarith only [order, ab, cd, neg_le_abs (a-e), neg_le_abs (b-f)]
    · linarith only [order, ab, cd, neg_le_abs (c-g), neg_le_abs (d-h)]
    · linarith only [order, ab, cd, ha, hb, hu.2, (abs_nonneg _).trans hv.1]
  have siteDiff {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) : |a-b| ≤ L :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2, (sub_le_self _ ha.1).trans hb.2⟩
  have oriented (x y : CutProfile) (hx : Admissible L x) (hy : Admissible L y)
      (ord : siteSum x ≤ siteSum y) :
      t * (drift x y + |x 4-y 4| + |x 5-y 5|) ≤
        4*t*L + |squarePrice x-squarePrice y| := by
    obtain ⟨⟨a, b, c, d⟩, u, u', v, v'⟩ := hx
    obtain ⟨⟨e, f, g, h⟩, U, U', V, V'⟩ := hy
    have D : drift x y ≤ 4*L := by
      unfold drift
      linarith only [siteDiff a e, siteDiff b f, siteDiff c g, siteDiff d h]
    have du : 2*(x 4-y 4) + drift x y ≤ 4*L :=
      axis a.2 b.2 c.2 d.2 e.2 f.2 g.2 h.2 u u' U U' ord
    have dv : 2*(x 5-y 5) + drift x y ≤ 4*L := by
      have hh := axis b.2 c.2 d.2 a.2 f.2 g.2 h.2 e.2 v v' V V' (by
        unfold siteSum at ord
        linarith only [ord])
      unfold drift
      linarith only [hh]
    have lo : -(s * siteSum x + t * (x 4 + x 5) -
        (s * siteSum y + t * (y 4 + y 5))) ≤ |squarePrice x - squarePrice y| :=
      neg_le_abs (squarePrice x - squarePrice y)
    have zero := abs_nonneg (squarePrice x - squarePrice y)
    have ds := mul_le_mul_of_nonneg_left ord sw.le
    have D' := mul_le_mul_of_nonneg_left D tw.le
    have du' := mul_le_mul_of_nonneg_left du tw.le
    have dv' := mul_le_mul_of_nonneg_left dv tw.le
    rcases le_total (x 4) (y 4) with p | p <;> rcases le_total (x 5) (y 5) with q | q
    · rw [abs_of_nonpos (sub_nonpos.mpr p), abs_of_nonpos (sub_nonpos.mpr q)]
      linarith only [lo, ds, D']
    · rw [abs_of_nonpos (sub_nonpos.mpr p), abs_of_nonneg (sub_nonneg.mpr q)]
      linarith only [lo, ds, dv']
    · rw [abs_of_nonneg (sub_nonneg.mpr p), abs_of_nonpos (sub_nonpos.mpr q)]
      linarith only [lo, ds, du']
    · rw [abs_of_nonneg (sub_nonneg.mpr p), abs_of_nonneg (sub_nonneg.mpr q)]
      linarith only [du', dv', zero]
  have variation (x y : CutProfile) (hx : Admissible L x) (hy : Admissible L y) :
      t * (drift x y + |x 4-y 4| + |x 5-y 5|) ≤
        4*t*L + |squarePrice x-squarePrice y| := by
    rcases le_total (siteSum x) (siteSum y) with h | h
    · exact oriented x y hx hy h
    · have he : drift x y = drift y x := by
        unfold drift
        rw [abs_sub_comm (x 0), abs_sub_comm (x 1), abs_sub_comm (x 2), abs_sub_comm (x 3)]
      rw [he, abs_sub_comm (x 4), abs_sub_comm (x 5), abs_sub_comm (squarePrice x)]
      exact oriented y x hy hx h
  have rangeAll {x : CutProfile} (h : Admissible L x) (i : Fin 6) : x i ∈ Icc 0 (2*L) := by
    obtain ⟨⟨a,b,c,d⟩, u, _, v, _⟩ := h
    have le : L ≤ 2 * L := by linarith only [hL]
    fin_cases i
    · exact ⟨a.1, a.2.trans le⟩
    · exact ⟨b.1, b.2.trans le⟩
    · exact ⟨c.1, c.2.trans le⟩
    · exact ⟨d.1, d.2.trans le⟩
    · exact ⟨(abs_nonneg _).trans u.1, u.2.trans (by linarith only [a.2, b.2])⟩
    · exact ⟨(abs_nonneg _).trans v.1, v.2.trans (by linarith only [b.2, c.2])⟩
  intro x y hx hy
  have cm (i : Fin 6) := mix (rangeAll hx i) (rangeAll hy i)
  have agg : squarePrice (stackTwo x y) ≤ (squarePrice x + squarePrice y)/2 + 2*log 2 +
      slopeTwo L * (s * drift x y +
        t * (|x 4-y 4| + |x 5-y 5|)) := by
    have sites := add_le_add (add_le_add (add_le_add (cm 0) (cm 1)) (cm 2)) (cm 3)
    have bands := add_le_add (cm 4) (cm 5)
    refine (add_le_add (mul_le_mul_of_nonneg_left sites sw.le)
      (mul_le_mul_of_nonneg_left bands tw.le)).trans_eq ?_
    unfold squarePrice siteSum drift s
    ring
  have penalty : 2 * t * log (cosh L) = slopeTwo L * (4*t*L) := by
    rw [← scale]
    ring
  have corr : gapTwo x y + (1/2 - slopeTwo L) * |squarePrice x - squarePrice y| +
      (t - s) * slopeTwo L * drift x y ≤ sharpTwo L := by
    have hi := mul_le_mul_of_nonneg_left (variation x y hx hy) kpos.le
    have mid : 2 * max (squarePrice x) (squarePrice y) =
        squarePrice x + squarePrice y + |squarePrice x - squarePrice y| := by
      rcases le_total (squarePrice x) (squarePrice y) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    unfold gapTwo sharpTwo
    linarith only [agg, mid, hi, penalty]
  have k₁ := sub_pos.mpr ksmall
  have k₂ := mul_pos (sub_pos.mpr st) kpos
  have drift_nonneg : 0 ≤ drift x y := by unfold drift; positivity
  have term₁ := mul_nonneg k₁.le (abs_nonneg (squarePrice x - squarePrice y))
  have term₂ := mul_nonneg k₂.le drift_nonneg
  refine ⟨corr, by linarith only [corr, term₁, term₂], ?_⟩
  -- Positive stability coefficients force both penalties to vanish at equality.
  constructor
  · intro sharp
    have d0 : drift x y = 0 := by
      by_contra hn
      have hp := mul_pos k₂ (lt_of_le_of_ne drift_nonneg (Ne.symm hn))
      linarith only [corr, sharp, term₁, hp]
    have eq : squarePrice x = squarePrice y := by
      by_contra hn
      have hp := mul_pos k₁ (abs_pos.mpr (sub_ne_zero.mpr hn))
      linarith only [corr, sharp, term₂, hp]
    have full : 4*L ≤ |x 4-y 4| + |x 5-y 5| := by
      apply le_of_mul_le_mul_left _ (mul_pos kpos tw)
      rw [d0] at agg
      unfold gapTwo sharpTwo at sharp
      linarith only [agg, sharp, penalty, le_max_left (squarePrice x) (squarePrice y),
        le_max_right (squarePrice x) (squarePrice y)]
    have tot : siteSum x = siteSum y := by
      unfold siteSum
      unfold drift at d0
      linarith only [d0, le_abs_self (x 0-y 0), le_abs_self (x 1-y 1), le_abs_self (x 2-y 2),
        le_abs_self (x 3-y 3), neg_le_abs (x 0-y 0), neg_le_abs (x 1-y 1),
        neg_le_abs (x 2-y 2), neg_le_abs (x 3-y 3)]
    unfold squarePrice at eq
    rw [tot, add_right_inj, mul_right_inj' tw.ne'] at eq
    have a := rangeAll hx 4
    have b := rangeAll hx 5
    have c := rangeAll hy 4
    have d := rangeAll hy 5
    rcases le_total (y 4) (x 4) with h | h
    · have h' : x 5 ≤ y 5 := by linarith only [eq, h]
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h')] at full
      left
      refine ⟨pin x hx _ _ ?_ ?_ (.inl rfl), pin y hy _ _ ?_ ?_ (.inr rfl)⟩
      all_goals linarith only [full, a.2, b.1, c.1, d.2]
    · have h' : y 5 ≤ x 5 := by linarith only [eq, h]
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h')] at full
      right
      refine ⟨pin x hx _ _ ?_ ?_ (.inr rfl), pin y hy _ _ ?_ ?_ (.inl rfl)⟩
      all_goals linarith only [full, a.1, b.2, c.2, d.1]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact attain
    · have symm : stackTwo (horizontalProfile L) (verticalProfile L) = stackTwo (verticalProfile L) (horizontalProfile L) := by
        funext i
        exact congrArg log (add_comm _ _)
      unfold gapTwo at attain ⊢
      rw [symm, max_comm]
      exact attain

theorem square_logsum_stability (L : ℝ) (hL : 0 < L) :
    spectralTwo (verticalProfile L) (horizontalProfile L) = 2*t*log (cosh L) ∧
    ∀ x y : CutProfile, Admissible L x → Admissible L y →
      halfPriceDiff x y < 2*L ∧
      (∀ F : ℝ → ℝ, ConvexOn ℝ (Icc 0 (2*L)) F → MonotoneOn F (Icc 0 (2*L)) →
        moment F x y ≤ (2-2*t) * F (halfPriceDiff x y) + 2*t * F (2*L)) ∧
      spectralTwo x y ≤ 2*t * (log (cosh L) - log (cosh (halfPriceDiff x y / 2))) ∧
      spectralTwo x y ≤ 2*t * log (cosh L) ∧
      (spectralTwo x y = 2*t * log (cosh L) → squarePrice x = squarePrice y) := by
  have tmin : 2/5 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7/5)).mpr (by norm_num : (7/5 : ℝ)^2 < 2)]
  have tw : 0 < t := by linarith only [tmin]
  have sw : 0 < s := by
    unfold s t
    linarith only [(Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (by norm_num)]
  have ratio : s ≤ 3/4 * t := by
    unfold s
    linarith only [tmin]
  have side {a b c d u v : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
      (hu : Face a b u) (hv : Face c d v) :
      u-v + |a-c| + |b-d| ≤ 2*L ∨ |a-c| + |b-d| = a-c + (b-d) := by
    have ub := hu.2
    obtain ⟨lb, rb⟩ := abs_le.mp hv.1
    rcases le_total a c with ac | ac <;> rcases le_total b d with bd | bd
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr ac), abs_of_nonpos (sub_nonpos.mpr bd)]
      linarith only [ub, hc, hd, lb, rb]
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr ac), abs_of_nonneg (sub_nonneg.mpr bd)]
      linarith only [ub, hb, rb]
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr ac), abs_of_nonpos (sub_nonpos.mpr bd)]
      linarith only [ub, ha, lb]
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr ac), abs_of_nonneg (sub_nonneg.mpr bd)]
  have axis {a b c d e f g h u v : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
      (he : e ≤ L) (hf : f ≤ L) (hg : g ≤ L) (hh : h ≤ L)
      (hu : Face a b u) (hu' : Face c d u) (hv : Face e f v) (hv' : Face g h v) :
      2*(u-v) + (|a-e| + |b-f| + |c-g| + |d-h|) ≤
        4*L + max (a-e+(b-f)+(c-g)+(d-h)) 0 := by
    have box {x y : ℝ} (hx : x ≤ L) (hy : y ≤ L) : |x-y| ≤ 2*L-x-y := by
      rw [abs_le]
      constructor <;> linarith only [hx, hy]
    have hi := le_max_left (a-e+(b-f)+(c-g)+(d-h)) 0
    have nn := le_max_right (a-e+(b-f)+(c-g)+(d-h)) 0
    have nv := (abs_nonneg _).trans hv.1
    rcases side ha hb he hf hu hv with ab | ab
    · rcases side hc hd hg hh hu' hv' with cd | cd
      · linarith only [ab, cd, nn]
      · linarith only [cd, hi, hu.2, nv, box ha he, box hb hf]
    · linarith only [ab, hi, hu'.2, nv, box hc hg, box hd hh]
  have link {a b c d u v : ℝ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
      (hu : Face a b u) (hv : Face c d v) :
      |(a-c)-(b-d)| ≤ 2*L-(u-v) ∧ -(a-c) ≤ 2*L-(u-v) ∧ -(b-d) ≤ 2*L-(u-v) := by
    have nv := (abs_nonneg _).trans hv.1
    obtain ⟨lo, hi⟩ := abs_le.mp hv.1
    rw [abs_le]
    exact ⟨⟨by linarith only [hu.2, hb, hi], by linarith only [hu.2, ha, lo]⟩,
      by linarith only [hu.2, hc, hb, nv], by linarith only [hu.2, hd, ha, nv]⟩
  -- If two or more entries clear the threshold they pay for it twice.
  have tailBound {a b c d m r : ℝ} (m0 : 0 ≤ m) (hr : 0 ≤ r) (hs : |a|+|b|+|c|+|d| ≤ r + 2*m)
      (ha : |a| ≤ r+m) (hb : |b| ≤ r+m) (hc : |c| ≤ r+m) (hd : |d| ≤ r+m) :
      hingeSum m a b c d ≤ r := by
    have aa := abs_nonneg a
    have ab := abs_nonneg b
    have ac := abs_nonneg c
    have ad := abs_nonneg d
    unfold hingeSum hinge
    simp only [max_def]
    split_ifs <;> linarith only [m0, hr, hs, ha, hb, hc, hd, aa, ab, ac, ad]
  have cover (a b c d u v m : ℝ)
      (aL : |a| ≤ L) (bL : |b| ≤ L) (cL : |c| ≤ L) (dL : |d| ≤ L)
      (uL : |u| ≤ 2*L) (vL : |v| ≤ 2*L)
      (order : 0 ≤ a+b+c+d) (m0 : 0 ≤ m) (mL : m < 2*L)
      (mean : s * (a+b+c+d) + t * (u+v) ≤ 2*m)
      (u₁ : 2*u + (|a|+|b|+|c|+|d|) ≤ 4*L + (a+b+c+d))
      (v₁ : 2*v + (|a|+|b|+|c|+|d|) ≤ 4*L + (a+b+c+d))
      (u₂ : -2*u + (|a|+|b|+|c|+|d|) ≤ 4*L)
      (v₂ : -2*v + (|a|+|b|+|c|+|d|) ≤ 4*L)
      (ab : |a-b| ≤ 2*L-u ∧ -a ≤ 2*L-u ∧ -b ≤ 2*L-u)
      (cd : |c-d| ≤ 2*L-u ∧ -c ≤ 2*L-u ∧ -d ≤ 2*L-u)
      (bc : |b-c| ≤ 2*L-v ∧ -b ≤ 2*L-v ∧ -c ≤ 2*L-v)
      (da : |d-a| ≤ 2*L-v ∧ -d ≤ 2*L-v ∧ -a ≤ 2*L-v) :
      s * hingeSum m a b c d +
        t * (hinge m |u| + hinge m |v|) ≤ 2*t*(2*L-m) := by
    let A := |a|+|b|+|c|+|d|
    let D := a+b+c+d
    let R := hingeSum m a b c d
    have cap : A ≤ 4*L := by unfold A; linarith only [aL,bL,cL,dL]
    have nn : 0 ≤ R := by unfold R hingeSum hinge; positivity
    have tot : R ≤ A := by
      have aux (z : ℝ) : hinge m |z| ≤ |z| := max_le (sub_le_self _ m0) (abs_nonneg _)
      exact add_le_add (add_le_add (add_le_add (aux a) (aux b)) (aux c)) (aux d)
    have hingeBound : 3/4*R + max |u| m + max |v| m ≤ 4*L := by
      by_cases ml : m ≤ L
      swap
      · have empty {x : ℝ} (h : |x| ≤ L) : hinge m |x| = 0 :=
          max_eq_right (sub_nonpos.mpr (h.trans (le_of_not_ge ml)))
        have e : R = 0 := by
          unfold R hingeSum
          rw [empty aL, empty bL, empty cL, empty dL]
          ring
        linarith only [e, max_le uL mL.le, max_le vL mL.le]
      have one {x : ℝ} (h : |x| ≤ L) : hinge m |x| ≤ L-m :=
        max_le (sub_le_sub h le_rfl) (sub_nonneg.mpr ml)
      have room : R ≤ 4*(L-m) := by
        unfold R hingeSum
        linarith only [one aL, one bL, one cL, one dL]
      have base : t * (u+v) ≤ 2*m :=
        (le_add_of_nonneg_left (mul_nonneg sw.le order)).trans mean
      have t₃ : 1/3 ≤ t := by linarith only [tmin]
      -- The two bands increase. Every corner is then close to the corner mean.
      have pos : 3/4*R + u + v ≤ 4*L := by
        have uv : u+v ≤ 4*L := by linarith only [(abs_le.mp uL).2,(abs_le.mp vL).2]
        by_cases sh : u+v ≤ 2*L
        · by_cases hn : 0 ≤ u+v
          · linarith only [sh, room, base, mul_le_mul_of_nonneg_right t₃ hn]
          · linarith only [room, m0, hL, hn]
        have big : 2*L ≤ u+v := le_of_not_ge sh
        have l : L/3 ≤ m := by
          linarith only [base, big, mul_le_mul_of_nonneg_right t₃
            ((by positivity : 0 ≤ 2*L).trans big)]
        have single {z : ℝ} (hz : |z| ≤ L) (n : -z ≤ 2*L-u) (n' : -z ≤ 2*L-v)
            (near : 4*z ≤ a+b+c+d + 2*(4*L-u-v)) :
            hinge m |z| ≤ (4*L-u-v)/3 := by
          have step := mul_le_mul_of_nonneg_left near sw.le
          have aux := mul_le_mul_of_nonneg_right t₃
            (show 0 ≤ 2*L-z by linarith only [(abs_le.mp hz).2, hL])
          have hmean := mean
          unfold s at step hmean
          refine max_le (sub_le_iff_le_add.mpr (abs_le.mpr ⟨?_, ?_⟩)) ?_
          · linarith only [l, big, n, n']
          · linarith only [hmean, step, aux, (abs_le.mp hz).2, big]
          · linarith only [uv]
        obtain ⟨e₁, e₂⟩ := abs_sub_le_iff.mp ab.1
        obtain ⟨e₃, e₄⟩ := abs_sub_le_iff.mp bc.1
        obtain ⟨e₅, e₆⟩ := abs_sub_le_iff.mp cd.1
        obtain ⟨e₇, e₈⟩ := abs_sub_le_iff.mp da.1
        have pa := single aL ab.2.1 da.2.2 (by linarith only [e₁,e₃,e₈])
        have pb := single bL ab.2.2 bc.2.1 (by linarith only [e₂,e₃,e₅])
        have pc := single cL cd.2.1 bc.2.2 (by linarith only [e₄,e₅,e₇])
        have pd := single dL cd.2.2 da.2.1 (by linarith only [e₆,e₇,e₁])
        unfold R hingeSum
        linarith only [pa,pb,pc,pd]
      -- Opposite signs. The mean pays the two threshold fees unless just
      -- one site survives. A neighboring site controls that exceptional case.
      have opp (p q : ℝ) (pn : p ≤ 2*L) (qn : -q ≤ 2*L)
          (mu : s * D + t * (p+q) ≤ 2*m)
          (hp : 2*p + A ≤ 4*L+D) (hq : -2*q + A ≤ 4*L)
          (edge : (|a-b| ≤ 2*L-p ∧ |c-d| ≤ 2*L-p) ∨ (|b-c| ≤ 2*L-p ∧ |d-a| ≤ 2*L-p)) :
          3/4*R + p - q ≤ 4*L := by
        let r := 4*L - p + q
        have hr : 0 ≤ r := by unfold r; linarith only [pn, qn]
        have cost : A ≤ r + 2*m := by
          have z := mul_le_mul_of_nonneg_left hp sw.le
          have w := mul_le_mul_of_nonneg_left hq (add_nonneg sw.le tw.le)
          unfold s at mu z w
          unfold r
          linarith only [mu, z, w]
        have paired {i j : ℝ} (he : |i-j| ≤ 2*L-p) (sub : |i|+|j| ≤ A) :
            |i| ≤ r+m ∧ |j| ≤ r+m := by
          have hh : |i-j| ≤ r := he.trans (by unfold r; linarith only [qn])
          have first := (abs_sub_abs_le_abs_sub i j).trans hh
          rw [abs_sub_comm] at hh
          have second := (abs_sub_abs_le_abs_sub j i).trans hh
          constructor <;> linarith only [sub, first, second, cost]
        have small : R ≤ r := by
          have aa := abs_nonneg a
          have bb := abs_nonneg b
          have cc := abs_nonneg c
          have dd := abs_nonneg d
          rcases edge with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
          · have x := paired e₁ (by unfold A; linarith only [cc,dd])
            have y := paired e₂ (by unfold A; linarith only [aa,bb])
            exact tailBound m0 hr cost x.1 x.2 y.1 y.2
          · have x := paired e₁ (by unfold A; linarith only [aa,dd])
            have y := paired e₂ (by unfold A; linarith only [bb,cc])
            exact tailBound m0 hr cost y.2 x.1 x.2 y.1
        unfold r at small
        linarith only [small, nn]
      have absBands : 3/4*R + |u| + |v| ≤ 4*L := by
        rcases le_total 0 u with pu | nu <;> rcases le_total 0 v with pv | nv
        · rw [abs_of_nonneg pu, abs_of_nonneg pv]
          exact pos
        · rw [abs_of_nonneg pu, abs_of_nonpos nv, ← sub_eq_add_neg]
          exact opp u v (abs_le.mp uL).2 (neg_le.mp (abs_le.mp vL).1) mean
            u₁ v₂ (.inl ⟨ab.1,cd.1⟩)
        · rw [abs_of_nonpos nu, abs_of_nonneg pv]
          have e := opp v u (abs_le.mp vL).2 (neg_le.mp (abs_le.mp uL).1)
            (by rw [add_comm v u]; exact mean) v₁ u₂ (.inr ⟨bc.1,da.1⟩)
          linarith only [e]
        · rw [abs_of_nonpos nu, abs_of_nonpos nv]
          unfold A at tot
          linarith only [tot, nn, u₂, v₂]
      have singleBand (p q : ℝ) (pL : |p| ≤ 2*L) (qm : |q| ≤ m)
          (mu : s * D + t * (p+q) ≤ 2*m)
          (hp : 2*p + A ≤ 4*L + D) (hp' : -2*p + A ≤ 4*L) :
          3/4*R + |p| + m ≤ 4*L := by
        by_cases hs : A ≤ 2*L
        · by_cases h : m ≤ L/2
          · linarith only [hs, tot, h, pL]
          · linarith only [h, room, pL]
        rcases le_total p 0 with n | n
        · rw [abs_of_nonpos n]
          linarith only [tot, cap, hp', ml]
        · rw [abs_of_nonneg n]
          have dlow : 2*p - 2*L ≤ D := by linarith only [hp, hs]
          have step := mul_le_mul_of_nonneg_left dlow sw.le
          have aux := mul_le_mul_of_nonneg_left (abs_le.mp qm).1 tw.le
          have aux' := mul_le_mul_of_nonneg_left ml tw.le
          unfold s at step mu
          linarith only [room, step, mu, aux, aux']
      rcases le_total |u| m with p | p <;> rcases le_total |v| m with q | q
      · rw [max_eq_right p, max_eq_right q]
        linarith only [room, hL, m0]
      · rw [max_eq_right p, max_eq_left q, add_right_comm]
        exact singleBand v u vL p (by rw [add_comm v u]; exact mean) v₁ v₂
      · rw [max_eq_left p, max_eq_right q]
        exact singleBand u v uL q mean u₁ u₂
      · rw [max_eq_left p, max_eq_left q]
        exact absBands
    have shift (z : ℝ) : hinge m z = max z m - m := by
      rcases le_total z m with le | le
      · rw [hinge, max_eq_right (sub_nonpos.mpr le), max_eq_right le, sub_self]
      · rw [hinge, max_eq_left (sub_nonneg.mpr le), max_eq_left le]
    rw [shift, shift]
    change s * R + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right ratio nn, mul_le_mul_of_nonneg_left hingeBound tw.le]
  have extent {z : CutProfile} (hz : Admissible L z) (i : Fin 6) : z i ∈ Icc 0 (2*L) := by
    obtain ⟨⟨a,b,c,d⟩, u, _, v, _⟩ := hz
    have le : L ≤ 2 * L := by linarith only [hL]
    fin_cases i
    · exact ⟨a.1, a.2.trans le⟩
    · exact ⟨b.1, b.2.trans le⟩
    · exact ⟨c.1, c.2.trans le⟩
    · exact ⟨d.1, d.2.trans le⟩
    · exact ⟨(abs_nonneg _).trans u.1, u.2.trans (by linarith only [a.2, b.2])⟩
    · exact ⟨(abs_nonneg _).trans v.1, v.2.trans (by linarith only [b.2, c.2])⟩
  have diff {a b k : ℝ} (ha : a ∈ Icc 0 k) (hb : b ∈ Icc 0 k) : |a-b| ≤ k :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2, (sub_le_self _ ha.1).trans hb.2⟩
  have costRange {z : CutProfile} (hz : Admissible L z) : 0 ≤ squarePrice z ∧ squarePrice z < 4*L := by
    obtain ⟨a,b,c,d⟩ := hz.1
    have u := extent hz 4
    have v := extent hz 5
    have single := mul_le_mul_of_nonneg_left
      (show siteSum z ≤ 4*L by unfold siteSum; linarith only [a.2,b.2,c.2,d.2]) sw.le
    have band := mul_le_mul_of_nonneg_left (add_le_add u.2 v.2) tw.le
    have spare := mul_pos sw hL
    constructor
    · exact add_nonneg (mul_nonneg sw.le (add_nonneg (add_nonneg (add_nonneg a.1 b.1) c.1) d.1))
        (mul_nonneg tw.le (add_nonneg u.1 v.1))
    · unfold squarePrice
      unfold s at single spare ⊢
      linarith only [single,band,spare]
  have meanBound {x y : CutProfile} (hx : Admissible L x) (hy : Admissible L y) :
      halfPriceDiff x y < 2*L := by
    have p := costRange hx
    have q := costRange hy
    unfold halfPriceDiff
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), abs_sub_lt_iff]
    constructor <;> linarith only [p.1,p.2,q.1,q.2]
  have tails (x y : CutProfile) (hx : Admissible L x) (hy : Admissible L y)
      (order : siteSum y ≤ siteSum x) :
      moment (hinge (halfPriceDiff x y)) x y ≤ 2*t * (2*L-halfPriceDiff x y) := by
    obtain ⟨a,b,c,d⟩ := hx.1
    obtain ⟨e,f,g,h⟩ := hy.1
    obtain ⟨u,u',v,v'⟩ := hx.2
    obtain ⟨p,p',q,q'⟩ := hy.2
    have ord : 0 ≤ x 0-y 0 + (x 1-y 1) + (x 2-y 2) + (x 3-y 3) := by
      unfold siteSum at order
      linarith only [order]
    refine cover _ _ _ _ _ _ _ (diff a e) (diff b f) (diff c g) (diff d h)
      (diff (extent hx 4) (extent hy 4)) (diff (extent hx 5) (extent hy 5)) ord
      (by unfold halfPriceDiff; positivity) (meanBound hx hy) ?_ ?_ ?_ ?_ ?_
      (link a.2 b.2 e.2 f.2 u p) (link c.2 d.2 g.2 h.2 u' p')
      (link b.2 c.2 f.2 g.2 v q) (link d.2 a.2 h.2 e.2 v' q')
    · have hm := le_abs_self (squarePrice x - squarePrice y)
      unfold halfPriceDiff
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      refine le_trans ?_ hm
      unfold squarePrice siteSum
      exact le_of_eq (by ring)
    · have hu := axis a.2 b.2 c.2 d.2 e.2 f.2 g.2 h.2 u u' p p'
      rw [max_eq_left ord] at hu
      exact hu
    · have hv := axis b.2 c.2 d.2 a.2 f.2 g.2 h.2 e.2 v v' q q'
      rw [max_eq_left (by linarith only [ord])] at hv
      linarith only [hv]
    · have hu := axis e.2 f.2 g.2 h.2 a.2 b.2 c.2 d.2 p p' u u'
      rw [max_eq_right (by linarith only [ord]), abs_sub_comm (y 0), abs_sub_comm (y 1),
        abs_sub_comm (y 2), abs_sub_comm (y 3)] at hu
      linarith only [hu]
    · have hv := axis f.2 g.2 h.2 e.2 b.2 c.2 d.2 a.2 q q' v v'
      rw [max_eq_right (by linarith only [ord]), abs_sub_comm (y 0), abs_sub_comm (y 1),
        abs_sub_comm (y 2), abs_sub_comm (y 3)] at hv
      linarith only [hv]
  have tailsAll (x y : CutProfile) (hx : Admissible L x) (hy : Admissible L y) :
      moment (hinge (halfPriceDiff x y)) x y ≤ 2*t * (2*L-halfPriceDiff x y) := by
    rcases le_total (siteSum y) (siteSum x) with h | h
    · exact tails x y hx hy h
    · have e : halfPriceDiff x y = halfPriceDiff y x := by unfold halfPriceDiff; rw [abs_sub_comm]
      rw [e, moment, abs_sub_comm (x 0), abs_sub_comm (x 1), abs_sub_comm (x 2),
        abs_sub_comm (x 3), abs_sub_comm (x 4), abs_sub_comm (x 5)]
      exact tails y x hy hx h
  -- Domination for every increasing convex test function, by the secant
  -- from the mean difference to the endpoint 2L.
  have domination (x y : CutProfile) (hx : Admissible L x) (hy : Admissible L y)
      (F : ℝ → ℝ) (cv : ConvexOn ℝ (Icc 0 (2*L)) F) (inc : MonotoneOn F (Icc 0 (2*L))) :
      moment F x y ≤ (2-2*t) * F (halfPriceDiff x y) + 2*t * F (2*L) := by
    let m := halfPriceDiff x y
    have hm : m ∈ Icc 0 (2*L) := ⟨by unfold m halfPriceDiff; positivity, (meanBound hx hy).le⟩
    have he : 2*L ∈ Icc 0 (2*L) := ⟨by positivity, le_rfl⟩
    have hd : 0 < 2*L-m := sub_pos.mpr (meanBound hx hy)
    let k := (F (2*L)-F m)/(2*L-m)
    have kn : 0 ≤ k := div_nonneg (sub_nonneg.mpr (inc hm he hm.2)) hd.le
    have step (i : Fin 6) :
        F |x i-y i| ≤ F m + k*hinge m |x i-y i| := by
      let z := |x i-y i|
      have hz : z ∈ Icc 0 (2*L) := ⟨abs_nonneg _, diff (extent hx i) (extent hy i)⟩
      change F z ≤ F m + k*hinge m z
      rcases le_total z m with h | h
      · exact (inc hz hm h).trans (le_add_of_nonneg_right
          (mul_nonneg kn (le_max_right _ _)))
      let u := (z-m)/(2*L-m)
      have u0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr h) hd.le
      have u1 : u ≤ 1 := div_le_one_of_le₀ (sub_le_sub hz.2 le_rfl) hd.le
      have line := cv.2 hm he (sub_nonneg.mpr u1) u0 (sub_add_cancel 1 u)
      have atZ : (1-u)*m + u*(2*L) = z := by
        unfold u
        field_simp
        ring
      simp only [smul_eq_mul, atZ] at line
      refine line.trans_eq ?_
      rw [hinge, max_eq_left (sub_nonneg.mpr h)]
      unfold u k
      ring
    have sites := add_le_add (add_le_add (add_le_add (step 0) (step 1)) (step 2)) (step 3)
    have bands := add_le_add (step 4) (step 5)
    calc
      _ ≤ 2*F m + k*moment (hinge m) x y := by
        refine (add_le_add (mul_le_mul_of_nonneg_left sites sw.le)
          (mul_le_mul_of_nonneg_left bands tw.le)).trans_eq ?_
        unfold moment s
        ring
      _ ≤ 2*F m + k*(2*t*(2*L-m)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (tailsAll x y hx hy) kn)
      _ = _ := by
        change _ = (2-2*t) * F m + 2*t * F (2*L)
        rw [mul_left_comm k, show k * (2*L-m) = _ from div_mul_cancel₀ _ hd.ne']
        ring
  let f := fun z : ℝ => log (exp z + 1) - z/2
  have der (z : ℝ) : HasDerivAt f (exp z / (exp z + 1) - 1/2) z :=
    (((Real.hasDerivAt_exp z).add_const 1).log (by positivity)).sub ((hasDerivAt_id z).div_const 2)
  have differentiable : Differentiable ℝ f := fun z => (der z).differentiableAt
  have convex : ConvexOn ℝ (Icc 0 (2*L)) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) differentiable.continuous.continuousOn
      differentiable.differentiableOn ?_
    intro a _ b _ h
    rw [(der a).deriv, (der b).deriv, sub_le_sub_iff_right, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Real.exp_le_exp.mpr h]
  have increasing : MonotoneOn f (Icc 0 (2*L)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) differentiable.continuous.continuousOn
      differentiable.differentiableOn ?_
    intro x hx
    have h : 0 ≤ x := (interior_subset hx).1
    rw [(der x).deriv, sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [Real.one_le_exp_iff.mpr h]
  have coshId (r : ℝ) : f r = log 2 + log (cosh (r/2)) := by
    have iden : exp r + 1 = 2 * exp (r/2) * cosh (r/2) := by
      have e : exp r = exp (r/2) * exp (r/2) := by rw [← Real.exp_add, add_halves]
      rw [e, Real.cosh_eq, Real.exp_neg]
      field_simp
    unfold f
    rw [iden, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have combine (a b : ℝ) : log (exp a + exp b) = (a+b)/2 + f |a-b| := by
    have ordered (x y : ℝ) (h : y ≤ x) : log (exp x + exp y) = (x+y)/2 + f |x-y| := by
      have iden : exp x + exp y = exp y * (exp (x-y) + 1) := by
        rw [Real.exp_sub, mul_add, mul_div_cancel₀ _ (Real.exp_pos y).ne', mul_one]
      rw [iden, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        abs_of_nonneg (sub_nonneg.mpr h)]
      unfold f
      ring
    rcases le_total b a with h | h
    · exact ordered a b h
    · rw [add_comm (exp a), add_comm a, abs_sub_comm]
      exact ordered b a h
  have identity (x y : CutProfile) :
      spectralTwo x y = moment f x y - 2*f (halfPriceDiff x y) := by
    have price : squarePrice (stackTwo x y) =
        (squarePrice x + squarePrice y)/2 + moment f x y := by
      simp only [squarePrice, siteSum, stackTwo, combine, moment]
      ring
    have center : |squarePrice x / 2 - squarePrice y / 2| = halfPriceDiff x y := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rfl
    rw [spectralTwo, price, combine, center]
    ring
  have endPt : f (2*L) = log 2 + log (cosh L) := by rw [coshId, mul_div_cancel_left₀ _ two_ne_zero]
  have orig : f 0 = log 2 := by simp [f, one_add_one_eq_two]
  constructor
  · have zero : halfPriceDiff (verticalProfile L) (horizontalProfile L) = 0 := by
      simp [halfPriceDiff, squarePrice, siteSum, verticalProfile, horizontalProfile]
    rw [identity, zero, orig]
    simp [moment, verticalProfile, horizontalProfile, abs_of_pos (by positivity : 0 < 2*L),
      orig, endPt, s]
    ring
  intro x y hx hy
  have m0 : 0 ≤ halfPriceDiff x y := by unfold halfPriceDiff; positivity
  have m2 : halfPriceDiff x y ≤ 2*L := (meanBound hx hy).le
  have centered := domination x y hx hy f convex increasing
  have loss : spectralTwo x y ≤
      2*t * (log (cosh L) - log (cosh (halfPriceDiff x y / 2))) := by
    rw [identity, coshId]
    rw [endPt, coshId] at centered
    linarith only [centered]
  have nonneg : 0 ≤ log (cosh (halfPriceDiff x y / 2)) := by
    have h := increasing (show (0 : ℝ) ∈ Icc 0 (2*L) from ⟨le_rfl, by positivity⟩) ⟨m0, m2⟩ m0
    rw [orig, coshId] at h
    linarith only [h]
  have coef : 0 < 2*t := by positivity
  refine ⟨meanBound hx hy, domination x y hx hy, loss,
    loss.trans (mul_le_mul_of_nonneg_left (sub_le_self _ nonneg) coef.le), ?_⟩
  intro sharp
  by_contra ne
  have p : 0 < halfPriceDiff x y / 2 :=
    half_pos (half_pos (abs_pos.mpr (sub_ne_zero.mpr ne)))
  have pos (r : ℝ) (h : 0 < r) : 0 < log (cosh r) := by
    apply Real.log_pos
    rw [Real.cosh_eq, Real.exp_neg]
    have sq := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))
    have hr := Real.exp_pos r
    field_simp
    linarith only [sq]
  exact (loss.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ (pos _ p)) coef)).ne sharp

/-! ## Angular integrals and block sums -/

open MeasureTheory

noncomputable def singleSpan (a b c d : ℝ) :=
  max 0 (min b (min c d) - a) + max 0 (a - max b (max c d))

noncomputable def pairSpan (a b c d : ℝ) :=
  max 0 (min c d - max a b) + max 0 (min a b - max c d)

noncomputable def cutSpans (a b c d : ℝ) : Fin 7 → ℝ :=
  ![singleSpan a b c d, singleSpan b c d a, singleSpan c d a b, singleSpan d a b c,
    pairSpan a b c d, pairSpan b c d a, pairSpan a c b d]

noncomputable def projectionRanges (a b c d : ℝ) : Fin 7 → ℝ :=
  ![|b-a|, |c-b|, |d-c|, |a-d|, |c-a|, |d-b|,
    max a (max b (max c d)) - min a (min b (min c d))]

noncomputable def tripleRange (b c d : ℝ) := max b (max c d) - min b (min c d)

noncomputable def tripleRanges (a b c d : ℝ) : Fin 4 → ℝ :=
  ![tripleRange b c d, tripleRange c d a, tripleRange d a b, tripleRange a b c]

noncomputable def angularIntegral (f : ℝ → ℝ) : ℝ := (∫ t in (0 : ℝ)..2*π, f t) / 4

noncomputable def projectIntegral {n : ℕ} (r : ℝ) (f : ℝ → ℝ → ℝ → ℝ → Fin n → ℝ)
    (i : Fin n) : ℝ :=
  angularIntegral fun t => f 0 (r * cos t) (r * cos t + sin t) (sin t) i

noncomputable def diagonalLength (r : ℝ) : ℝ := √(1 + r^2)

noncomputable def siteWeight (r : ℝ) : ℝ := (1 + r - diagonalLength r) / 2

def RectangleWeights (r : ℝ) : Prop :=
  projectIntegral r cutSpans =
    ![siteWeight r, siteWeight r, siteWeight r, siteWeight r, diagonalLength r - r, diagonalLength r - 1, 0] ∧
  projectIntegral r projectionRanges = ![r, 1, r, 1, diagonalLength r, diagonalLength r, r+1] ∧
  (∀ i, projectIntegral r tripleRanges i = (r+1+diagonalLength r)/2) ∧
  (∑ i, projectIntegral r cutSpans i) = r+1

noncomputable def angularPrice (r : ℝ) (x : CutProfile) : ℝ :=
  ∑ i : Fin 6, projectIntegral r cutSpans i.castSucc * x i

noncomputable def angularScore {K A B C D : Type} [Field K] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (X : A → B → C → D → K) : ℝ :=
  angularPrice 1 (rawProfile X)

noncomputable def logRadius (d : ℕ) : ℝ := log (((d : ℝ)^2 + 1) / (2 * (d : ℝ)))

def OppositeMatchings (d : ℕ) (x y : CutProfile) : Prop :=
  (x = verticalProfile (log d) ∧ y = horizontalProfile (log d)) ∨
  (x = horizontalProfile (log d) ∧ y = verticalProfile (log d))

noncomputable def maxDifference (z x y : ℝ) := z - max x y

noncomputable def spectralDifference (z x y : ℝ) := z - 2 * log (exp (x/2) + exp (y/2))

def SharpBounds (d : ℕ) (x y : CutProfile) (z a b : ℝ) : Prop :=
  maxDifference z a b ≤ 2*log 2 + 2*(√2-1)*logRadius d ∧
  spectralDifference z a b ≤ 2*(√2-1)*(logRadius d - log (cosh (|a-b|/4))) ∧
  spectralDifference z a b ≤ 2*(√2-1)*logRadius d ∧
  (maxDifference z a b = 2*log 2 + 2*(√2-1)*logRadius d ↔ OppositeMatchings d x y) ∧
  (spectralDifference z a b = 2*(√2-1)*logRadius d ↔ OppositeMatchings d x y)

theorem rectangle_weights (r : ℝ) (hr : 0 < r) : RectangleWeights r := by
  have pos (a : ℝ) : max 0 a = (a+|a|)/2 := by
    rcases le_total 0 a with h|h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have tip (a b d : ℝ) :
      max 0 (min b d-a) + max 0 (a-max b d) = (|b-a|+|d-a|-|b-d|)/2 := by
    rw [pos, pos]
    rcases le_total b d with h|h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm a d, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have single (a b c d : ℝ) (h : a+c = b+d) :
      singleSpan a b c d = (|b-a| + |d-a| - |b-d|)/2 := by
    rw [singleSpan, ← tip, min_comm c, max_comm c, ← min_assoc, ← max_assoc]
    have lo := min_le_left b d
    have hi := min_le_right b d
    have low := le_max_left b d
    have high := le_max_right b d
    congr 1
    · rcases le_total a (min b d) with e|e
      · rw [min_eq_left (show min b d ≤ c by linarith only [e,h,lo,hi])]
      · rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ c).trans e)), max_eq_left (sub_nonpos.mpr e)]
    · rcases le_total (max b d) a with e|e
      · rw [max_eq_left (show c ≤ max b d by linarith only [e,h,low,high])]
      · rw [max_eq_left (sub_nonpos.mpr (e.trans (le_max_left _ c))), max_eq_left (sub_nonpos.mpr e)]
  have pair (a b c d : ℝ) (h : a+c = b+d) :
      pairSpan a b c d = (|c-a| + |b-d|)/2 - |b-a| := by
    unfold pairSpan
    rw [pos, pos]
    rcases le_total a b with e|e
    · have f : d ≤ c := by linarith only [h,e]
      rw [min_eq_right f, max_eq_right e, min_eq_left e, max_eq_left f, abs_sub_comm d b,
        abs_sub_comm a c, abs_of_nonneg (sub_nonneg.mpr e)]
      linarith only [h]
    · have f : c ≤ d := by linarith only [h,e]
      rw [min_eq_left f, max_eq_left e, min_eq_right e, max_eq_right f,
        abs_of_nonpos (sub_nonpos.mpr e)]
      linarith only [h]
  have opp (a b c d : ℝ) (h : a+c = b+d) : pairSpan a c b d = 0 := by
    unfold pairSpan
    have u : min b d ≤ max a c := by
      linarith only [h, min_le_left b d, min_le_right b d, le_max_left a c, le_max_right a c]
    have v : min a c ≤ max b d := by
      linarith only [h, min_le_left a c, min_le_right a c, le_max_left b d, le_max_right b d]
    rw [max_eq_left (sub_nonpos.mpr u), max_eq_left (sub_nonpos.mpr v), add_zero]
  have span (a b c : ℝ) :
      max a b - min a c = b - c + (max 0 (c-a) + max 0 (a-b)) := by
    have maxid : max a b = b + max 0 (a-b) := by
      rcases le_total a b with e|e
      · rw [max_eq_right e, max_eq_left (sub_nonpos.mpr e), add_zero]
      · rw [max_eq_left e, max_eq_right (sub_nonneg.mpr e)]; ring
    have minid : min a c = c - max 0 (c-a) := by
      rcases le_total a c with e|e
      · rw [min_eq_left e, max_eq_right (sub_nonneg.mpr e)]; ring
      · rw [min_eq_right e, max_eq_left (sub_nonpos.mpr e), sub_zero]
    rw [maxid, minid]
    ring
  have tri (a b c : ℝ) : tripleRange a b c = (|b-a| + |c-b| + |a-c|) / 2 := by
    rw [tripleRange, span, tip, max_sub_min_eq_abs, abs_sub_comm c b, abs_sub_comm a c]
    ring
  have full (a b c d : ℝ) (h : a+c = b+d) :
      max a (max b (max c d)) - min a (min b (min c d)) = |b-a| + |d-a| := by
    rw [span]
    change tripleRange b c d + singleSpan a b c d = _
    rw [tri, single a b c d h, show c-b = d-a by linarith only [h],
      show d-c = a-b by linarith only [h], abs_sub_comm a b]
    ring
  have cells (x y : ℝ) : cutSpans 0 x (x+y) y =
      ![(|x|+|y|-|x-y|)/2, (|x|+|y|-|x+y|)/2, (|x|+|y|-|x-y|)/2, (|x|+|y|-|x+y|)/2,
        (|x+y|+|x-y|)/2-|x|, (|x+y|+|x-y|)/2-|y|, 0] := by
    unfold cutSpans
    rw [single 0 x (x+y) y (by ring), single x (x+y) y 0 (by ring),
      single (x+y) y 0 x (by ring), single y 0 x (x+y) (by ring),
      pair 0 x (x+y) y (by ring), pair x (x+y) y 0 (by ring), opp 0 x (x+y) y (by ring)]
    simp only [sub_zero, zero_sub, abs_neg, add_sub_cancel_left, add_sub_cancel_right, show y-(x+y) = -x by ring,
      show x-(x+y) = -y by ring, abs_sub_comm y x, add_comm |y| |x|, add_comm |x-y| |x+y|]
  have ranges (x y : ℝ) :
      projectionRanges 0 x (x+y) y = ![|x|, |y|, |x|, |y|, |x+y|, |x-y|, |x|+|y|] := by
    unfold projectionRanges
    rw [full 0 x (x+y) y (by ring)]
    simp only [sub_zero, zero_sub, abs_neg, add_sub_cancel_left, show y-(x+y) = -x by ring,
      abs_sub_comm y x]
  have triples (x y : ℝ) :
      tripleRanges 0 x (x+y) y =
      ![(|x|+|y|+|x-y|)/2, (|x|+|y|+|x+y|)/2, (|x|+|y|+|x-y|)/2, (|x|+|y|+|x+y|)/2] := by
    unfold tripleRanges
    simp only [tri, sub_zero, zero_sub, abs_neg, add_sub_cancel_left, show y-(x+y) = -x by ring,
      abs_sub_comm y x]
    funext i
    fin_cases i <;> simp <;> ring
  have sine (a : ℝ) : (∫ t in (0 : ℝ)..2*π, |sin (t+a)|) = 4 := by
    have per : Function.Periodic (fun t => |sin t|) π := by
      intro t
      simp [Real.sin_add_pi]
    have half (b : ℝ) : (∫ t in b..b+π, |sin t|) = 2 := by
      rw [per.intervalIntegral_add_eq b 0, zero_add]
      calc
        _ = ∫ t in (0 : ℝ)..π, sin t := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le pi_pos.le]
          exact fun _ h => abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
        _ = 2 := by rw [integral_sin, cos_zero, cos_pi]; norm_num
    rw [intervalIntegral.integral_comp_add_right (fun t => |sin t|) a, zero_add,
      show 2*π+a = a+π+π by ring, ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_sin.abs.intervalIntegrable a (a+π))
        (continuous_sin.abs.intervalIntegrable (a+π) (a+π+π)), half, half]
    norm_num
  have proj (a b : ℝ) : angularIntegral (fun t => |a * cos t + b * sin t|) = √(b^2+a^2) := by
    let z : ℂ := ⟨b,a⟩
    have f : (fun t => |a * cos t + b * sin t|) = fun t => ‖z‖ * |sin (t + z.arg)| := by
      funext t
      rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul, Real.sin_add, mul_add,
        mul_left_comm _ (sin t), mul_left_comm _ (cos t),
        Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      change |a * cos t + b * sin t| = |sin t * b + cos t * a|
      congr 1
      ring
    rw [angularIntegral, f, intervalIntegral.integral_const_mul, sine, mul_div_cancel_right₀ _ (by norm_num)]
    rw [Complex.norm_def]
    simp [Complex.normSq_apply, z, pow_two]
  have plus {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      angularIntegral (fun t => f t + g t) = angularIntegral f + angularIntegral g := by
    unfold angularIntegral
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), add_div]
  have minus {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      angularIntegral (fun t => f t - g t) = angularIntegral f - angularIntegral g := by
    unfold angularIntegral
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_div]
  have half (f : ℝ → ℝ) : angularIntegral (fun t => f t / 2) = angularIntegral f / 2 := by
    unfold angularIntegral
    rw [intervalIntegral.integral_div]
    ring
  let x := fun t => |r * cos t|
  let y := fun t => |sin t|
  let p := fun t => |r * cos t + sin t|
  let q := fun t => |r * cos t - sin t|
  have hx : Continuous x := (continuous_const.mul continuous_cos).abs
  have hy : Continuous y := continuous_sin.abs
  have hp : Continuous p := ((continuous_const.mul continuous_cos).add continuous_sin).abs
  have hq : Continuous q := ((continuous_const.mul continuous_cos).sub continuous_sin).abs
  have ex : angularIntegral x = r := by simpa [x, abs_of_pos hr, Real.sqrt_sq hr.le] using proj r 0
  have ey : angularIntegral y = 1 := by simpa [y] using proj 0 1
  have ep : angularIntegral p = diagonalLength r := by simpa [p, diagonalLength] using proj r 1
  have eq : angularIntegral q = diagonalLength r := by simpa [q, diagonalLength, sub_eq_add_neg] using proj r (-1)
  have corner (g : ℝ → ℝ) (hg : Continuous g) (eg : angularIntegral g = diagonalLength r) :
      angularIntegral (fun t => (x t + y t - g t)/2) = siteWeight r := by
    rw [half, minus (f := fun t => x t + y t) (hx.add hy) hg, plus hx hy, ex, ey, eg, siteWeight, add_comm r]
  have middle (g : ℝ → ℝ) (hg : Continuous g) :
      angularIntegral (fun t => (p t + q t)/2 - g t) = diagonalLength r - angularIntegral g := by
    rw [minus (f := fun t => (p t + q t)/2) ((hp.add hq).div_const 2) hg, half, plus hp hq, ep, eq]
    ring
  have triangle (g : ℝ → ℝ) (hg : Continuous g) (eg : angularIntegral g = diagonalLength r) :
      angularIntegral (fun t => (x t + y t + g t)/2) = (r+1+diagonalLength r)/2 := by
    rw [half, plus (f := fun t => x t + y t) (hx.add hy) hg, plus hx hy, ex, ey, eg]
  have ws : projectIntegral r cutSpans =
      ![siteWeight r, siteWeight r, siteWeight r, siteWeight r, diagonalLength r-r, diagonalLength r-1, 0] := by
    funext i
    unfold projectIntegral
    simp only [cells]
    fin_cases i
    · exact corner q hq eq
    · exact corner p hp ep
    · exact corner q hq eq
    · exact corner p hp ep
    · exact (middle x hx).trans (congrArg (diagonalLength r - ·) ex)
    · exact (middle y hy).trans (congrArg (diagonalLength r - ·) ey)
    · change angularIntegral (fun _ => 0) = 0
      simp [angularIntegral]
  refine ⟨ws, ?_, ?_, ?_⟩
  · funext i
    unfold projectIntegral
    simp only [ranges]
    fin_cases i
    · exact ex
    · exact ey
    · exact ex
    · exact ey
    · exact ep
    · exact eq
    · exact (plus hx hy).trans (congrArg₂ (· + ·) ex ey)
  · intro i
    unfold projectIntegral
    simp only [triples]
    fin_cases i
    · exact triangle q hq eq
    · exact triangle p hp ep
    · exact triangle q hq eq
    · exact triangle p hp ep
  · rw [ws]
    simp [Fin.sum_univ_succ, siteWeight]
    ring

theorem valid_input_profile {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] {d : ℕ} {X : A → B → C → D → K} (h : ValidInput d X) :
    Admissible (log d) (rawProfile X) ∧ (∀ i, exp (rawProfile X i) = (rawRanks X i : ℝ)) := by
  obtain ⟨⟨a,b,c,e,ne⟩,ha,hb,hc,he⟩ := h
  have cap {I : Type} [Fintype I] (i : I) (hi : Fintype.card I ≤ d) :
      log (Fintype.card I) ≤ log d :=
    Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)) (Nat.cast_le.mpr hi)
  exact admissible_rawProfile K A B C D X _ ⟨a,b,c,e,ne⟩ (cap a ha) (cap b hb) (cap c hc) (cap e he)

theorem square_crofton_and_direct_sum :
    (∀ r : ℝ, 0 < r → RectangleWeights r) ∧
    projectIntegral 1 cutSpans = ![1-√2/2, 1-√2/2, 1-√2/2, 1-√2/2, √2-1, √2-1, 0] ∧
    (∀ x : CutProfile, angularPrice 1 x = squarePrice x) ∧
    (∀ (K A B C D E F G H : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype E] [Fintype F] [Fintype G] [Fintype H]
      (X : A → B → C → D → K) (Y : E → F → G → H → K) (i : Fin 6),
      rawRanks (blockSum X Y) i = rawRanks X i + rawRanks Y i) ∧
    (∀ (K A B C D : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (X Y : A → B → C → D → K) (i : Fin 6), rawRanks (X+Y) i ≤ rawRanks X i + rawRanks Y i) ∧
    (∀ (K A B C D E F G H : Type) [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype E] [Fintype F] [Fintype G] [Fintype H] (d : ℕ) (X : A → B → C → D → K)
      (Y : E → F → G → H → K), 1 < d → ValidInput d X → ValidInput d Y →
      rawProfile (blockSum X Y) = stackTwo (rawProfile X) (rawProfile Y) ∧
      SharpBounds d (rawProfile X) (rawProfile Y) (angularScore (blockSum X Y)) (angularScore X) (angularScore Y)) ∧
    (∀ (K : Type) [Field K] (d : ℕ), 1 < d →
      ValidInput d (matchingTensor K d) ∧ ValidInput d (turnArray (matchingTensor K d)) ∧
      maxDifference (angularScore (blockSum (matchingTensor K d) (turnArray (matchingTensor K d))))
        (angularScore (matchingTensor K d)) (angularScore (turnArray (matchingTensor K d))) =
          2*log 2 + 2*(√2-1)*logRadius d ∧
      spectralDifference (angularScore (blockSum (matchingTensor K d) (turnArray (matchingTensor K d))))
        (angularScore (matchingTensor K d)) (angularScore (turnArray (matchingTensor K d))) =
          2*(√2-1)*logRadius d) := by
  classical
  have geometry := rectangle_weights
  have matchings := matching_profiles
  have weights : projectIntegral 1 cutSpans =
      ![1-√2/2, 1-√2/2, 1-√2/2, 1-√2/2, √2-1, √2-1, 0] := by
    rw [(geometry 1 one_pos).1]
    have diag : diagonalLength 1 = √2 := by norm_num [diagonalLength]
    rw [show siteWeight 1 = 1-√2/2 by unfold siteWeight; rw [diag]; ring, diag]
  have compat (x : CutProfile) : angularPrice 1 x = squarePrice x := by
    unfold angularPrice
    rw [weights]
    simp [Fin.sum_univ_succ, squarePrice, siteSum, s, t]
    ring
  have extremal {d : ℕ} (hd : 1 < d) (x y : CutProfile) (hx : Admissible (log d) x)
      (hy : Admissible (log d) y) :
      SharpBounds d x y (squarePrice (stackTwo x y)) (squarePrice x) (squarePrice y) := by
    have gt : (1 : ℝ) < d := by exact_mod_cast hd
    have dp : (0 : ℝ) < d := zero_lt_one.trans gt
    have hL := Real.log_pos gt
    have radius : logRadius d = log (cosh (log d)) := by
      rw [logRadius, Real.cosh_eq, Real.exp_neg, Real.exp_log dp]
      congr 1
      field_simp
    obtain ⟨attained, all⟩ := square_logsum_stability (log d) hL
    obtain ⟨_,_,loss,cap,eqCost⟩ := all x y hx hy
    have center : halfPriceDiff x y / 2 = |squarePrice x - squarePrice y| / 4 := by
      unfold halfPriceDiff
      ring
    rw [center] at loss
    have equalCost : OppositeMatchings d x y → squarePrice x = squarePrice y := by
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
        simp [squarePrice, verticalProfile, horizontalProfile, siteSum]
    have relation (hc : squarePrice x = squarePrice y) :
        gapTwo x y = spectralTwo x y + 2*log 2 := by
      rw [gapTwo, spectralTwo, hc, max_self, ← two_mul, Real.log_mul two_ne_zero
        (Real.exp_pos _).ne', Real.log_exp]
      ring
    have price (a b : ℝ) : 2*log (exp (a/2)+exp (b/2)) ≤ max a b + 2*log 2 := by
      have h := add_le_add (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b)
        (by norm_num : (0:ℝ) ≤ 2))) (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (le_max_right a b) (by norm_num : (0:ℝ) ≤ 2)))
      have q := Real.log_le_log (by positivity) h
      rw [← two_mul, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at q
      linarith only [q]
    have compare : gapTwo x y ≤ 2*log 2 + spectralTwo x y := by
      unfold gapTwo spectralTwo
      linarith only [price (squarePrice x) (squarePrice y)]
    have unique (h : spectralTwo x y = 2*t*log (cosh (log d))) :
        OppositeMatchings d x y := by
      obtain ⟨_,_,_,_,_,_,bounds⟩ := sharp_square_trace_defect
      obtain ⟨_,_,_,_,_,_,_,_,bound⟩ := bounds (log d) hL
      apply (bound x y hx hy).2.2.mp
      rw [relation (eqCost h), h, add_comm]
      rfl
    have logwin : spectralTwo x y = 2*t*log (cosh (log d)) ↔ OppositeMatchings d x y := by
      refine ⟨unique, ?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact attained
      · have symm : stackTwo (horizontalProfile (log d)) (verticalProfile (log d)) =
            stackTwo (verticalProfile (log d)) (horizontalProfile (log d)) :=
          funext fun i => congrArg log (add_comm _ _)
        unfold spectralTwo at attained ⊢
        rw [symm, add_comm]
        exact attained
    unfold SharpBounds
    rw [radius]
    refine ⟨compare.trans (add_le_add le_rfl cap), loss, cap, ?_, logwin⟩
    change gapTwo x y = 2*log 2 + 2*t*log (cosh (log d)) ↔ OppositeMatchings d x y
    constructor
    · intro e
      apply unique
      linarith only [e, compare, cap]
    · intro win
      rw [relation (equalCost win), logwin.mpr win, add_comm]
  have transfer {K A B C D E F G H : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
      [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
      (d : ℕ) (X : A → B → C → D → K) (Y : E → F → G → H → K) (hd : 1 < d)
      (hx : ValidInput d X) (hy : ValidInput d Y) :
      rawProfile (blockSum X Y) = stackTwo (rawProfile X) (rawProfile Y) ∧
      SharpBounds d (rawProfile X) (rawProfile Y) (angularScore (blockSum X Y)) (angularScore X) (angularScore Y) := by
    obtain ⟨vx,rx⟩ := valid_input_profile hx
    obtain ⟨vy,ry⟩ := valid_input_profile hy
    have stack : rawProfile (blockSum X Y) = stackTwo (rawProfile X) (rawProfile Y) := by
      funext i
      rw [stackTwo, rx i, ry i, rawProfile, Rank.addCuts X Y i, Nat.cast_add]
    refine ⟨stack, ?_⟩
    unfold angularScore
    rw [stack, compat, compat, compat]
    exact extremal hd _ _ vx vy
  refine ⟨geometry, weights, compat, (by intros; apply Rank.addCuts), @ordinary, @transfer, ?_⟩
  intro K _ d hd
  let i : Fin d := ⟨0, Nat.zero_lt_of_lt hd⟩
  have ne : matchingTensor K d i i i i ≠ 0 := by simp [matchingTensor]
  have cap : Fintype.card (Fin d) ≤ d := (Fintype.card_fin _).le
  have hx : ValidInput d (matchingTensor K d) := ⟨⟨i,i,i,i,ne⟩,cap,cap,cap,cap⟩
  have hy : ValidInput d (turnArray (matchingTensor K d)) := ⟨⟨i,i,i,i,ne⟩,cap,cap,cap,cap⟩
  obtain ⟨_,_,_,g,s⟩ := (transfer d _ _ hd hx hy).2
  have win : OppositeMatchings d (rawProfile (matchingTensor K d)) (rawProfile (turnArray (matchingTensor K d))) :=
    .inl (matchings K d hd)
  exact ⟨hx,hy,g.mpr win,s.mpr win⟩

/-! ## Finite direct sums -/

variable {K : Type} [Field K]

theorem ranks_combine (X Y : Array4 K) (i : Fin 6) :
    flatteningRanks (combine X Y) i = flatteningRanks X i + flatteningRanks Y i := by
  obtain ⟨A,B,C,D,a,b,c,d,X⟩ := X
  obtain ⟨E,F,G,H,e,f,g,h,Y⟩ := Y
  exact @Rank.addCuts K _ A B C D E F G H a b c d e f g h X Y i

theorem ranks_directSum (m : ℕ) [NeZero m] (X : Fin m → Array4 K) (i : Fin 6) :
    flatteningRanks (directSum X) i = ∑ j, flatteningRanks (X j) i := by
  have fold (xs : List (Array4 K)) (Z : Array4 K) :
      flatteningRanks (xs.foldr combine Z) i = (xs.map (fun Y => flatteningRanks Y i)).sum + flatteningRanks Z i := by
    induction xs with
    | nil => simp
    | cons y ys ih => rw [List.foldr_cons,ranks_combine,ih,List.map_cons,List.sum_cons,add_assoc]
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [directSum,List.ofFn_succ,List.tail_cons,fold,List.map_ofFn,List.sum_ofFn,Fin.sum_univ_succ,add_comm]
    rfl

theorem valid_array_profile (n : ℕ) (X : Array4 K) (ok : ValidArray n X) :
    Admissible (log n) (logProfile X) ∧ (∀ i, exp (logProfile X i) = (flatteningRanks X i:ℝ)) := by
  obtain ⟨A,B,C,D,a,b,c,d,X⟩ := X
  exact @valid_input_profile K A B C D _ a b c d n X ok

theorem directSum_score (n m : ℕ) [NeZero m] (X : Fin m → Array4 K) (ok : ∀ j, ValidArray n (X j)) :
    logProfile (directSum X) = stack (fun j => logProfile (X j)) ∧
    arrayGap X = directSumGap squareWeights (fun j => logProfile (X j)) := by
  have eq : logProfile (directSum X) = stack (fun j => logProfile (X j)) := by
    funext i
    rw [logProfile,ranks_directSum,Nat.cast_sum,stack]
    exact congrArg log (Finset.sum_congr rfl fun j _ => ((valid_array_profile n _ (ok j)).2 i).symm)
  exact ⟨eq,by unfold arrayGap arrayCharge directSumGap highest;rw [eq]⟩

end SquareCutRank
