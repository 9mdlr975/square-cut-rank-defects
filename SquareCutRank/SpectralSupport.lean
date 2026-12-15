import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SquareCutRank.Defs

/-!
# Spectral support
The supporting line bounds the mean of the four singleton ranks and the mean
of the two paired ranks. Integrality excludes equality for every finite list.
-/

namespace SquareCutRank

open Real Set Filter Topology

namespace Support

def Patterns (L : ℝ) : Prop :=
  ∀ k u v : ℝ, (k=2 ∨ k=3 ∨ k=4) →
    ((u=L ∧ v=0) ∨ (u=k*L/2 ∧ v=0) ∨ (u=k*L/2 ∧ v=k*L/2)) →
    eta L * (k*exp L + (4-k)) + 2*(exp u + exp v) ≤
      4*D L*exp ((s*(k*L)+t*(u+v))/2)

def Plane (L a b c d u v : ℝ) : Prop :=
  eta L*(exp a+exp b+exp c+exp d)+2*(exp u+exp v) ≤
    4*D L*exp ((s*(a+b+c+d)+t*(u+v))/2)

/-- The nine extremal patterns at which the exponential inequality is tested. -/
theorem support_patterns (L : ℝ) (large : 6 ≤ exp L) : Patterns L := by
  have t1 : 1/3 < t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4 / 3)).mpr (by norm_num : (4 / 3:ℝ)^2 < 2)]
  have t2 : t < 5/12 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 17/12)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have lp : 0 < L := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; linarith only [large])
  have zp : 0 < z L := Real.exp_pos _
  have hp : 0 < eta L := by unfold eta; positivity
  have mp : 0 < M L := by unfold M; positivity
  have dp : 0 < D L := add_pos hp mp
  -- Algebraic lower bounds for the few fractional powers left at contacts.
  let r := exp (L/4)
  have rp : 0 < r := Real.exp_pos _
  have one : 1 ≤ r := Real.one_le_exp_iff.mpr (by positivity)
  have pow (n : ℕ) : r^n = exp ((n:ℝ)*(L/4)) := (Real.exp_nat_mul _ _).symm
  have two : exp (L/2) = r^2 := by rw [pow]; push_cast; congr 1; ring
  have four : exp L = r^4 := by rw [pow]; push_cast; congr 1; ring
  have six : exp (3*L/2) = r^6 := by rw [pow]; push_cast; congr 1; ring
  have eight : exp (2*L) = r^8 := by rw [pow]; push_cast; congr 1; ring
  have cap : 25/16 ≤ r := by
    apply (pow_le_pow_iff_left₀ (by norm_num) rp.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [← four]
    exact le_trans (by norm_num : (25/16:ℝ)^4 ≤ 6) large
  have at₂ (x : ℝ) (h : 1 ≤ x) : ((11*x+3)/(3*x+11))^7 ≤ x^4 := by
    obtain ⟨a,p,rfl⟩ := le_iff_exists_nonneg_add.mp h
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  have active : 1 ≤ r^2 := one_le_pow₀ one
  have s₂ : r^2*(5/4) ≤ exp ((s*(2*L)+t*(L+L))/2) := by
    have step : 5/4 ≤ exp (t*L/2) := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (6:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul]
      push_cast
      exact le_trans (by norm_num : (5/4:ℝ)^6 ≤ 6)
        (large.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right t1.le lp.le])))
    refine (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_
    rw [← two,← Real.exp_add]
    congr 1
    linarith only [congrArg (· * L) law]
  have s₃ : r^2*((11*r+3)/(3*r+11)) ≤ exp ((s*(3*L)+t*(L+0))/2) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by decide : (7:ℕ) ≠ 0)).mp
    rw [mul_pow]
    conv_rhs => rw [← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (at₂ _ one) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add,pow]
    push_cast
    exact Real.exp_le_exp.mpr (by
      linarith only [congrArg (· * L) law,mul_le_mul_of_nonneg_right t2.le lp.le,lp])
  have s₄ : r^2*((11*r^2+3)/(3*r^2+11)) ≤ exp ((s*(4*L)+t*(L+0))/2) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by decide : (7:ℕ) ≠ 0)).mp
    rw [mul_pow]
    conv_rhs => rw [← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (at₂ _ active) (by positivity)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,pow]
    push_cast
    exact Real.exp_le_exp.mpr (by
      linarith only [congrArg (· * L) law,mul_le_mul_of_nonneg_right t2.le lp.le,lp])
  have u₄ : r^4*2 ≤ exp ((s*(4*L)+t*(2*L+2*L))/2) := by
    have lt : 2/5 ≤ t := by
      unfold t
      linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 7/5)).mpr (by norm_num : (7/5:ℝ)^2 < 2)]
    have step : 2 ≤ exp (t*L) := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (5:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul]
      push_cast
      refine le_trans (by norm_num : (2:ℝ)^5 ≤ 6^2) ((pow_le_pow_left₀ (by norm_num) large 2).trans ?_)
      rw [pow_two,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right lt lp.le])
    refine (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_
    rw [← four,← Real.exp_add]
    congr 1
    linarith only [congrArg (· * L) law]
  have η : eta L = r^2+1+1/r^2 := by rw [eta,z,two]
  have Δ : D L = r^2+1+1/r^2+(r^4+1/r^4)/2 := by rw [D,η,M,four]
  have branch (k u v w : ℝ) (h : w ≤ exp ((s*(k*L)+t*(u+v))/2))
      (b : eta L*(k*exp L+(4-k))+2*(exp u+exp v) ≤ 4*D L*w) :
      eta L*(k*exp L+(4-k))+2*(exp u+exp v) ≤ 4*D L*exp ((s*(k*L)+t*(u+v))/2) :=
    b.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have st := congrArg (· * L) law
  have dbl : 2*L/2 = L := by ring
  have twice : 4*L/2 = 2*L := by ring
  have side : eta L*(2*exp L+(4-2))+2*(exp L+exp 0) ≤ 4*D L*exp ((s*(2*L)+t*(L+0))/2) := by
    rw [show (s*(2*L)+t*(L+0))/2 = L/2 by linarith only [st],η,Δ,four,Real.exp_zero,two]
    exact le_of_eq (by field_simp; ring)
  obtain ⟨shift,nonneg,eqr⟩ := le_iff_exists_nonneg_add.mp cap
  intro k u v k0 uv
  rcases k0 with rfl|rfl|rfl <;> rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact side
  · rw [dbl]; exact side
  · rw [dbl]
    refine branch _ _ _ _ s₂ ?_
    rw [η,Δ,four]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · refine branch _ _ _ _ s₃ ?_
    rw [η,Δ,four,Real.exp_zero]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · rw [show (s*(3*L)+t*(3*L/2+0))/2 = 3*(L/4) by linarith only [st],
      show exp (3*(L/4)) = r^3 by rw [pow]; norm_num,η,Δ,four,six,Real.exp_zero]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · refine branch _ _ _ (r^4) ?_ ?_
    · rw [← four]
      exact Real.exp_le_exp.mpr (by linarith only [st,mul_le_mul_of_nonneg_right t1.le lp.le])
    rw [η,Δ,four,six]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · refine branch _ _ _ _ s₄ ?_
    rw [η,Δ,four,Real.exp_zero]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · rw [twice,show (s*(4*L)+t*(2*L+0))/2 = L by linarith only [st],
      η,Δ,four,eight,Real.exp_zero]
    exact le_of_eq (by field_simp; ring)
  · rw [twice]
    refine branch _ _ _ _ u₄ ?_
    rw [η,Δ,four,eight]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity

theorem normalized_rank_support (L : ℝ) (large : 6 ≤ exp L) :
    ∀ X : CutProfile, BoundedCone L X → eta L*leftMean X+rightMean X ≤ D L*spectralRate X := by
  have zp : 0 < z L := Real.exp_pos _
  have hp : 0 < eta L := by unfold eta; positivity
  have mp : 0 < M L := by unfold M; positivity
  have dp : 0 < D L := add_pos hp mp
  have edges := support_patterns L large
  -- One site is already at the local maximum l. A linear objective
  -- on the other three sites only needs the seven nonzero box corners.
  have binary (p q r l a b c : ℝ) (xp : 0 ≤ a) (yp : 0 ≤ b) (zp : 0 ≤ c)
      (ax : a ≤ l) (by' : b ≤ l) (cz : c ≤ l) (many : l ≤ a+b+c) :
      ∃ i j k : ℝ, (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧ 1 ≤ i+j+k ∧
      p*a+q*b+r*c ≤ (p*i+q*j+r*k)*l := by
    let m := max (max p q) r
    by_cases n : m ≤ 0
    · have step : p*a+q*b+r*c ≤ m*l :=
        (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (show p ≤ m from (le_max_left _ _).trans (le_max_left _ _)) xp)
          (mul_le_mul_of_nonneg_right (show q ≤ m from (le_max_right _ _).trans (le_max_left _ _)) yp))
          (mul_le_mul_of_nonneg_right (show r ≤ m from le_max_right _ _) zp)).trans (by
            rw [← mul_add,← mul_add]
            exact mul_le_mul_of_nonpos_left many n)
      rcases le_total (max p q) r with h|h
      · exact ⟨0,0,1,Or.inl rfl,Or.inl rfl,Or.inr rfl,by norm_num,
          by simpa [m,max_eq_right h] using step⟩
      unfold m at step
      rw [max_eq_left h] at step
      rcases le_total p q with e|e
      · exact ⟨0,1,0,Or.inl rfl,Or.inr rfl,Or.inl rfl,by norm_num,
          by simpa [max_eq_right e] using step⟩
      exact ⟨1,0,0,Or.inr rfl,Or.inl rfl,Or.inl rfl,by norm_num,
        by simpa [max_eq_left e] using step⟩
    let use := fun x : ℝ => if 0 < x then (1:ℝ) else 0
    have bit (x : ℝ) : use x = 0 ∨ use x = 1 := by unfold use; split <;> simp
    have part (x y : ℝ) (a : 0 ≤ y) (b : y ≤ l) : x*y ≤ x*use x*l := by
      unfold use
      split
      · next h => simpa using mul_le_mul_of_nonneg_left b h.le
      · next h => simpa using mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) a
    refine ⟨use p,use q,use r,bit p,bit q,bit r,?_,?_⟩
    · unfold m at n
      rw [max_le_iff,max_le_iff] at n
      unfold use
      split_ifs <;> norm_num
      exact (n ⟨⟨le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩,le_of_not_gt (by assumption)⟩).elim
    linarith only [part p a xp ax,part q b yp by',part r c zp cz]
  -- Once the total S of the sites is fixed, both bands lie in [0,S/2]
  -- and their sum is at least l. These are the five possible linear supports.
  have polar (l a b c u v A B C E P Q T : ℝ)
      (hp : 0 ≤ l) (cap : l ≤ L) (x : 0 ≤ a) (y : 0 ≤ b) (z : 0 ≤ c)
      (ax : a ≤ l) (by' : b ≤ l) (cz : c ≤ l) (many : l ≤ a+b+c)
      (pu : 0 ≤ u) (pv : 0 ≤ v) (hu : 2*u ≤ l+a+b+c) (hv : 2*v ≤ l+a+b+c) (uv : l ≤ u+v)
      (zero : 0 ≤ T)
      (check : ∀ i j k m n w : ℝ, (i=0 ∨ i=1) → (j=0 ∨ j=1) → (k=0 ∨ k=1) →
        m = 1+i+j+k → (m=2 ∨ m=3 ∨ m=4) →
        ((n=1 ∧ w=0) ∨ (n=0 ∧ w=1) ∨ (n=m/2 ∧ w=0) ∨ (n=0 ∧ w=m/2) ∨
          (n=m/2 ∧ w=m/2)) →
        (A+B*i+C*j+E*k+P*n+Q*w)*L ≤ T) :
      A*l+B*a+C*b+E*c+P*u+Q*v ≤ T := by
    have select (f g : ℝ) (h : P*u+Q*v ≤ f*(l+a+b+c)+g*l)
        (available : ∀ m : ℝ, ∃ n w,
          ((n=1 ∧ w=0) ∨ (n=0 ∧ w=1) ∨ (n=m/2 ∧ w=0) ∨ (n=0 ∧ w=m/2) ∨
            (n=m/2 ∧ w=m/2)) ∧ f*m+g=P*n+Q*w) :
        A*l+B*a+C*b+E*c+P*u+Q*v ≤ T := by
      obtain ⟨i,j,k,p,q,r,lo,e⟩ := binary (B+f) (C+f) (E+f) l a b c x y z ax by' cz many
      let m := 1+i+j+k
      have mh : m=2 ∨ m=3 ∨ m=4 := by
        unfold m
        rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> rcases r with rfl|rfl <;>
          (norm_num <;> linarith only [lo])
      obtain ⟨n,w,possible,eq⟩ := available m
      have bound := check i j k m n w p q r rfl mh possible
      have squarePrice : (A+B*i+C*j+E*k+P*n+Q*w)*l ≤ T := by
        rcases le_total 0 (A+B*i+C*j+E*k+P*n+Q*w) with t|t
        · exact (mul_le_mul_of_nonneg_left cap t).trans bound
        exact (mul_nonpos_of_nonpos_of_nonneg t hp).trans zero
      unfold m at eq
      linarith only [squarePrice,h,e,congrArg (· * l) eq]
    rcases le_total 0 P with p|p <;> rcases le_total 0 Q with q|q
    · refine select ((P+Q)/2) 0 (by linarith only [mul_le_mul_of_nonneg_left hu p,mul_le_mul_of_nonneg_left hv q]) ?_
      exact fun m => ⟨m/2,m/2,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))),by ring⟩
    · refine select (P/2) 0 (by linarith only [mul_le_mul_of_nonneg_left hu p,mul_nonpos_of_nonpos_of_nonneg q pv]) ?_
      exact fun m => ⟨m/2,0,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),by ring⟩
    · refine select (Q/2) 0 (by linarith only [mul_nonpos_of_nonpos_of_nonneg p pu,mul_le_mul_of_nonneg_left hv q]) ?_
      exact fun m => ⟨0,m/2,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),by ring⟩
    rcases le_total P Q with ge|ge
    · refine select 0 Q (by linarith only [mul_le_mul_of_nonneg_right ge pu,mul_le_mul_of_nonpos_left uv q]) ?_
      exact fun _ => ⟨0,1,Or.inr (Or.inl ⟨rfl,rfl⟩),by ring⟩
    refine select 0 P (by linarith only [mul_le_mul_of_nonneg_right ge pv,mul_le_mul_of_nonpos_left uv p]) ?_
    exact fun _ => ⟨1,0,Or.inl ⟨rfl,rfl⟩,by ring⟩
  have anchor (l a b c u v : ℝ) (h0 : 0 ≤ l) (cap : l ≤ L)
      (x : 0 ≤ a) (y : 0 ≤ b) (z : 0 ≤ c)
      (ax : a ≤ l) (by' : b ≤ l) (cz : c ≤ l) (many : l ≤ a+b+c)
      (pu : 0 ≤ u) (pv : 0 ≤ v) (hu : 2*u ≤ l+a+b+c) (hv : 2*v ≤ l+a+b+c) (uv : l ≤ u+v) :
      Plane L l a b c u v := by
    let h := (s*(l+a+b+c)+t*(u+v))/2
    let value := fun a b c d u v g : ℝ =>
      eta L*exp (a-g)+eta L*exp (b-g)+eta L*exp (c-g)+eta L*exp (d-g)+
      2*exp (u-g)+2*exp (v-g)
    have back (a b c d u v g : ℝ) :
        value a b c d u v g * exp g =
        eta L*(exp a+exp b+exp c+exp d)+2*(exp u+exp v) := by
      simp only [value,add_mul,mul_assoc,← Real.exp_add,sub_add_cancel]
      ring
    let W := value l a b c u v h
    let A := eta L*exp (l-h) - s*W/2
    let B := eta L*exp (a-h) - s*W/2
    let C := eta L*exp (b-h) - s*W/2
    let E := eta L*exp (c-h) - s*W/2
    let P := 2*exp (u-h) - t*W/2
    let Q := 2*exp (v-h) - t*W/2
    let T := A*l+B*a+C*b+E*c+P*u+Q*v + (4*D L-W)
    have touch (i j k n p q : ℝ) (ok : Plane L i j k n p q) :
        A*i+B*j+C*k+E*n+P*p+Q*q ≤ T := by
      let g := (s*(i+j+k+n)+t*(p+q))/2
      have major : value i j k n p q g ≤ 4*D L := by
        apply le_of_mul_le_mul_right _ (Real.exp_pos g)
        rw [back]
        exact ok
      have lower (w x y : ℝ) (pos : 0 ≤ w) :
          w*exp (x-h)*(y-x+h-g+1) ≤ w*exp (y-g) := by
        refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)).trans_eq ?_
        rw [mul_assoc,← Real.exp_add,show x-h+(y-x+h-g)=y-g by ring]
      have eq : W = eta L*exp (l-h)+eta L*exp (a-h)+eta L*exp (b-h)+eta L*exp (c-h)+
          2*exp (u-h)+2*exp (v-h) := rfl
      have e : W*(g-h) = W*((s*(i+j+k+n)+t*(p+q))/2-(s*(l+a+b+c)+t*(u+v))/2) := rfl
      unfold T A B C E P Q
      unfold value at major
      linarith only [major,e,congrArg (· * (h-g+1)) eq,lower _ l i hp.le,lower _ a j hp.le,
        lower _ b k hp.le,lower _ c n hp.le,lower 2 u p (by norm_num),lower 2 v q (by norm_num)]
    have origin : Plane L 0 0 0 0 0 0 := by
      have q : 1 ≤ M L := by
        unfold M
        linarith only [large,one_div_pos.mpr (Real.exp_pos L)]
      simp only [Plane,D,add_zero,mul_zero,zero_div,Real.exp_zero]
      linarith only [q]
    have zero := touch _ _ _ _ _ _ origin
    simp only [mul_zero,add_zero] at zero
    have vertex (i j k m n w : ℝ) (pi : i=0 ∨ i=1) (pj : j=0 ∨ j=1) (pk : k=0 ∨ k=1)
        (mo : m=1+i+j+k) (mh : m=2 ∨ m=3 ∨ m=4)
        (bands : (n=1 ∧ w=0) ∨ (n=0 ∧ w=1) ∨ (n=m/2 ∧ w=0) ∨ (n=0 ∧ w=m/2) ∨
          (n=m/2 ∧ w=m/2)) : (A+B*i+C*j+E*k+P*n+Q*w)*L ≤ T := by
      have bit (i : ℝ) (p : i=0 ∨ i=1) : exp (i*L) = i*exp L+(1-i) := by
        rcases p with rfl|rfl <;> simp
      have sum : L+i*L+j*L+k*L = m*L := by rw [mo]; ring
      have value : exp L+exp (i*L)+exp (j*L)+exp (k*L) = m*exp L+(4-m) := by
        rw [bit _ pi,bit _ pj,bit _ pk,mo]
        ring
      have ok : Plane L L (i*L) (j*L) (k*L) (n*L) (w*L) := by
        rw [Plane,sum,value]
        have low := edges m L 0 mh (.inl ⟨rfl,rfl⟩)
        have up := edges m (m*L/2) 0 mh (.inr (.inl ⟨rfl,rfl⟩))
        have both := edges m (m*L/2) (m*L/2) mh (.inr (.inr ⟨rfl,rfl⟩))
        rcases bands with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp only [one_mul,zero_mul,show m/2*L=m*L/2 by ring]
        · exact low
        · rw [add_comm (exp 0),add_comm 0]; exact low
        · exact up
        · rw [add_comm (exp 0),add_comm 0]; exact up
        exact both
      exact le_trans (le_of_eq (by ring)) (touch _ _ _ _ _ _ ok)
    have high := polar l a b c u v A B C E P Q T h0 cap x y z ax by' cz many pu pv hu hv uv zero vertex
    unfold T at high
    have best : W ≤ 4*D L := by linarith only [high]
    rw [Plane,← back _ _ _ _ _ _ h]
    exact mul_le_mul_of_nonneg_right best (Real.exp_pos _).le
  intro X ad
  obtain ⟨⟨nn,⟨ab,ba,w⟩,⟨ce,ec,w'⟩,⟨bc,cb,y⟩,⟨ea,ae,y'⟩,p,q,r,k⟩,l,m,n,o⟩ := ad
  have sumU : 2*X 4 ≤ X 0+X 1+X 2+X 3 := by linarith only [w,w']
  have sumV : 2*X 5 ≤ X 0+X 1+X 2+X 3 := by linarith only [y,y']
  have left : Plane L (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) := by
    rcases le_total (max (X 2) (X 3)) (max (X 0) (X 1)) with h|h
    · rcases le_total (X 1) (X 0) with b|b
      · rw [max_eq_left b,max_le_iff] at h
        exact anchor _ _ _ _ _ _ (nn 0) l (nn 1) (nn 2) (nn 3) b h.1 h.2
          (by linarith only [ab,w']) (nn 4) (nn 5) sumU sumV p
      rw [max_eq_right b,max_le_iff] at h
      have f := anchor _ _ _ _ _ _ (nn 1) m (nn 0) (nn 2) (nn 3) b h.1 h.2
        (by linarith only [ba,w']) (nn 4) (nn 5) (by simpa only [add_assoc,add_comm,add_left_comm] using sumU)
        (by simpa only [add_assoc,add_comm,add_left_comm] using sumV) q
      simpa only [Plane,add_assoc,add_comm,add_left_comm] using f
    rcases le_total (X 3) (X 2) with b|b
    · rw [max_eq_left b,max_le_iff] at h
      have f := anchor _ _ _ _ _ _ (nn 2) n (nn 0) (nn 1) (nn 3) h.1 h.2 b
        (by linarith only [ce,w]) (nn 4) (nn 5) (by simpa only [add_assoc,add_comm,add_left_comm] using sumU)
        (by simpa only [add_assoc,add_comm,add_left_comm] using sumV) r
      simpa only [Plane,add_assoc,add_comm,add_left_comm] using f
    rw [max_eq_right b,max_le_iff] at h
    have f := anchor _ _ _ _ _ _ (nn 3) o (nn 0) (nn 1) (nn 2) h.1 h.2 b
      (by linarith only [ec,w]) (nn 4) (nn 5) (by simpa only [add_assoc,add_comm,add_left_comm] using sumU)
      (by simpa only [add_assoc,add_comm,add_left_comm] using sumV) k
    simpa only [Plane,add_assoc,add_comm,add_left_comm] using f
  unfold Plane at left
  unfold leftMean rightMean spectralRate squarePrice siteSum
  linarith only [left]

/-- The equality conditions for the tangent bound contradict integral ranks. -/
theorem strict_on_supported (L : ℝ) (d : ℕ) (integer : exp L = d)
    (xp : 0 < X L) (yp : 0 < Y L) :
    ∀ m : ℕ, 0 < m → ∀ v : Fin m → CutProfile, (∀ j, Supported L (v j)) →
      spectralDefect v < bound L := by
  have law : 2*s+t = 1 := by unfold s; ring
  have zp : 0 < z L := Real.exp_pos _
  have hp : 0 < eta L := by unfold eta; positivity
  have mp : 0 < M L := by unfold M; positivity
  have dp : 0 < D L := add_pos hp mp
  have zp2 : z L^2 = exp L := by rw [z,pow_two,← Real.exp_add,add_halves]
  have ex : eta L * X L = 2*s*D L := mul_div_cancel₀ _ hp.ne'
  -- The unique contact fixes an irrational ratio of two integer column sums.
  have irrational (a b : ℕ) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
      eta L*a ≠ √(2:ℝ)*b := by
    intro e
    have dz : z L^2 = (d:ℝ) := zp2.trans integer
    have pos : 0 < (d:ℝ) := integer ▸ Real.exp_pos L
    have mul : (√(2:ℝ)*b-a)*z L = (d+1:ℝ)*a := by
      rw [← e,eta,← dz]
      field_simp
      ring
    have sq := congrArg (· ^ 2) mul
    rw [mul_pow,mul_pow,dz,sub_sq,mul_pow,Real.sq_sqrt (by norm_num)] at sq
    have no (p q : ℕ) (hq : 0 < q) : p^2 ≠ 2*q^2 := by
      induction q using Nat.strongRecOn generalizing p with
      | ind q ih =>
        intro e
        obtain ⟨r,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^2 from ⟨q^2,e⟩)
        have r2 : q^2 = 2*r^2 := by linarith only [e]
        have rp : 0 < r := by
          by_contra! h
          have := Nat.eq_zero_of_le_zero h
          simp [this] at r2
          omega
        have lt : r < q := by
          by_contra! h
          linarith only [Nat.pow_le_pow_left h 2,r2,show 0 < r^2 by positivity]
        exact ih r lt q rp r2
    let u : ℕ := 2*d*b^2+d*a^2
    let v : ℕ := (d+1)^2*a^2
    let q : ℕ := 2*d*a*b
    have e : (u:ℝ) = (v:ℝ) + √(2:ℝ)*q := by
      unfold u v q
      push_cast
      linarith only [sq]
    have le : v ≤ u := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [e]
      exact le_add_of_nonneg_right (by positivity)
    apply no (u-v) q (Nat.cast_pos.mp (show 0 < (q:ℝ) by unfold q; push_cast; positivity))
    have key : ((u-v:ℕ):ℝ)^2 = 2*(q:ℝ)^2 := by
      rw [Nat.cast_sub le,e,add_sub_cancel_left,mul_pow,Real.sq_sqrt (by norm_num)]
    exact_mod_cast key
  have tangent (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
      u*(log a - log u + 1) ≤ a ∧ (a ≠ u → u*(log a - log u + 1) < a) := by
    have hp := div_pos ha hu
    have e : u*(a/u) = a := mul_div_cancel₀ _ hu.ne'
    rw [← Real.log_div ha.ne' hu.ne']
    constructor
    · exact (mul_le_mul_of_nonneg_left
        (by linarith only [Real.log_le_sub_one_of_pos hp] : log (a/u)+1 ≤ a/u) hu.le).trans_eq e
    intro neq
    exact (mul_lt_mul_of_pos_left (by
      linarith only [Real.log_lt_sub_one_of_pos hp (show a/u ≠ 1 by
        rw [ne_eq,div_eq_iff hu.ne',one_mul]; exact neq)] : log (a/u)+1 < a/u) hu).trans_eq e
  intro m hm v ok
  let _ : NeZero m := ⟨hm.ne'⟩
  let H := ∑ j, spectralRate (v j)
  let R := fun i : Fin 6 => ∑ j, exp (v j i)
  have h : 0 < H := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have rp (i) : 0 < R i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have ints (i) : ∃ a : ℕ, R i = a := by
    choose r e using fun j => (ok j).1 i
    exact ⟨∑ j, r j,by simp only [R,e,Nat.cast_sum]⟩
  have plane : eta L*(R 0+R 1+R 2+R 3)+2*(R 4+R 5) ≤ 4*D L*H := by
    have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => (ok j).2
    simp only [leftMean,rightMean,Finset.sum_add_distrib,← Finset.mul_sum,div_eq_mul_inv,
      ← Finset.sum_mul] at sum
    unfold R H
    linarith only [sum]
  let u := X L*H
  let v' := Y L*H
  have up : 0 < u := mul_pos xp h
  have vp : 0 < v' := mul_pos yp h
  have ne : R 0 ≠ u ∨ R 4 ≠ v' := by
    by_contra! eq
    obtain ⟨a,p⟩ := ints 0
    obtain ⟨b,q⟩ := ints 4
    apply irrational a b (p ▸ rp 0) (q ▸ rp 4)
    rw [← p,← q,eq.1,eq.2]
    unfold u v'
    rw [← mul_assoc,ex,Y]
    have law' : 2*s = √(2:ℝ)*t := by
      unfold s t
      linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [law']
    ring
  have left (i) := tangent _ _ (rp i) up
  have right (i) := tangent _ _ (rp i) vp
  have main :
      eta L*u*(log (R 0)+log (R 1)+log (R 2)+log (R 3)-4*log u+4)+
      2*v'*(log (R 4)+log (R 5)-2*log v'+2) < 4*D L*H := by
    have non := mul_le_mul_of_nonneg_left (add_le_add (left 1).1
      (add_le_add (left 2).1 (left 3).1)) hp.le
    rcases ne with n|n
    · linarith only [plane,non,mul_lt_mul_of_pos_left ((left 0).2 n) hp,(right 4).1,(right 5).1]
    linarith only [plane,non,mul_le_mul_of_nonneg_left (left 0).1 hp.le,(right 4).2 n,(right 5).1]
  unfold u v' at main
  rw [← mul_assoc (eta L),ex,Real.log_mul xp.ne' h.ne',Real.log_mul yp.ne' h.ne',Y] at main
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*D L*H by positivity)
  change 2*D L*H*(s*(log (R 0)+log (R 1)+log (R 2)+log (R 3))+
    t*(log (R 4)+log (R 5))-2*log H) < 2*D L*H*bound L
  unfold bound Y
  linarith only [main,congrArg (· * (D L*H)) law,congrArg (· * (D L*H*log H)) law]

theorem unattained_spectral_supremum (L : ℝ) (d : ℕ) (integer : exp L = d) (large : 6 ≤ exp L) :
    (∀ x, FullWire L x → Supported L x) ∧
    (∀ m : ℕ, 0 < m → ∀ v : Fin m → CutProfile, (∀ j, Supported L (v j)) → spectralDefect v < bound L) ∧
    (∀ m : ℕ, 6*z L ≤ m → ∃ w : Fin m → CutProfile, (∀ j, FullWire L (w j)) ∧
        bound L-36*exp L/(m:ℝ)^2 ≤ spectralDefect w) ∧
    IsLUB (menu L) (bound L) ∧
    0 ≤ bound L-(√(2:ℝ)*L+(4*s*log s+2*t*log (t/2))) ∧
    bound L-(√(2:ℝ)*L+(4*s*log s+2*t*log (t/2))) ≤ 6/z L := by
  have t1 : 1/3 < t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4 / 3)).mpr (by norm_num : (4 / 3:ℝ)^2 < 2)]
  have t2 : t < 5/12 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 17/12)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have lp : 0 < L := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; linarith only [large])
  have zp : 0 < z L := Real.exp_pos _
  have hp : 0 < eta L := by unfold eta; positivity
  have mp : 0 < M L := by unfold M; positivity
  have dp : 0 < D L := add_pos hp mp
  have tp : 0 < t := by linarith only [t1]
  have sp : 0 < s := by linarith only [law,t2]
  have zp2 : z L^2 = exp L := by
    rw [z,pow_two,← Real.exp_add,add_halves]
  have zz : 12/5 ≤ z L := by
    apply (pow_le_pow_iff_left₀ (by norm_num) zp.le (by decide : (2:ℕ) ≠ 0)).mp
    rw [zp2]
    exact le_trans (by norm_num : (12/5:ℝ)^2 ≤ 6) large
  have nn : 7/5 ≤ N L := by
    rw [N]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr zz) (show 0 ≤ z L-2/5 by linarith only [zz])]
  have nz : 2*N L*z L = exp L+1 := by
    rw [N,← zp2]
    field_simp
  have en : eta L = 2*N L+1 := by unfold eta N; ring
  have dn : D L = 2*N L*(N L+1) := by
    rw [D,en,M,← zp2,N]
    field_simp
    ring
  have ex : eta L * X L = 2*s*D L := mul_div_cancel₀ _ hp.ne'
  have ey : eta L * X L + Y L = D L := by
    rw [ex,Y,← add_mul,law,one_mul]
  have nx : 1 < X L := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [ex,dn,en,mul_one]
    have a : 0 < N L := by linarith only [nn]
    linarith only [mul_lt_mul_of_pos_right (show 7/12 < 2*s by linarith only [law,t2])
      (show 0 < 2*N L*(N L+1) by positivity),
      mul_nonneg (sub_nonneg.mpr nn) (show 0 ≤ 35*N L+24 by positivity)]
  have ny : N L < Y L := by
    rw [Y,dn]
    have a : 0 < N L := by linarith only [nn]
    linarith only [mul_lt_mul_of_pos_right t1 (show 0 < 2*N L*(N L+1) by positivity),
      mul_nonneg (sub_nonneg.mpr nn) a.le,a]
  have xn : X L < N L := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [ey,ny,dn,congrArg (· * N L) en]
  have xp : 0 < X L := by linarith only [nx]
  have yp : 0 < Y L := by linarith only [ny,nn]
  have sharp := strict_on_supported L d integer xp yp
  have band : exp (2*L) = (exp L)^2 := by rw [two_mul,Real.exp_add,pow_two]
  have full : eta L*exp L + (1+exp L^2)/2 = D L*exp L := by
    rw [D,M]
    field_simp
    ring
  have side : eta L*(exp L+1)/2 + (exp L+1)/2 = D L*z L := by
    rw [← nz,en,dn]
    ring
  have costs :
      spectralRate (horizontalProfile L) = exp L ∧ spectralRate (verticalProfile L) = exp L ∧
      spectralRate (ab L) = z L ∧ spectralRate (bc L) = z L ∧ spectralRate (cd L) = z L ∧ spectralRate (da L) = z L := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      simp [spectralRate,squarePrice,siteSum,horizontalProfile,verticalProfile,ab,bc,cd,da,z,Real.exp_eq_exp] <;>
      linarith only [congrArg (· * L) law]
  obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩ := costs
  have touch (x : CutProfile) (hx : FullWire L x) : Supported L x := by
    constructor
    · have a : ∃ n : ℕ, exp L = n := ⟨d,integer⟩
      have b : ∃ n : ℕ, exp 0 = n := ⟨1,by simp⟩
      have c : ∃ n : ℕ, exp (2*L) = n := ⟨d^2,by rw [band,integer,Nat.cast_pow]⟩
      intro i
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases i <;> first | exact a | exact b | exact c
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rw [c₀] | rw [c₁] | rw [c₂] | rw [c₃] | rw [c₄] | rw [c₅]
    all_goals simp [leftMean,rightMean,horizontalProfile,verticalProfile,ab,bc,cd,da,band]
    all_goals linarith only [full,side]
  -- A relative error of at most 3 sqrt(d)/m costs only second order at the tangent.
  have near (m h w r : ℝ) (size : 6*z L ≤ m) (mass : m*z L ≤ h) (wp : 0 < w)
      (lo : -(3*exp L*w) ≤ r-w*h) (hi : r-w*h ≤ 3*exp L*w) :
      w*h*(log r-log (w*h)+1 + 18*exp L/m^2) ≥ r := by
    have mp : 0 < m := by linarith only [size,zp]
    have hp : 0 < h := (mul_pos mp zp).trans_le mass
    let q := w*h
    have qp : 0 < q := mul_pos wp hp
    have fit : 6*exp L*w ≤ q := by
      unfold q
      rw [← zp2]
      linarith only [mul_le_mul_of_nonneg_right size (mul_pos zp wp).le,mul_le_mul_of_nonneg_left mass wp.le]
    have rp : 0 < r := by unfold q at fit; linarith only [lo,fit,mul_pos (Real.exp_pos L) wp]
    have sq : (r-q)^2 ≤ (3*exp L*w)^2 := by
      unfold q
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
    have small : (r-q)^2*m^2 ≤ 18*exp L*r*q := by
      have base : m*z L*w ≤ q := by unfold q; rw [mul_comm w]; exact mul_le_mul_of_nonneg_right mass wp.le
      have thick : q ≤ 2*r := by unfold q at *; linarith only [lo,fit]
      calc
        _ ≤ (3*exp L*w)^2*m^2 := mul_le_mul_of_nonneg_right sq (sq_nonneg _)
        _ = 9*exp L*(m*z L*w)^2 := by rw [← zp2]; ring
        _ ≤ 9*exp L*q^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) base 2) (by positivity)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right thick (mul_pos (Real.exp_pos L) qp).le]
    have tan := Real.log_le_sub_one_of_pos (div_pos qp rp)
    rw [Real.log_div qp.ne' rp.ne'] at tan
    have h1 : q*(log r-log q+1)*r ≥ q*(2*r-q) := by
      have h0 : (log r-log q+1)*r ≥ 2*r-q := by
        linarith only [mul_le_mul_of_nonneg_right tan rp.le,div_mul_cancel₀ q rp.ne']
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h0 qp.le
    change r ≤ q*(log r-log q+1 + 18*exp L/m^2)
    apply le_of_mul_le_mul_right _ rp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos mp)
    have e : 18*exp L/m^2*m^2 = 18*exp L := div_mul_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg m),small,congrArg (· * (q*r)) e]
  -- Round the ideal number of matching pairs down, distribute the rest by fours.
  let J := exp L*(X L-1)+z L*(N L-X L)
  have ju : 0 < J := add_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr nx))
    (mul_pos zp (sub_pos.mpr xn))
  have phi : eta L*X L = √(2:ℝ)*Y L := by
    rw [ex,Y]
    have a : 2*s = √(2:ℝ)*t := by
      unfold s t
      linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [a,mul_assoc]
  have margin : 2*J+2*exp L ≤ 3*exp L*X L ∧ 2*eta L*J+2*exp L ≤ 3*exp L*Y L := by
    have l : 2*J+exp L ≤ 2*exp L*X L := by
      unfold J
      linarith only [nz,mul_lt_mul_of_pos_left nx zp,zz]
    have e : 2 ≤ eta L := by linarith only [en,nn]
    have rt : 2*√(2:ℝ) ≤ 3 := by
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2)
        (by norm_num : (0:ℝ) ≤ 3/2)).mpr (by norm_num)]
    constructor
    · linarith only [l,mul_lt_mul_of_pos_left nx (Real.exp_pos L)]
    linarith only [mul_le_mul_of_nonneg_left l hp.le,
      mul_le_mul_of_nonneg_right e (Real.exp_pos L).le,congrArg (· * exp L) phi,
      mul_le_mul_of_nonneg_right rt (mul_pos (Real.exp_pos L) yp).le]
  have round (m : ℕ) : ∃ n k b : ℕ, n+n+k+k+k+k+b = m ∧ b ≤ 3 ∧
      0 ≤ (m:ℝ)*z L*(N L-X L)-2*n*J ∧ (m:ℝ)*z L*(N L-X L)-2*n*J ≤ 2*J := by
    let f := (m:ℝ)*z L*(N L-X L)/(2*J)
    let n := ⌊f⌋₊
    have fp : 0 ≤ f := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr xn.le)) (by positivity)
    have a := (le_div_iff₀ (show 0 < 2*J by positivity)).mp (show (n:ℝ) ≤ f from Nat.floor_le fp)
    have u := (div_lt_iff₀ (show 0 < 2*J by positivity)).mp (show f < (n:ℝ)+1 from Nat.lt_floor_add_one f)
    have cnt : n+n ≤ m := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_add]
      apply le_of_mul_le_mul_right _ ju
      have le : z L*(N L-X L) ≤ J := le_add_of_nonneg_left
        (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr nx.le))
      linarith only [a,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)]
    exact ⟨n,(m-(n+n))/4,(m-(n+n))%4,by omega,by omega,by linarith only [a],by linarith only [u]⟩
  have score (m h a u b : ℝ) (size : 6*z L ≤ m) (mass : m*z L ≤ h)
      (mid : eta L*a+u = D L*h) (ae : 0 ≤ a-X L*h ∧ a-X L*h ≤ 2*J)
      (be : 0 ≤ b ∧ b ≤ 2*exp L) :
      bound L-36*exp L/m^2 ≤
      s*(log (a+b)+log (a+b)+log (a-b)+log (a-b))+t*(log (u-b)+log (u+b))-2*log h := by
    have mp : 0 < m := by linarith only [size,zp]
    have h0 : 0 < h := (mul_pos mp zp).trans_le mass
    have du : -(2*eta L*J) ≤ u-Y L*h ∧ u-Y L*h ≤ 0 := by
      constructor
      · linarith only [mid,congrArg (· * h) ey,mul_le_mul_of_nonneg_left ae.2 hp.le]
      linarith only [mid,congrArg (· * h) ey,mul_nonneg hp.le ae.1]
    have a₁ := near m h (X L) (a+b) size mass xp (by linarith only [margin.1,ae.1,be.1,ju,large])
      (by linarith only [ae.2,be.2,margin.1])
    have a₂ := near m h (X L) (a-b) size mass xp (by linarith only [margin.1,ae.1,be.2,ju])
      (by linarith only [ae.2,be.1,large,margin.1])
    have u₁ := near m h (Y L) (u-b) size mass yp (by linarith only [margin.2,du.1,be.2])
      (by linarith only [du.2,be.1,mul_pos (Real.exp_pos L) yp])
    have u₂ := near m h (Y L) (u+b) size mass yp (by linarith only [margin.2,du.1,be.1,large])
      (by linarith only [du.2,be.2,margin.2,mul_pos hp ju])
    let loss := 18*exp L/m^2
    have a0 := mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) hp.le
    rw [Real.log_mul xp.ne' h0.ne'] at a0
    rw [Real.log_mul yp.ne' h0.ne'] at u₁ u₂
    have e : 36*exp L/m^2 = 2*loss := by unfold loss; ring
    rw [e,bound]
    have f : eta L*(X L*h) = 2*s*D L*h := by rw [← mul_assoc,ex]
    have g : Y L*h = t*D L*h := rfl
    rw [mul_add (eta L) (X L*h*_),← mul_assoc (eta L) (X L*h),
      ← mul_assoc (eta L) (X L*h),f] at a0
    rw [g] at u₁ u₂
    apply le_of_mul_le_mul_left _ (show 0 < D L*h by positivity)
    unfold loss
    linarith only [a0,u₁,u₂,mid,congrArg (· * (D L*h)) law,congrArg (· * (D L*h*log h)) law,
      congrArg (· * (D L*h*(18*exp L/m^2))) law]
  have approx (m : ℕ) (size : 6*z L ≤ m) : ∃ w : Fin m → CutProfile, (∀ j, FullWire L (w j)) ∧
      bound L-36*exp L/(m:ℝ)^2 ≤ spectralDefect w := by
    obtain ⟨n,k,b,rfl,left,lo,hi⟩ := round m
    let w := Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin n => horizontalProfile L) (fun _ : Fin n => verticalProfile L))
      (fun _ : Fin k => ab L)) (fun _ : Fin k => bc L)) (fun _ : Fin k => cd L))
      (fun _ : Fin k => da L)) (fun _ : Fin b => ab L)
    refine ⟨w,?_,?_⟩
    · simp only [w,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
      simp [FullWire]
    have sum (f : CutProfile → ℝ) : (∑ j, f (w j)) = n*f (horizontalProfile L)+n*f (verticalProfile L)+
        k*f (ab L)+k*f (bc L)+k*f (cd L)+k*f (da L)+b*f (ab L) := by
      simp only [w,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    let count := ((n+n+k+k+k+k+b:ℕ):ℝ)
    let H := 2*(n:ℝ)*exp L+(4*(k:ℝ)+b)*z L
    let a := 2*(n:ℝ)*exp L+(4*(k:ℝ)+b)*(exp L+1)/2
    let u := (n:ℝ)*(exp L^2+1)+(4*(k:ℝ)+b)*(exp L+1)/2
    let c := (b:ℝ)*(exp L-1)/2
    have mass : count*z L ≤ H := by
      unfold H count
      push_cast
      have a : z L ≤ exp L := by
        rw [z]
        exact Real.exp_le_exp.mpr (by linarith only [lp])
      linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)]
    have mid : eta L*a+u = D L*H := by
      unfold a u H
      linarith only [congrArg (· * (2*(n:ℝ))) full,congrArg (· * (4*(k:ℝ)+b)) side]
    have centered : a-X L*H = count*z L*(N L-X L)-2*n*J := by
      unfold a H count J
      push_cast
      linarith only [congrArg (· * (4*(k:ℝ)+b)) nz]
    have shift : 0 ≤ c ∧ c ≤ 2*exp L := by
      have br : (b:ℝ) ≤ 3 := by exact_mod_cast left
      have bn := Nat.cast_nonneg (α := ℝ) b
      have a : 0 ≤ exp L-1 := by linarith only [large]
      unfold c
      exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right br a,large]⟩
    have hh : (∑ j, spectralRate (w j)) = H := by
      rw [sum spectralRate,c₀,c₁,c₂,c₃,c₄,c₅]
      unfold H
      ring
    have p : stack w = ![log (a+c),log (a+c),log (a-c),log (a-c),log (u-c),log (u+c)] := by
      funext i
      unfold stack
      rw [sum (fun x => exp (x i))]
      fin_cases i <;> simp [horizontalProfile,verticalProfile,ab,bc,cd,da,band,a,u,c] <;> congr 1 <;> ring
    rw [spectralDefect,p,hh]
    exact score count H a u c size mass mid (by rw [centered]; exact ⟨lo,hi⟩) shift
  have expansion :
      0 ≤ bound L-(√(2:ℝ)*L+(4*s*log s+2*t*log (t/2))) ∧
      bound L-(√(2:ℝ)*L+(4*s*log s+2*t*log (t/2))) ≤ 6/z L := by
    have err (a b x : ℝ) (p : 0 < b) (low : b ≤ a) (hi : a ≤ b*(1+x)) :
        0 ≤ log a-log b ∧ log a-log b ≤ x := by
      have qa := p.trans_le low
      refine ⟨sub_nonneg.mpr (Real.log_le_log p low),?_⟩
      rw [← Real.log_div qa.ne' p.ne']
      linarith only [Real.log_le_sub_one_of_pos (div_pos qa p),(div_le_iff₀' p).mpr hi]
    have sh : 2 ≤ z L := by linarith only [zz]
    have e : eta L*z L ≤ 2*D L ∧ 2*D L ≤ eta L*z L*(1+2/z L) ∧
        exp L ≤ 2*D L ∧ 2*D L ≤ exp L*(1+4/z L) := by
      unfold D M eta
      rw [← zp2]
      obtain ⟨q,v,g⟩ := le_iff_exists_nonneg_add.mp sh
      rw [← g]
      refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
    have ex0 : s*z L ≤ X L := by
      apply le_of_mul_le_mul_left _ hp
      rw [ex]
      linarith only [mul_le_mul_of_nonneg_left e.1 sp.le]
    have ex1 : X L ≤ s*z L*(1+2/z L) := by
      apply le_of_mul_le_mul_left _ hp
      rw [ex]
      linarith only [mul_le_mul_of_nonneg_left e.2.1 sp.le]
    have ey0 : t/2*exp L ≤ Y L := by
      rw [Y]
      linarith only [mul_le_mul_of_nonneg_left e.2.2.1 tp.le]
    have ey1 : Y L ≤ t/2*exp L*(1+4/z L) := by
      rw [Y]
      linarith only [mul_le_mul_of_nonneg_left e.2.2.2 tp.le]
    have a := err _ _ _ (mul_pos sp zp) ex0 ex1
    have b := err _ _ _ (mul_pos (by positivity) (Real.exp_pos L)) ey0 ey1
    rw [Real.log_mul sp.ne' zp.ne',show log (z L) = L/2 by rw [z,Real.log_exp]] at a
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at b
    have c : 2*s+2*t = √(2:ℝ) := by unfold s t; ring
    have p : 4*s+4*t ≤ 3 := by linarith only [law,t2]
    rw [bound]
    constructor
    · linarith only [mul_nonneg sp.le a.1,mul_nonneg tp.le b.1,congrArg (· * L) c]
    have u := mul_le_mul_of_nonneg_left a.2 sp.le
    have v := mul_le_mul_of_nonneg_left b.2 tp.le
    have g := mul_le_mul_of_nonneg_right p (one_div_pos.mpr zp).le
    simp only [div_eq_mul_inv _ (z L)] at u v g ⊢
    linarith only [u,v,g,congrArg (· * L) c]
  refine ⟨touch,sharp,approx,⟨?_,?_⟩,expansion⟩
  · rintro _ ⟨m,hm,w,h,rfl⟩
    exact (sharp m (by omega) w (fun j => touch _ (h j))).le
  intro u upper
  have zlim : Tendsto (fun m : ℕ => 36*exp L/(m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have lower : Tendsto (fun m : ℕ => bound L-36*exp L/(m:ℝ)^2) atTop (𝓝 (bound L)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := bound L)).sub zlim
  apply le_of_tendsto lower
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (6*z L))] with m hm size
  obtain ⟨w,good,le⟩ := approx m size
  exact le.trans (upper ⟨m,hm,w,good,rfl⟩)

end Support

/-! ## Joint growth in dimension and number of summands -/

noncomputable def pathEdge (L : ℝ) (i : ℕ) : CutProfile :=
  if i = 0 then ![L,L,0,0,0,L] else
  if i = 1 then ![0,L,L,0,L,0] else ![0,0,L,L,0,L]

def GrowthWire (d : ℕ) (x : CutProfile) : Prop :=
  (∃ r : ℕ, 0 < r ∧ r ≤ d ∧ (x = horizontalProfile (log r) ∨ x = verticalProfile (log r))) ∨
  ∃ i : ℕ, i ≤ 2 ∧ x = pathEdge (log d) i

noncomputable def growthTarget (d m : ℕ) := log d + 2*t*min (log m) (log d/2)

noncomputable def optimalSpectral (d m : ℕ) :=
  sSup {v : ℝ | ∃ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i)) ∧ spectralDefect X = v}

theorem joint_spectral_growth :
    (∀ d m : ℕ, 2 ≤ d → 3 ≤ m →
      (∀ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i)) → spectralDefect X ≤ growthTarget d m) ∧
      ∃ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i) ∧ GrowthWire d (X i)) ∧
        growthTarget d m-2*log 10 ≤ spectralDefect X) ∧
    (∀ (D M : ℕ → ℕ) (α : ℝ), Tendsto D atTop atTop → (∀ᶠ n in atTop, 3 ≤ M n) →
      Tendsto (fun n => log (M n)/log (D n)) atTop (𝓝 α) →
      Tendsto (fun n => optimalSpectral (D n) (M n)/log (D n)) atTop (𝓝 (1+2*t*min α (1/2)))) := by
  have tp : 0 < t := by unfold t; exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have th : 2*t ≤ 1 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3/2)).mpr
      (by norm_num)]
  have sp : 0 < s := by unfold s; linarith only [th]
  have law : 2*s+t = 1 := by unfold s; ring
  have face {a b c d u v : ℝ} (h : Face a b u) (i : Face c d u)
      (j : Face b c v) (k : Face d a v) :
      a ≤ s*(a+b+c+d)+t*(u+v) ∧ u ≤ s*(a+b+c+d)+t*(u+v) := by
    have ab := (abs_le.mp h.1).2
    have da := (abs_le.mp k.1).1
    have bc := (abs_le.mp j.1).2
    have twice : 2*a ≤ a+b+c+d := by linarith only [ab, i.2]
    have four : 4*a ≤ a+b+c+d+2*(u+v) := by linarith only [ab, da, bc]
    have nv : 0 ≤ v := (abs_nonneg _).trans k.1
    constructor
    · rcases le_total a (u+v) with ha|ha
      · linarith only [mul_le_mul_of_nonneg_left twice sp.le, mul_le_mul_of_nonneg_left ha tp.le,
          congrArg (· * a) law]
      · have st : 0 ≤ 2*s-t := by linarith only [th,law]
        linarith only [mul_le_mul_of_nonneg_left four sp.le, mul_le_mul_of_nonneg_left ha st,
          congrArg (· * a) law]
    · linarith only [mul_le_mul_of_nonneg_left (add_le_add h.2 i.2) sp.le, mul_nonneg tp.le nv,
        congrArg (· * u) law]
  have bound {L : ℝ} {x : CutProfile} (h : Admissible L x) (i : Fin 6) : x i ≤ squarePrice x := by
    obtain ⟨_,f,g,j,k⟩ := h
    have a := face f g j k
    have b := face j k g f
    have c := face g f k j
    have d := face k j f g
    unfold squarePrice siteSum
    fin_cases i
    · exact a.1
    · change x 1 ≤ _
      linarith only [b.1]
    · change x 2 ≤ _
      linarith only [c.1]
    · change x 3 ≤ _
      linarith only [d.1]
    · exact a.2
    · change x 5 ≤ _
      linarith only [b.2]
  have combine (Y : CutProfile) (A B : ℝ) (a : Y 0 ≤ A) (b : Y 1 ≤ A) (c : Y 2 ≤ A)
      (d : Y 3 ≤ A) (e : Y 4 ≤ B) (f : Y 5 ≤ B) :
      squarePrice Y ≤ 4*s*A + 2*t*B := by
    unfold squarePrice siteSum
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a b) c) d) sp.le,
      mul_le_mul_of_nonneg_left (add_le_add e f) tp.le]
  have upper (m : ℕ) (hm : 3 ≤ m) (L : ℝ) (X : Fin m → CutProfile) (hx : ∀ i, Admissible L (X i)) :
      spectralDefect X ≤ L + 2*t*min (log m) (L/2) := by
    have : NeZero m := ⟨by omega⟩
    have cm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    let H := ∑ j, exp (squarePrice (X j)/2)
    have hp : 0 < H := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have top (i : Fin 6) : stack X i ≤ 2*log H := by
      have h (j : Fin m) : exp (X j i) ≤ exp (squarePrice (X j)/2)*H := by
        have h : exp (squarePrice (X j)/2) ≤ H := Finset.single_le_sum
          (f := fun k => exp (squarePrice (X k)/2)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
        refine (Real.exp_le_exp.mpr (bound (hx j) i)).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
        rw [← Real.exp_add,add_halves]
      have e : (∑ j, exp (X j i)) ≤ H*H := by
        conv_rhs => lhs; unfold H
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j _ => h j)
      have b := Real.log_le_log (Finset.sum_pos (fun j _ => Real.exp_pos (X j i)) Finset.univ_nonempty) e
      rw [Real.log_mul hp.ne' hp.ne',← two_mul] at b
      exact b
    have boundAt (i : Fin 6) (cap : ℝ) (h : ∀ j, X j i ≤ cap) :
        stack X i ≤ log m+cap ∧ stack X i ≤ log H+cap/2 := by
      have e : (∑ j, exp (X j i)) ≤ (m:ℝ)*exp cap := by
        simpa using Finset.sum_le_sum (s := Finset.univ)
          (fun j _ => Real.exp_le_exp.mpr (h j))
      have f : (∑ j, exp (X j i)) ≤ H*exp (cap/2) := by
        unfold H
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro j _
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [h j,bound (hx j) i])
      have p : 0 < ∑ j, exp (X j i) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have a := Real.log_le_log p e
      have b := Real.log_le_log p f
      rw [Real.log_mul cm.ne' (Real.exp_pos _).ne',Real.log_exp] at a
      rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at b
      exact ⟨a,b⟩
    have a := boundAt 0 L fun j => (hx j).1.1.2
    have b := boundAt 1 L fun j => (hx j).1.2.1.2
    have c := boundAt 2 L fun j => (hx j).1.2.2.1.2
    have e := boundAt 3 L fun j => (hx j).1.2.2.2.2
    have u := boundAt 4 (2*L) (fun j => by
      linarith only [(hx j).2.1.2,(hx j).1.1.2,(hx j).1.2.1.2])
    have v := boundAt 5 (2*L) (fun j => by
      linarith only [(hx j).2.2.2.1.2,(hx j).1.2.1.2,(hx j).1.2.2.1.2])
    have eL := congrArg (· * L) law
    have eH := congrArg (· * log H) law
    have em := congrArg (· * log (m:ℝ)) law
    change squarePrice (stack X) - 2*log H ≤ _
    rcases le_total (L/2) (log m) with p|p
    · rw [min_eq_right p]
      have val := combine (stack X) _ _ a.2 b.2 c.2 e.2 u.2 v.2
      linarith only [val,eL,eH]
    rw [min_eq_left p]
    rcases le_total (log H) (log m + L/2) with h|h
    · have val := combine (stack X) _ _ a.2 b.2 c.2 e.2 (top 4) (top 5)
      linarith only [val,eL,eH,mul_le_mul_of_nonneg_left h tp.le]
    have val := combine (stack X) _ _ a.1 b.1 c.1 e.1 (top 4) (top 5)
    linarith only [val,eL,em,mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr h)]
  -- Choose integral wire sizes and counts simultaneously. Set T=m sqrt d.
  -- Use k copies of each matching at size r and divide the remaining
  -- copies between two opposite single wires of size d.
  have sizes (d m : ℕ) (hd : 2 ≤ d) (hm : 4 ≤ m) :
      let z := √(d:ℝ)
      let T := m*z
      let R := min (d:ℝ) T
      ∃ k a b r : ℕ, k+k+a+b=m ∧ 0 < r ∧ r ≤ d ∧
        2*(k:ℝ)*r+(a+b)*z ≤ 2*T ∧
        T*R ≤ 4*(k:ℝ)*r^2 ∧
        (m:ℝ)*d ≤ 5*(2*(k:ℝ)*r+a*d+b) ∧
        (m:ℝ)*d ≤ 5*(2*(k:ℝ)*r+a+b*d) := by
    intro z T R
    have dm : (2:ℝ) ≤ d := by exact_mod_cast hd
    have mm : (4:ℝ) ≤ m := by exact_mod_cast hm
    have z1 : 1 ≤ z := (Real.le_sqrt zero_le_one (Nat.cast_nonneg _)).mpr (by linarith only [dm])
    have zp := zero_lt_one.trans_le z1
    have mp : 0 < (m:ℝ) := by linarith only [mm]
    have sq : z^2 = (d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have tp : 0 < T := mul_pos mp zp
    let u := (m:ℝ)/(2*z)
    let k := max 1 ⌊u⌋₊
    let r := min d ⌈T/2⌉₊
    let a := (m-2*k)/2
    let b := m-2*k-a
    have kp : 1 ≤ k := le_max_left _ _
    have kp' : (1:ℝ) ≤ k := by exact_mod_cast kp
    have kn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have rp : 0 < r := lt_min (by omega) (Nat.ceil_pos.mpr (by positivity))
    have rd : r ≤ d := min_le_left _ _
    have rl : (r:ℝ) ≤ d := by exact_mod_cast rd
    have ru : (r:ℝ) ≤ T/2+1 := (show (r:ℝ) ≤ ↑⌈T/2⌉₊ from
      Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by positivity)).le
    have kcase : k = 1 ∨ 2*(k:ℝ)*z ≤ m := by
      rcases le_total ⌊u⌋₊ 1 with e|e
      · exact .inl (max_eq_left e)
      have f := Nat.floor_le (show 0 ≤ u by unfold u; positivity)
      unfold u at f
      rw [le_div_iff₀ (by positivity)] at f
      right
      unfold k
      rw [max_eq_right e]
      linarith only [f]
    have kb : 2*k ≤ m := by
      rcases kcase with h|h
      · omega
      exact_mod_cast (show 2*(k:ℝ) ≤ m by
        linarith only [h,mul_le_mul_of_nonneg_left z1 kn])
    have counts : k+k+a+b=m := by unfold b a; omega
    have count : 2*(k:ℝ)+a+b=m := by
      rw [two_mul]
      exact_mod_cast counts
    have mass : 2*(k:ℝ)*r+(a+b)*z ≤ 2*T := by
      have lower : ((a:ℝ)+b)*z ≤ T := by
        unfold T
        exact mul_le_mul_of_nonneg_right (by linarith only [count,kn]) zp.le
      rcases kcase with h|h
      · have e : ((a:ℝ)+b)*z+2*z = T := by
          rw [h,Nat.cast_one] at count
          unfold T
          linarith only [congrArg (· * z) count]
        rw [h,Nat.cast_one]
        linarith only [ru,e,z1]
      have e : 2*(k:ℝ)*r ≤ T := by
        unfold T
        linarith only [mul_le_mul_of_nonneg_right h zp.le,congrArg (fun y => (k:ℝ)*y) sq,
          mul_le_mul_of_nonneg_left rl kn]
      linarith only [e,lower]
    have rcase : (r=d) ∨ (T ≤ 2*r ∧ k=1) := by
      rcases le_total d ⌈T/2⌉₊ with h|h
      · exact .inl (min_eq_left h)
      have t : T ≤ 2*r := by
        unfold r
        rw [min_eq_right h]
        linarith only [Nat.le_ceil (T/2)]
      have bound : u ≤ 1 := by
        unfold u
        rw [div_le_one (by positivity)]
        apply le_of_mul_le_mul_right _ zp
        change T ≤ _
        linarith only [t,rl,sq]
      have f : ⌊u⌋₊ ≤ 1 := by
        exact_mod_cast ((Nat.floor_le (show 0 ≤ u by unfold u; positivity)).trans bound)
      exact .inr ⟨t,max_eq_left f⟩
    refine ⟨k,a,b,r,counts,rp,rd,mass,?_,?_⟩
    · rcases rcase with e|⟨h,f⟩
      · have lt : u ≤ 2*k := by
          have e : (↑⌊u⌋₊:ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
          linarith only [Nat.lt_floor_add_one u,e,kp']
        unfold u at lt
        rw [div_le_iff₀ (by positivity)] at lt
        have hi : T ≤ 4*(k:ℝ)*d := by
          unfold T
          linarith only [mul_le_mul_of_nonneg_right lt zp.le,congrArg (fun x => (k:ℝ)*x) sq]
        rw [e]
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) tp.le).trans
          (by linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) d)])
      rw [f,Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) tp.le).trans
        (by linarith only [mul_self_le_mul_self tp.le h])
    have order : (a:ℝ) ≤ b := by exact_mod_cast (show a ≤ b by unfold b a; omega)
    have cheap : (m:ℝ)*d ≤ 5*(2*(k:ℝ)*r+a*d) := by
      rcases rcase with e|⟨_,h⟩
      · have hi : (m:ℝ) ≤ 5*(2*(k:ℝ)+a) := by
          exact_mod_cast (show m ≤ 5*(2*k+a) by unfold a; omega)
        rw [e]
        linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) d)]
      have hi : (m:ℝ) ≤ 5*a := by exact_mod_cast (show m ≤ 5*a by unfold a; omega)
      linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) d),
        mul_nonneg kn (Nat.cast_nonneg (α := ℝ) r)]
    constructor <;> linarith only [cheap,Nat.cast_nonneg (α := ℝ) a,order,
      mul_le_mul_of_nonneg_right order (Nat.cast_nonneg (α := ℝ) d)]
  have lower (d m : ℕ) (hd : 2 ≤ d) (hm : 3 ≤ m) :
      ∃ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i) ∧ GrowthWire d (X i)) ∧
        growthTarget d m-2*log 10 ≤ spectralDefect X := by
    let L := log d
    let z := √(d:ℝ)
    let T := m*z
    let R := min (d:ℝ) T
    have : NeZero m := ⟨by omega⟩
    have dm : (2:ℝ) ≤ d := by exact_mod_cast hd
    have dp : (0:ℝ) < d := by linarith only [dm]
    have lp : 0 ≤ L := Real.log_nonneg (by linarith only [dm])
    have zp : 0 < z := Real.sqrt_pos.mpr dp
    have mp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
    have Rp : 0 < R := lt_min dp (mul_pos mp zp)
    have sq : z^2 = (d:ℝ) := Real.sq_sqrt dp.le
    have lz : log z = L/2 := Real.log_sqrt dp.le
    have act (i : ℕ) : squarePrice (pathEdge L i) = L := by
      unfold pathEdge
      split_ifs <;> simp [squarePrice,siteSum] <;> linarith only [congrArg (· * L) law]
    have single (i : ℕ) : Admissible L (pathEdge L i) := by
      unfold pathEdge
      split_ifs <;> simp [Admissible,Sites,Face,lp,abs_of_nonneg lp]
    have valid (x : CutProfile) (h : GrowthWire d x) : Admissible L x := by
      rcases h with ⟨r,rp,rd,k⟩|⟨i,_,e⟩
      · have pos : (0:ℝ) < r := Nat.cast_pos.mpr rp
        have a : 0 ≤ log r := Real.log_nonneg (by exact_mod_cast rp)
        have b : log r ≤ L := Real.log_le_log pos (Nat.cast_le.mpr rd)
        rcases k with rfl|rfl <;> simp [horizontalProfile,verticalProfile,Admissible,Sites,Face,a,b,two_mul]
      exact e.symm ▸ single i
    let h := fun x => exp (squarePrice x/2)
    have wireH (r : ℕ) (rp : 0 < r) :
        h (horizontalProfile (log r)) = r ∧ h (verticalProfile (log r)) = r := by
      have p := Real.exp_log (show 0 < (r:ℝ) from Nat.cast_pos.mpr rp)
      unfold h
      constructor <;> refine Eq.trans (congrArg exp ?_) p <;> simp [horizontalProfile,verticalProfile,squarePrice,siteSum] <;>
        linarith only [congrArg (· * log (r:ℝ)) law]
    have sh (i : ℕ) : h (pathEdge L i) = z := by
      unfold h
      rw [act,← lz,Real.exp_log zp]
    let scale := fun i : Fin 6 => if i.val < 4 then z else R
    have build : ∃ X : Fin m → CutProfile, (∀ i, GrowthWire d (X i)) ∧
        ∀ i, scale i*(∑ j, h (X j)) ≤ 10*∑ j, exp (X j i) := by
      rcases hm.eq_or_lt with eq|more
      · have direct : ∃ X : Fin 3 → CutProfile, (∀ i, GrowthWire d (X i)) ∧
            ∀ i, scale i*(∑ j, h (X j)) ≤ 10*∑ j, exp (X j i) := by
          refine ⟨![pathEdge L 0,pathEdge L 1,pathEdge L 2],?_,?_⟩
          · intro i
            fin_cases i
            · exact Or.inr ⟨0,by decide,rfl⟩
            · exact Or.inr ⟨1,by decide,rfl⟩
            · exact Or.inr ⟨2,by decide,rfl⟩
          have v : R ≤ 3*z := (min_le_right _ _).trans_eq (by rw [show T = 3*z by
            unfold T; rw [← eq]; norm_num])
          have ell : exp L = d := Real.exp_log dp
          intro i
          have b := mul_le_mul_of_nonneg_right v zp.le
          have e0 : h (pathEdge L 0) = z := sh _
          have e1 : h (pathEdge L 1) = z := sh _
          have e2 : h (pathEdge L 2) = z := sh _
          rw [Fin.sum_univ_three,Fin.sum_univ_three]
          simp [e0,e1,e2]
          fin_cases i <;> simp [scale,pathEdge,ell] <;> linarith only [sq,b,dp]
        rw [← eq]
        exact direct
      obtain ⟨k,a,b,r,count,rp,rd,mass,bands,left,right⟩ := sizes d m hd more
      have p := Real.exp_log (show 0 < (r:ℝ) from Nat.cast_pos.mpr rp)
      have q : exp (2*log (r:ℝ)) = (r:ℝ)^2 := by rw [two_mul,Real.exp_add,p,pow_two]
      have e : exp L = d := Real.exp_log dp
      have w := wireH r rp
      have exactSize : ∃ X : Fin (k+k+a+b) → CutProfile, (∀ i, GrowthWire d (X i)) ∧
          ∀ i, scale i*(∑ j, h (X j)) ≤ 10*∑ j, exp (X j i) := by
        let X := Fin.append (Fin.append (Fin.append (fun _ : Fin k => horizontalProfile (log r))
          (fun _ : Fin k => verticalProfile (log r))) (fun _ : Fin a => pathEdge L 0)) (fun _ : Fin b => pathEdge L 2)
        have sum (f : CutProfile → ℝ) : (∑ j, f (X j)) = k*f (horizontalProfile (log r)) +
            k*f (verticalProfile (log r))+a*f (pathEdge L 0)+b*f (pathEdge L 2) := by
          simp only [X,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
            Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        refine ⟨X,?_,?_⟩
        · simp only [X,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
          exact ⟨⟨⟨fun _ => .inl ⟨r,rp,rd,.inl rfl⟩,fun _ => .inl ⟨r,rp,rd,.inr rfl⟩⟩,
            fun _ => .inr ⟨0,by decide,rfl⟩⟩,fun _ => .inr ⟨2,by decide,rfl⟩⟩
        have level : (∑ j, h (X j)) ≤ 2*T := by
          rw [sum h,w.1,w.2,sh,sh]
          change 2*(k:ℝ)*r+(a+b)*z ≤ 2*T at mass
          linarith only [mass]
        have site : z*(∑ j, h (X j)) ≤ 2*m*d := by
          have le := mul_le_mul_of_nonneg_left level zp.le
          unfold T at le
          linarith only [le,congrArg (fun x => (m:ℝ)*x) sq]
        have band : R*(∑ j, h (X j)) ≤ 8*k*(r:ℝ)^2 := by
          change T*R ≤ 4*(k:ℝ)*r^2 at bands
          linarith only [bands,mul_le_mul_of_nonneg_left level Rp.le]
        intro i
        rw [sum (fun x => exp (x i))]
        fin_cases i <;> simp [scale,horizontalProfile,verticalProfile,pathEdge,p,q,e]
        all_goals linarith only [site,left,right,band,Nat.cast_nonneg (α := ℝ) a,
          Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) k,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (r:ℝ)),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) a) dp.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) b) dp.le]
      rw [← count]
      exact exactSize
    obtain ⟨X,ok,low⟩ := build
    refine ⟨X,fun i => ⟨valid _ (ok i),ok i⟩,?_⟩
    let H := ∑ j, h (X j)
    have hp : 0 < H := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have le (i : Fin 6) : log (scale i)+log H ≤ log 10+stack X i := by
      have p : 0 < scale i := by unfold scale; split <;> assumption
      have g := Real.log_le_log (mul_pos p hp) (low i)
      rw [Real.log_mul p.ne' hp.ne',Real.log_mul (by norm_num)
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'] at g
      exact g
    have a (i : Fin 6) (h : i.val < 4) : log z+log H ≤ log 10+stack X i := by
      simpa only [scale,ite_eq_left h] using le i
    have b (i : Fin 6) (h : ¬ i.val < 4) : log R+log H ≤ log 10+stack X i := by
      simpa only [scale,ite_eq_right h] using le i
    have rt : log R = L/2 + min (log m) (L/2) := by
      have rt : log T = log m+L/2 := (Real.log_mul mp.ne' zp.ne').trans (by rw [lz])
      unfold R
      rcases le_total (d:ℝ) T with u|u
      · have r := Real.log_le_log dp u
        change L ≤ log T at r
        rw [min_eq_left u,min_eq_right (by linarith only [r,rt])]
        unfold L
        ring
      have r := Real.log_le_log (mul_pos mp zp) u
      change log T ≤ L at r
      rw [min_eq_right u,min_eq_left (by linarith only [r,rt]),rt,add_comm]
    change L + 2*t*min (log m) (L/2) - 2*log 10 ≤
      s*(stack X 0+stack X 1+stack X 2+stack X 3)+t*(stack X 4+stack X 5)-2*log H
    have sites := add_le_add (add_le_add (add_le_add (a 0 (by decide)) (a 1 (by decide)))
      (a 2 (by decide))) (a 3 (by decide))
    have bands := add_le_add (b 4 (by decide)) (b 5 (by decide))
    rw [lz] at sites
    rw [rt] at bands
    linarith only [mul_le_mul_of_nonneg_left sites sp.le,mul_le_mul_of_nonneg_left bands tp.le,
      congrArg (· * L) law,congrArg (· * log H) law,congrArg (· * log 10) law]
  refine ⟨fun d m hd hm => ⟨fun X h => upper _ hm _ _ h,lower d m hd hm⟩,?_⟩
  have boundOpt (d m : ℕ) (hd : 2 ≤ d) (hm : 3 ≤ m) :
      growthTarget d m-2*log 10 ≤ optimalSpectral d m ∧ optimalSpectral d m ≤ growthTarget d m := by
    let V : Set ℝ := {v | ∃ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i)) ∧ spectralDefect X = v}
    obtain ⟨X,hx,le⟩ := lower _ _ hd hm
    have mem : spectralDefect X ∈ V := ⟨X,fun i => (hx i).1,rfl⟩
    have bounded : ∀ v ∈ V, v ≤ growthTarget d m := by
      rintro _ ⟨Y,hy,rfl⟩
      exact upper m hm _ Y hy
    exact ⟨le.trans (le_csSup ⟨_,fun _ h => bounded _ h⟩ mem),csSup_le ⟨_,mem⟩ bounded⟩
  intro D M α grow many rate
  have lg : Tendsto (fun n => log (D n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have small : Tendsto (fun n => 2*log 10/log (D n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lg
  have large : ∀ᶠ n in atTop, 2 ≤ D n := grow.eventually (eventually_ge_atTop _)
  have lim : Tendsto (fun n => growthTarget (D n) (M n)/log (D n)) atTop
      (𝓝 (1+2*t*min α (1/2))) := by
    have u := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := 2*t)).mul (rate.min (tendsto_const_nhds (x := (1/2:ℝ)))))
    apply u.congr'
    filter_upwards [lg.eventually (eventually_gt_atTop 0)] with n p
    change 1+2*t*min (log (M n)/log (D n)) (1/2) = _
    have e : log (D n)/2 / log (D n) = 1/2 := by field_simp
    rw [growthTarget,add_div,div_self p.ne',mul_div_assoc,← min_div_div_right p.le,e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using lim.sub small) lim ?_ ?_
  · filter_upwards [large,many,lg.eventually (eventually_gt_atTop 0)] with n hd hm p
    change growthTarget (D n) (M n)/log (D n) - 2*log 10/log (D n) ≤ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (boundOpt _ _ hd hm).1 p.le
  · filter_upwards [large,many,lg.eventually (eventually_gt_atTop 0)] with n hd hm p
    exact div_le_div_of_nonneg_right (boundOpt _ _ hd hm).2 p.le


end SquareCutRank
