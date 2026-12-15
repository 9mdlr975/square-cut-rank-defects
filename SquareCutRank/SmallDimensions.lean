import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SquareCutRank.BinaryCatalogue

/-!
# Small spectral optima
The inputs here are tuples of natural ranks. The binary catalogue gives
the exact dimension-two domain. The five finite cases first screen rows
using a lower bound, then compare every surviving sum.
-/

namespace SquareCutRank

open Real Set

namespace Small

open Binary

/-! ## Even multiplicities and the transition -/

noncomputable def radius (d : ℕ) := ((d:ℝ)^2+1)/(2*d)

def A (x : Shape) := x.1*x.2.1*x.2.2.1*x.2.2.2.1

def B (x : Shape) := x.2.2.2.2.1*x.2.2.2.2.2

def S (x : Shape) := x.1+x.2.1+x.2.2.1+x.2.2.2.1

def U (x : Shape) := x.2.2.2.2.1+x.2.2.2.2.2

noncomputable def price (x : Shape) := s*log (A x)+t*log (B x)

noncomputable def rate (x : Shape) := exp (price x/2)

noncomputable def bill (d : ℕ) (x : Shape) := s*S x + t*U x/radius d

def P (d : ℕ) : Shape := (d,d,d,d,1,d*d)

def Q (d : ℕ) : Shape := (d,d,d,d,d*d,1)

def num (d : ℕ) (x : Shape) := 29*(70*(d^2+1)*S x + 198*d*U x)

def den (d : ℕ) := 2*99*70*(d^2+1)

def test (d : ℕ) (x : Shape) :=
  decide (num d x ^ 116 < den d ^ 116 * A x ^ 17 * B x ^ 24) &&
  decide (num d x ^ 164 < den d ^ 164 * A x ^ 24 * B x ^ 34)

def boundary (d a b c e : ℕ) : Bool :=
  let u := min (a*b) (c*e)
  let v := min (b*c) (e*a)
  if 2 ≤ u ∧ 2 ≤ v then
    test d (a,b,c,e,2,2) && test d (a,b,c,e,u,2) &&
    test d (a,b,c,e,2,v) && test d (a,b,c,e,u,v)
  else true

def grid (d : ℕ) : Bool :=
  let axes := List.range d
  axes.all fun a => axes.all fun b => axes.all fun c => axes.all fun e =>
    boundary d (a+1) (b+1) (c+1) (e+1)

def edges (d : ℕ) : Bool :=
  (List.range d).all fun a => (List.range d).all fun c =>
    let i := a+1
    let j := c+1
    decide (i=d ∧ j=d) || test d (i,i,j,j,1,i*j)

def pack {m : ℕ} (X : Fin m → Shape) : Shape :=
  (∑ i, (X i).1, ∑ i, (X i).2.1, ∑ i, (X i).2.2.1, ∑ i, (X i).2.2.2.1,
    ∑ i, (X i).2.2.2.2.1, ∑ i, (X i).2.2.2.2.2)

noncomputable def total {m : ℕ} (X : Fin m → Shape) := ∑ j, rate (X j)

noncomputable def spectral {m : ℕ} (X : Fin m → Shape) := price (pack X)-2*log (total X)

noncomputable def excess {m : ℕ} [NeZero m] (X : Fin m → Shape) :=
  price (pack X) - (Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j))) - 2*log m

def copies (d : ℕ) {m : ℕ} (X : Fin m → Shape) :=
  (Finset.univ.filter fun j => X j = P d).card

def Balanced (d : ℕ) {m : ℕ} (X : Fin m → Shape) : Prop :=
  (∀ j, X j=P d ∨ X j=Q d) ∧ 2*copies d X = m

noncomputable def cap (d : ℕ) := 2*t*log (radius d)

theorem small_dimensions_even_optimum (d : ℕ) (small : 2 ≤ d) (large : d ≤ 5) (m : ℕ) [NeZero m] :
    (∀ X : Fin m → Shape, (∀ i, Fits d (X i)) →
      excess X ≤ spectral X ∧ spectral X ≤ cap d ∧
      (spectral X = cap d ↔ Balanced d X) ∧ (excess X = cap d ↔ Balanced d X)) ∧
    ((∃ X : Fin m → Shape, (∀ i, Fits d (X i)) ∧ spectral X = cap d) ↔ 2 ∣ m) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have mp : 0 < radius d := by unfold radius; positivity
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have sp : 0 < s := by linarith only [tu,law]
  have tp : 0 < t := by linarith only [tl]
  have support :
      (∀ x, x=P d ∨ x=Q d → price x = 2*log d ∧ rate x = d ∧ bill d x = 2*d) ∧
      (∀ x, Fits d x → ¬(x=P d ∨ x=Q d) → bill d x < 2*rate x) := by
    have cert : (grid d && edges d) = true := by
      have a : ([2,3,4,5] : List ℕ).all (fun d => grid d && edges d) = true := by decide
      exact List.all_eq_true.mp a d (by simp; omega)
    simp only [Bool.and_eq_true] at cert
    obtain ⟨allGrid,allEdges⟩ := cert
    have base (x : Shape) (ax : 0 < A x) (bx : 0 < B x) (sx : 0 < S x)
        (ok : test d x = true) : bill d x < 2*rate x := by
      have ap : 0 < (A x:ℝ) := Nat.cast_pos.mpr ax
      have bp : 0 < (B x:ℝ) := Nat.cast_pos.mpr bx
      have np : 0 < (num d x:ℝ) := Nat.cast_pos.mpr (by unfold num; positivity)
      have denp : 0 < (den d:ℝ) := Nat.cast_pos.mpr (by unfold den; positivity)
      have hi : bill d x ≤ 2*((num d x:ℝ)/den d) := by
        have first := mul_le_mul_of_nonneg_right (show s ≤ 29/99 by linarith only [tl,law])
          (Nat.cast_nonneg (α := ℝ) (S x))
        have second := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (α := ℝ) (U x))) mp.le
        refine (add_le_add first second).trans_eq ?_
        unfold num den radius
        push_cast
        field_simp
        ring
      refine hi.trans_lt (mul_lt_mul_of_pos_left ?_ (by norm_num))
      apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
      rw [Real.log_exp,Real.log_div np.ne' denp.ne',price]
      have ct (n k l : ℕ) (h : num d x ^ n < den d ^ n * A x ^ k * B x ^ l) :
          n * (log (num d x) - log (den d)) < k * log (A x) + l * log (B x) := by
        have m := Real.log_lt_log (pow_pos np n)
          (show (num d x:ℝ)^n < (den d:ℝ)^n * A x^k * B x^l by exact_mod_cast h)
        rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
          Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at m
        linarith only [m]
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
      have i := ct 116 17 24 ok.1
      have j := ct 164 24 34 ok.2
      norm_num only [Nat.cast_ofNat] at i j
      unfold s
      rcases le_total (log (A x)) (2*log (B x)) with h|h
      · linarith only [i,mul_le_mul_of_nonneg_right (show 12/29 ≤ t by linarith only [tl])
          (sub_nonneg.mpr h)]
      linarith only [j,mul_le_mul_of_nonneg_right (show t ≤ 17/41 by linarith only [tu])
        (sub_nonneg.mpr h)]
    -- Convexity in a single log rank after dividing out its price.
    have segment (a b k u : ℝ) (ap : 0 ≤ a) (bp : 0 ≤ b)
        (l r x : ℝ) (lp : 0 < l) (lo : l ≤ x) (hi : x ≤ r)
        (e : a+b*l < 2*exp (u+k*log l)) (f : a+b*r < 2*exp (u+k*log r)) :
        a+b*x < 2*exp (u+k*log x) := by
      let g := fun z => a*exp (-k*z)+b*exp ((1-k)*z)
      have turn (y : ℝ) (py : 0 < y) :
          a+b*y < 2*exp (u+k*log y) ↔ g (log y) < 2*exp u := by
        rw [Real.exp_add,← mul_assoc,← div_lt_iff₀ (Real.exp_pos _)]
        have eq : g (log y) = (a+b*y)/exp (k*log y) := by
          unfold g
          rw [neg_mul,Real.exp_neg,sub_mul,one_mul,Real.exp_sub,Real.exp_log py]
          ring
        rw [eq]
      rw [turn x (lp.trans_le lo)]
      rw [turn l lp] at e
      rw [turn r (lp.trans_le (lo.trans hi))] at f
      have tangent (y z : ℝ) : exp z*(y-z+1) ≤ exp y := by
        refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add,add_sub_cancel]
      let z := log x
      have bound (v : ℝ) : g z + (b*exp ((1-k)*z)*(1-k) - a*exp (-k*z)*k)*(v-z) ≤ g v := by
        unfold g
        linarith only [mul_le_mul_of_nonneg_left (tangent (-k*v) (-k*z)) ap,
          mul_le_mul_of_nonneg_left (tangent ((1-k)*v) ((1-k)*z)) bp]
      rcases le_total (b*exp ((1-k)*z)*(1-k)) (a*exp (-k*z)*k) with h|h
      · have p := Real.log_le_log lp lo
        change _ ≤ z at p
        exact (le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr h) (sub_nonpos.mpr p))) (bound (log l))).trans_lt e
      have p := Real.log_le_log (lp.trans_le lo) hi
      change z ≤ _ at p
      exact (le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr p))) (bound (log r))).trans_lt f
    have full (x : Shape) (p : x=P d ∨ x=Q d) :
        price x = 2*log d ∧ rate x = d ∧ bill d x = 2*d := by
      have e : A x = d^4 ∧ B x = d^2 ∧ S x = 4*d ∧ U x = d^2+1 := by
        rcases p with rfl|rfl <;> simp only [P,Q,A,B,S,U] <;> repeat' apply And.intro
        all_goals ring
      obtain ⟨a,b,c,u⟩ := e
      have h : price x = 2*log d := by
        rw [price,a,b,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
        norm_num
        linarith only [congrArg (· * log (d:ℝ)) law]
      refine ⟨h,by rw [rate,h,mul_div_cancel_left₀ _ (by norm_num),Real.exp_log dp],?_⟩
      rw [bill,c,u]
      push_cast
      have eq : t*((d:ℝ)^2+1)/radius d = 2*d*t := by
        unfold radius
        field_simp
      rw [eq]
      linarith only [congrArg (· * (d:ℝ)) law]
    have strict (x : Shape) (hx : Fits d x) (bad : ¬(x=P d ∨ x=Q d)) :
        bill d x < 2*rate x := by
      have atAxis (l : ℕ) (p : ℕ → Bool) (ok : (List.range d).all p = true)
          (lp : 0 < l) (le : l ≤ d) : p (l-1) = true :=
        List.all_eq_true.mp ok _ (List.mem_range.mpr (by omega))
      have edge (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (il : i ≤ d) (jl : j ≤ d)
          (ne : ¬(i=d ∧ j=d)) :
          bill d (i,i,j,j,1,i*j) < 2*rate (i,i,j,j,1,i*j) := by
        have e := atAxis i _ allEdges ip il
        have p := atAxis j _ e jp jl
        simp only [Nat.sub_add_cancel ip,Nat.sub_add_cancel jp,Bool.or_eq_true,decide_eq_true_eq] at p
        exact base _ (by simp only [A]; positivity) (by simp only [B]; positivity)
          (by simp only [S]; positivity) (p.resolve_left ne)
      rcases x with ⟨a,b,c,e,u,v⟩
      obtain ⟨pa,pb,pc,pe,da,db,dc,de,h,i,j,k,p,q⟩ := hx
      have up : 0 < u := Nat.pos_of_ne_zero fun z => by
        have t := h.1
        rw [z,mul_zero] at t
        exact pa.not_ge t
      have vp : 0 < v := Nat.pos_of_ne_zero fun z => by
        have t := j.1
        rw [z,mul_zero] at t
        exact pb.not_ge t
      have tie {a b : ℕ} (g : Bounds a b 1) : a=b := by
        obtain ⟨k,l,_⟩ := g
        simpa only [Nat.mul_one] using (le_antisymm (by simpa only [Nat.mul_one] using k : a ≤ b)
          (by simpa only [Nat.mul_one] using l))
      by_cases r : u=1
      · have eq := p r
        subst u
        subst v
        obtain rfl := tie h
        obtain rfl := tie i
        exact edge a c pa pc da dc (by rintro ⟨rfl,rfl⟩; exact bad (.inl rfl))
      by_cases z : v=1
      · have eq := q z
        subst v
        subst u
        have eq1 := tie j
        have eq2 := tie k
        subst c
        subst e
        have w := edge b a pb pa db da (by rintro ⟨rfl,rfl⟩; exact bad (.inr rfl))
        have ex : A (a,b,b,a,b*a,1) = A (b,b,a,a,1,b*a) := by simp only [A]; ring
        have es : S (a,b,b,a,b*a,1) = S (b,b,a,a,1,b*a) := by simp only [S]; ring
        unfold bill rate price
        rw [ex,es,show B (a,b,b,a,b*a,1) = B (b,b,a,a,1,b*a) by simp [B],
          show U (a,b,b,a,b*a,1) = U (b,b,a,a,1,b*a) by simp [U,add_comm]]
        exact w
      let P₀ := min (a*b) (c*e)
      let Q₀ := min (b*c) (e*a)
      have l : 2 ≤ u := by omega
      have g : 2 ≤ v := by omega
      have h1 : u ≤ P₀ := le_min h.2.2 i.2.2
      have h2 : v ≤ Q₀ := le_min j.2.2 k.2.2
      have cert4 := atAxis e _ (atAxis c _ (atAxis b _ (atAxis a _ allGrid pa da) pb db) pc dc) pe de
      simp only [Nat.sub_add_cancel pa,Nat.sub_add_cancel pb,Nat.sub_add_cancel pc,
        Nat.sub_add_cancel pe] at cert4
      change boundary d a b c e = true at cert4
      dsimp only [boundary] at cert4
      rw [ite_eq_left (show 2 ≤ P₀ ∧ 2 ≤ Q₀ from ⟨l.trans h1,g.trans h2⟩)] at cert4
      simp only [Bool.and_eq_true] at cert4
      let W := fun r q : ℕ => bill d (a,b,c,e,r,q) < 2*rate (a,b,c,e,r,q)
      have corner (r q : ℕ) (rp : 0 < r) (qp : 0 < q) (k : test d (a,b,c,e,r,q) = true) :
          W r q := base _ (by simp only [A]; positivity) (by simp only [B]; positivity)
        (by simp only [S]; positivity) k
      have form (r q : ℕ) (rp : 0 < r) (qp : 0 < q) :
          W r q ↔ s*↑(a+b+c+e:ℕ) + t*((r:ℝ)+q)/radius d <
            2*exp (s*log ((a*b*c*e:ℕ):ℝ)/2+t/2*(log r + log q)) := by
        simp only [W,bill,rate,price,S,A,B,U,Nat.cast_add,Nat.cast_mul]
        rw [Real.log_mul (by positivity : (r:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0)]
        ring_nf
      have swap (r q : ℕ) : W r q ↔ W q r := by
        simp only [W,bill,rate,price,S,A,B,U]
        rw [Nat.add_comm r q,Nat.mul_comm r q]
      have spread (q n m : ℕ) (qp : 0 < q) (low : 2 ≤ m) (high : m ≤ n)
          (b0 : W 2 q) (b1 : W n q) : W m q := by
        let C := s*↑(a+b+c+e:ℕ)+t*q/radius d
        let E := s*log ((a*b*c*e:ℕ):ℝ)/2+t/2*log q
        have rep (r : ℕ) (rp : 0 < r) :
            W r q ↔ C+(t/radius d)*r < 2*exp (E+t/2*log r) := by
          rw [form _ _ rp qp]
          unfold C E
          ring_nf
        have cp : 0 ≤ C := by unfold C; positivity
        rw [rep _ (by omega)]
        exact segment C _ (t/2) E cp (by positivity) _ _ _ (by norm_num : (0:ℝ) < ↑(2:ℕ))
          (Nat.cast_le.mpr low) (Nat.cast_le.mpr high)
          ((rep _ (by norm_num)).mp b0) ((rep _ (by omega)).mp b1)
      have np : 0 < P₀ := up.trans_le h1
      have nq : 0 < Q₀ := vp.trans_le h2
      apply (swap u v).mpr
      exact spread u Q₀ v up g h2
        ((swap _ _).mpr (spread 2 P₀ u (by norm_num) l h1
          (corner 2 2 (by norm_num) (by norm_num) cert4.1.1.1)
          (corner _ 2 np (by norm_num) cert4.1.1.2)))
        ((swap _ _).mpr (spread Q₀ P₀ u nq l h1
          (corner 2 _ (by norm_num) nq cert4.1.2) (corner _ _ np nq cert4.2)))
    exact ⟨full,strict⟩
  obtain ⟨full,strict⟩ := support
  have cm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have pos (X : Fin m → Shape) : 0 < total X :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have compare (X : Fin m → Shape) : excess X ≤ spectral X := by
    let M := Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j))
    have u : total X ≤ ∑ _ : Fin m, exp (M/2) :=
      Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (Finset.le_sup' (fun j => price (X j)) (Finset.mem_univ j)) (by norm_num))
    have h := Real.log_le_log (pos X) u
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.log_mul cm.ne' (Real.exp_pos _).ne',Real.log_exp] at h
    change price (pack X)-M-2*log m ≤ _
    unfold spectral
    linarith only [h]
  have tangent (X : Fin m → Shape) (hx : ∀ j, Fits d (X j)) :
      total X * (spectral X-cap d+2) ≤ ∑ j, bill d (X j) := by
    let z := pack X
    let H := total X
    let M := radius d
    have hp : 0 < H := pos X
    have r : 0 < M := mp
    have px (i : Fin m) : 0 < (X i).1 ∧ 0 < (X i).2.1 ∧
        0 < (X i).2.2.1 ∧ 0 < (X i).2.2.2.1 ∧ 0 < (X i).2.2.2.2.1 ∧
        0 < (X i).2.2.2.2.2 := by
      specialize hx i
      generalize X i = x at hx ⊢
      rcases x with ⟨a,b,c,e,u,v⟩
      obtain ⟨pa,pb,pc,pe,_,_,_,_,h,_,j,_⟩ := hx
      have pu : 0 < u := Nat.pos_of_ne_zero fun z => by
        have w := h.1
        rw [z,mul_zero] at w
        exact pa.not_ge w
      have pv : 0 < v := Nat.pos_of_ne_zero fun z => by
        have w := j.1
        rw [z,mul_zero] at w
        exact pb.not_ge w
      exact ⟨pa,pb,pc,pe,pu,pv⟩
    have ok : 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧
        0 < z.2.2.2.2.1 ∧ 0 < z.2.2.2.2.2 :=
      ⟨Finset.sum_pos (fun i _ => (px i).1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.2) Finset.univ_nonempty⟩
    have sum : bill d z = ∑ j, bill d (X j) := by
      simp only [z,pack,bill,S,U,Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib,div_eq_mul_inv,
        ← Finset.mul_sum,← Finset.sum_mul]
    rw [← sum]
    change H*(price z-2*log H-2*t*log M+2) ≤ s*S z + t*U z/M
    have single (x : ℕ) (h : 0 < x) : H*(log x-log H+1) ≤ x := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos p hp)
      rw [Real.log_div p.ne' hp.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    have pair (x : ℕ) (h : 0 < x) : H*(log x-log H-log M+1) ≤ x/M := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos (div_pos p r) hp)
      rw [Real.log_div (div_pos p r).ne' hp.ne',Real.log_div p.ne' r.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    rcases z with ⟨a,b,c,e,u,v⟩
    obtain ⟨pa,pb,pc,pe,pu,pv⟩ := ok
    simp only [price,A,B,S,U,Nat.cast_mul,Nat.cast_add]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      mul_div_assoc,add_div]
    linarith only [mul_le_mul_of_nonneg_left (single _ pa) sp.le,
      mul_le_mul_of_nonneg_left (single _ pb) sp.le,mul_le_mul_of_nonneg_left (single _ pc) sp.le,
      mul_le_mul_of_nonneg_left (single _ pe) sp.le,mul_le_mul_of_nonneg_left (pair _ pu) tp.le,
      mul_le_mul_of_nonneg_left (pair _ pv) tp.le,
      congrArg (· * H) law,congrArg (· * (H*log H)) law]
  have distinct : Q d ≠ P d := by
    have b : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul small small)
    intro eq
    exact b.ne' (congrArg (fun x : Shape => x.2.2.2.2.1) eq)
  have pureBounds (X : Fin m → Shape) (pure : ∀ j, X j = P d ∨ X j = Q d) :
      excess X = spectral X ∧ spectral X ≤ cap d ∧ (spectral X = cap d ↔ 2*copies d X=m) := by
    let k := copies d X
    let M := radius d
    let H := (m:ℝ)*d
    have hp : 0 < H := by unfold H; positivity
    have hm : 0 < M := mp
    have unit (i : Fin m) := full (X i) (pure i)
    have mass : total X = H := by
      simp only [total,(unit _).2.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,H]
    have cost : Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j)) = 2*log d := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => (unit i).1.le) ?_
      exact (unit 0).1.ge.trans (Finset.le_sup' (fun i => price (X i)) (Finset.mem_univ 0))
    constructor
    · rw [excess,spectral,mass,cost,show log H = log m + log d from Real.log_mul cm.ne' dp.ne']
      ring
    let z := pack X
    have sites (i : Fin m) : (X i).1=d ∧ (X i).2.1=d ∧ (X i).2.2.1=d ∧ (X i).2.2.2.1=d := by
      rcases pure i with h|h <;> simp [h,P,Q]
    have sa : (A z:ℝ) = H^4 := by
      simp only [A,z,pack,(sites _).1,(sites _).2.1,(sites _).2.2.1,(sites _).2.2.2,
        Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,H]
      push_cast
      ring
    let mark := fun i : Fin m => if X i = P d then (1:ℝ) else 0
    have count : ∑ i, mark i = (k:ℝ) := Finset.sum_boole _ _
    have h1 (i : Fin m) :
        ((X i).2.2.2.2.1:ℝ) = (d:ℝ)^2 - mark i*(d^2-1) := by
      rcases pure i with h|h
      · rw [show mark i = 1 by simp [mark,h],h]
        change ((1:ℕ):ℝ) = _
        push_cast; ring
      rw [show mark i = 0 by simp [mark,h,distinct],h]
      change ((d*d:ℕ):ℝ) = _
      push_cast; ring
    have h2 (i : Fin m) :
        ((X i).2.2.2.2.2:ℝ) = 1 + mark i*(d^2-1) := by
      rcases pure i with h|h
      · rw [show mark i = 1 by simp [mark,h],h]
        change ((d*d:ℕ):ℝ) = _
        push_cast; ring
      rw [show mark i = 0 by simp [mark,h,distinct],h]
      change ((1:ℕ):ℝ) = _
      push_cast; ring
    let error := ((k:ℝ) - (m:ℝ)/2)*(d^2-1)
    have sb : (B z:ℝ) = (M*H)^2-error^2 := by
      simp only [B,z,pack,Nat.cast_mul,Nat.cast_sum,h1,h2,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,← Finset.sum_mul,count,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold error M H radius
      field_simp
      ring
    have bp : 0 < (B z:ℝ) := by
      have up (i : Fin m) : 0 < (X i).2.2.2.2.1 ∧ 0 < (X i).2.2.2.2.2 := by
        have dn : 0 < d := by omega
        rcases pure i with h|h <;> simp [h,P,Q,mul_pos dn dn]
      exact Nat.cast_pos.mpr (mul_pos (Finset.sum_pos (fun i _ => (up i).1) Finset.univ_nonempty)
        (Finset.sum_pos (fun i _ => (up i).2) Finset.univ_nonempty))
    have le : (B z:ℝ) ≤ (M*H)^2 := sb.le.trans (sub_le_self _ (sq_nonneg _))
    have transfer : spectral X = cap d + t*(log (B z) - log ((M*H)^2)) := by
      rw [spectral,mass,price]
      change s*log (A z) + t*log (B z)-2*log H =
        2*t*log M + t*(log (B z)-log ((M*H)^2))
      rw [sa,Real.log_pow,Real.log_pow,Real.log_mul hm.ne' hp.ne']
      push_cast
      linarith only [congrArg (· * log H) law]
    rw [transfer]
    refine ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp.le
      (sub_nonpos.mpr (Real.log_le_log bp le))),?_⟩
    constructor
    · intro h
      have e : error = 0 := by
        by_contra n
        have v := Real.log_lt_log bp (sb.trans_lt (sub_lt_self _ (sq_pos_of_ne_zero n)))
        linarith only [h,mul_neg_of_pos_of_neg tp (sub_neg.mpr v)]
      have dif : 0 < (d:ℝ)^2-1 := by
        have r : 2 ≤ (d:ℝ) := by exact_mod_cast small
        nlinarith only [r]
      have e1 : (k:ℝ)-(m:ℝ)/2 = 0 := (mul_eq_zero.mp e).resolve_right dif.ne'
      exact_mod_cast (show 2*(k:ℝ) = m by linarith only [e1])
    · intro cnt
      have e : 2*(k:ℝ) = m := by exact_mod_cast cnt
      have z0 : error = 0 := by unfold error; rw [show (k:ℝ)-(m:ℝ)/2=0 by linarith only [e],zero_mul]
      rw [sb,z0]
      ring_nf
  have attain : (∃ X : Fin m → Shape, (∀ j, Fits d (X j)) ∧ Balanced d X) ↔ 2 ∣ m := by
    constructor
    · rintro ⟨X,_,_,e⟩
      exact ⟨copies d X,e.symm⟩
    rintro ⟨n,h⟩
    rw [two_mul] at h
    have make : ∃ X : Fin (n+n) → Shape, (∀ j, Fits d (X j)) ∧ Balanced d X := by
      let X := Fin.append (fun _ : Fin n => P d) (fun _ : Fin n => Q d)
      have hw : ∀ i, X i=P d ∨ X i=Q d := by
        simp only [X,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
        simp
      have localFit (x : Shape) (p : x=P d ∨ x=Q d) : Fits d x := by
        have dp : 0 < d := by omega
        have ge : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul small small)
        have le : d ≤ d*(d*d) := Nat.le_mul_of_pos_right _ (by omega)
        rcases p with rfl|rfl <;> simp [Fits,Bounds,P,Q,dp,ge.ne',ge.le,le]
      refine ⟨X,fun i => localFit _ (hw i),hw,?_⟩
      have c : copies d X = n := by
        change (Finset.univ.filter fun i => X i=P d).card = n
        have k := Finset.sum_boole (R := ℕ) (fun i => X i=P d) Finset.univ
        simp only [X,Fin.sum_univ_add,Fin.append_left,Fin.append_right] at k
        simpa [X,distinct] using k.symm
      rw [c,two_mul]
    revert make
    rw [h]
    exact id
  have resolve (X : Fin m → Shape) (hx : ∀ i, Fits d (X i)) :
      excess X ≤ spectral X ∧ spectral X ≤ cap d ∧
      (spectral X = cap d ↔ Balanced d X) ∧ (excess X = cap d ↔ Balanced d X) := by
    refine ⟨compare X,?_⟩
    by_cases matchesAll : ∀ i, X i=P d ∨ X i=Q d
    · obtain ⟨eq,hi,iff⟩ := pureBounds X matchesAll
      have yes : spectral X = cap d ↔ Balanced d X :=
        iff.trans ⟨fun h => ⟨matchesAll,h⟩,And.right⟩
      exact ⟨hi,yes,by rw [eq]; exact yes⟩
    obtain ⟨i,no⟩ := not_forall.mp matchesAll
    have lower : (∑ j, bill d (X j)) < ∑ j, 2*rate (X j) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : X j=P d ∨ X j=Q d
        · obtain ⟨_,a,b⟩ := full _ h
          rw [a,b]
        exact (strict _ (hx j) h).le
      exact ⟨i,Finset.mem_univ i,strict _ (hx i) no⟩
    rw [← Finset.mul_sum] at lower
    have h : spectral X < cap d := by
      apply lt_of_mul_lt_mul_left _ (pos X).le
      have u := (tangent X hx).trans_lt lower
      change total X*(spectral X-cap d+2) < 2*total X at u
      linarith only [u]
    have impossible : ¬ Balanced d X := fun k => no (k.1 i)
    exact ⟨h.le,iff_of_false h.ne impossible,iff_of_false ((compare X).trans_lt h).ne impossible⟩
  refine ⟨resolve,?_⟩
  rw [← attain]
  exact exists_congr fun X => and_congr_right fun hx => (resolve X hx).2.2.1

def side₀ (d : ℕ) : Shape := (d,d,1,1,1,d)

def side₁ (d : ℕ) : Shape := (1,1,d,d,1,d)

def wires (d n : ℕ) : Fin (n+n+2) → Shape :=
  Fin.append (Fin.append (fun _ : Fin n => P d) (fun _ : Fin n => Q d)) ![side₀ d,side₁ d]

noncomputable def gain (z n : ℝ) :=
  let d := z^2
  let w := 2*n*d
  let h := w+2*z
  2*(1-t)*log ((w+(d+1))/h)+t*(log ((w+4*d/(d^2+1))/h)+log ((w+4*d^2/(d^2+1))/h))

theorem even_spectral_transition (d n : ℕ)
    (hyp : (6 ≤ d ∧ 2 ≤ n) ∨ (7 ≤ d ∧ 1 ≤ n)) :
    (∀ i, Fits d (wires d n i)) ∧ cap d < spectral (wires d n) := by
  have pad (z n : ℝ) (h : (n=2 ∧ 22/9 ≤ z) ∨ (n=1 ∧ 21/8 ≤ z)) :
      let d := z^2
      let a := 2*n*d+d+1
      let h := 2*n*d+2*z
      let g := d^2+1
      let b := 2*n*d+4*d/g
      let c := 2*n*d+4*d^2/g
      5*(a+h)*(b+c)*(h^2-b*c) < 56*b*c*h*(a-h) := by
    dsimp only
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · obtain ⟨w,hw,rfl⟩ := le_iff_exists_nonneg_add.mp h
      field_simp
      rw [← sub_pos]
      ring_nf
      positivity
    · obtain ⟨w,hw,rfl⟩ := le_iff_exists_nonneg_add.mp h
      field_simp
      rw [← sub_pos]
      ring_nf
      positivity
  have tl : 0 < t := by
    unfold t
    exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have tu : t < 5/12 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 17/12)).mpr
      (by norm_num)]
  -- Two rational bounds on log for x ≥ 1. Both are exact to second order at 1.
  have logs (x : ℝ) (h : 1 ≤ x) :
      2*(x-1)/(x+1) ≤ log x ∧ log x ≤ (x^2-1)/(2*x) := by
    have nonneg (f f' : ℝ → ℝ) (at1 : f 1 = 0)
        (diff : ∀ y : ℝ, 1 ≤ y → HasDerivAt f (f' y) y ∧ 0 ≤ f' y) :
        0 ≤ f x := by
      have m : MonotoneOn f (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun y hy => (diff y hy).1.continuousAt.continuousWithinAt)
          (fun y hy => (diff y (interior_subset hy)).1.differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have e := diff y (interior_subset hy)
        rw [e.1.deriv]
        exact e.2
      rw [← at1]
      exact m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    constructor
    · apply sub_nonneg.mp
      refine nonneg (fun x => log x-2*(x-1)/(x+1))
        (fun x => (x-1)^2/(x*(x+1)^2)) (by norm_num) ?_
      intro y hy
      have p : 0 < y := zero_lt_one.trans_le hy
      refine ⟨?_,by positivity⟩
      have a := hasDerivAt_id' y
      convert (Real.hasDerivAt_log p.ne').sub (((a.sub_const 1).const_mul 2).div
        (a.add_const 1) (by positivity)) using 1
      field_simp
      ring
    · apply sub_nonneg.mp
      refine nonneg (fun x => (x^2-1)/(2*x)-log x)
        (fun x => (x-1)^2/(2*x^2)) (by norm_num) ?_
      intro y hy
      have p : 0 < y := zero_lt_one.trans_le hy
      refine ⟨?_,by positivity⟩
      have a := hasDerivAt_id' y
      convert ((((a.pow 2).sub_const 1).div (a.const_mul 2) (by positivity)).sub
        (Real.hasDerivAt_log p.ne')) using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
  have ratio (a b c h : ℝ) (hp : 0 < h) (ha : h < a) (pb : 0 < b) (pc : 0 < c)
      (hb : b ≤ h) (hc : c ≤ h)
      (q : 5*(a+h)*(b+c)*(h^2-b*c) < 56*b*c*h*(a-h)) :
      0 < 2*(1-t)*log (a/h)+t*(log (b/h)+log (c/h)) := by
    have ap := hp.trans ha
    have lo : 2*(a-h)/(a+h) ≤ log (a/h) := by
      refine le_trans (le_of_eq ?_) (logs _ ((one_le_div hp).mpr ha.le)).1
      field_simp
    have hi (x : ℝ) (xp : 0 < x) (u : x ≤ h) :
        -(h^2-x^2)/(2*x*h) ≤ log (x/h) := by
      have p := (logs (h/x) ((one_le_div xp).mpr u)).2
      rw [Real.log_div hp.ne' xp.ne'] at p
      rw [Real.log_div xp.ne' hp.ne']
      have v : (h^2-x^2)/(2*x*h) = ((h/x)^2-1)/(2*(h/x)) := by field_simp
      rw [neg_div,v]
      linarith only [p]
    have val : 0 < 2*(1-5/12)*(2*(a-h)/(a+h)) +
        5/12*(-(h^2-b^2)/(2*b*h)+ -(h^2-c^2)/(2*c*h)) := by
      field_simp
      linarith only [q]
    have pos := Real.log_pos ((one_lt_div hp).mpr ha)
    have neg := add_nonpos (Real.log_nonpos (div_nonneg pb.le hp.le) ((div_le_one hp).mpr hb))
      (Real.log_nonpos (div_nonneg pc.le hp.le) ((div_le_one hp).mpr hc))
    linarith only [lo,hi b pb hb,hi c pc hc,val,
      mul_le_mul_of_nonneg_right tu.le pos.le,
      mul_le_mul_of_nonpos_right tu.le neg]
  have small (z n : ℝ) (h : (n=2 ∧ 22/9 ≤ z) ∨ (n=1 ∧ 21/8 ≤ z)) : 0 < gain z n := by
    have zp : 2 < z := by rcases h with g|g <;> linarith only [g.2]
    have pn : 0 < n := by rcases h with g|g <;> linarith only [g.1]
    have p : 0 < z := by linarith only [zp]
    have a : 2*z < z^2 + 1 := by nlinarith only [zp]
    have b : 4*z^2/((z^2)^2+1) ≤ 2*z := by
      rw [div_le_iff₀ (by positivity)]
      have w := pow_le_pow_left₀ (by norm_num) zp.le 3
      linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg z),sq_nonneg z,p]
    have c : 4*(z^2)^2/((z^2)^2+1) ≤ 2*z := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right zp.le (sq_nonneg (z^2)),p]
    unfold gain
    dsimp only
    apply ratio _ _ _ _ (by positivity) (add_lt_add_right a _) (by positivity) (by positivity)
      (by linarith only [b]) (by linarith only [c])
    simpa only [add_assoc] using pad z n h
  -- Adding full perpendicular pairs interpolates each normalized rank
  -- toward its benchmark value. Log concavity preserves strict improvement.
  have interpolate (a b x : ℝ) (p : 0 < a) (ab : a ≤ b) (ax : 0 < a+x) :
      a/b * log ((a+x)/a) ≤ log ((b+x)/b) := by
    have q := p.trans_le ab
    have bx : 0 < b+x := by linarith only [ax,ab]
    have l := Real.log_le_sub_one_of_pos (div_pos (div_pos ax p) (div_pos bx q))
    have r := Real.log_le_sub_one_of_pos (div_pos one_pos (div_pos bx q))
    rw [Real.log_div (div_pos ax p).ne' (div_pos bx q).ne'] at l
    rw [Real.log_div one_ne_zero (div_pos bx q).ne',Real.log_one] at r
    have eq : a*((a+x)/a/((b+x)/b)-1)+(b-a)*(1/((b+x)/b)-1) = 0 := by
      field_simp
      ring
    apply le_of_mul_le_mul_left _ q
    rw [← mul_assoc,mul_div_cancel₀ _ q.ne']
    linarith only [mul_le_mul_of_nonneg_left l p.le,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr ab),eq]
  have larger (z n m : ℝ) (p : 0 < z) (q : 0 < n) (le : n ≤ m) (given : 0 < gain z n) :
      0 < gain z m := by
    let d := z^2
    have dp : 0 < d := pow_pos p _
    let a := 2*n*d + 2*z
    let b := 2*m*d + 2*z
    have ap : 0 < a := by unfold a; positivity
    have ab : a ≤ b := by unfold a b; linarith only [mul_le_mul_of_nonneg_right le dp.le]
    have piece (x : ℝ) (xp : 0 < x) : a/b * log ((2*n*d+x)/a) ≤ log ((2*m*d+x)/b) := by
      have h := interpolate a b (x-2*z) ap ab (by unfold a; linarith only [xp,mul_pos q dp])
      rwa [show a+(x-2*z)=2*n*d+x by unfold a; ring,
        show b+(x-2*z)=2*m*d+x by unfold b; ring] at h
    refine lt_of_lt_of_le (mul_pos (div_pos ap (ap.trans_le ab)) given) ?_
    unfold gain
    dsimp only
    have one : 0 ≤ 1-t := by linarith only [tu]
    have A := mul_le_mul_of_nonneg_left (piece (d+1) (by positivity)) one
    have B := mul_le_mul_of_nonneg_left (piece (4*d/(d^2+1)) (by positivity)) tl.le
    have C := mul_le_mul_of_nonneg_left (piece (4*d^2/(d^2+1)) (by positivity)) tl.le
    unfold a b d at *
    linarith only [A,B,C]
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have dn : 0 < d := by omega
  have mp : 0 < radius d := by unfold radius; positivity
  let z := √(d:ℝ)
  have zp : 0 < z := Real.sqrt_pos.mpr dp
  have sq : z^2 = (d:ℝ) := Real.sq_sqrt dp.le
  have law : 2*s+t = 1 := by unfold s; ring
  have sumRule (R : Type) [CommSemiring R] (f : Shape → R) :
      (∑ i, f (wires d n i)) =
        (n:R)*f (P d)+n*f (Q d)+f (side₀ d)+f (side₁ d) := by
    simp only [wires,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    simp [Fin.sum_univ_succ,add_assoc]
  have fit (i : Fin (n+n+2)) : Fits d (wires d n i) := by
    have ge : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul (by omega) (by omega))
    have le : d ≤ d*(d*d) := Nat.le_mul_of_pos_right _ (by omega)
    have h1 : 1 < d := by omega
    have good : ∀ i, Fits d (wires d n i) := by
      simp only [wires,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
      refine ⟨⟨fun _ => ?_,fun _ => ?_⟩,?_⟩
      · simp [Fits,Bounds,P,ge.ne',ge.le,le,dn]
      · simp [Fits,Bounds,Q,ge.ne',ge.le,le,dn]
      intro j
      fin_cases j <;> simp [Fits,Bounds,side₀,side₁,h1.le,h1.ne',dn]
    exact good i
  have value : spectral (wires d n) - cap d = gain z n := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    let L := 2*(n:ℝ)*d
    let a := L+(d+1)
    let b := L+4*d/((d:ℝ)^2+1)
    let c := L+4*(d:ℝ)^2/((d:ℝ)^2+1)
    let h := L+2*z
    have lp : 0 < L := by unfold L; positivity
    have ap : 0 < a := by unfold a; positivity
    have bp : 0 < b := by unfold b; positivity
    have cp : 0 < c := by unfold c; positivity
    have hp : 0 < h := by unfold h; positivity
    have volumeA : (A (pack (wires d n)):ℝ) = a^4 := by
      unfold A pack
      rw [sumRule ℕ (fun x => x.1),sumRule ℕ (fun x => x.2.1),
        sumRule ℕ (fun x => x.2.2.1),sumRule ℕ (fun x => x.2.2.2.1)]
      simp only [P,Q,side₀,side₁,a,L]
      push_cast
      ring
    have volumeB : (B (pack (wires d n)):ℝ) = (b*radius d)*(c*radius d) := by
      unfold B pack
      rw [sumRule ℕ (fun x => x.2.2.2.2.1),sumRule ℕ (fun x => x.2.2.2.2.2)]
      simp only [P,Q,side₀,side₁,b,c,L,radius]
      push_cast
      field_simp
      ring
    have full (x : Shape) (a : A x = d^4) (b : B x = d^2) : rate x = d := by
      rw [rate,price,a,b,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
      conv_rhs => rw [← Real.exp_log dp]
      congr 1
      push_cast
      linarith only [congrArg (· * log (d:ℝ)) law]
    have side (x : Shape) (a : A x = d^2) (b : B x = d) : rate x = z := by
      rw [rate,price,a,b,Nat.cast_pow,Real.log_pow]
      conv_rhs => rw [← Real.exp_log zp]
      congr 1
      rw [show log z = log d /2 from Real.log_sqrt dp.le]
      push_cast
      linarith only [congrArg (· * log (d:ℝ)) law]
    have eq : total (wires d n) = h := by
      rw [total,sumRule ℝ rate,
        full (P d) (by simp only [A,P]; ring) (by simp [B,P,pow_two]),
        full (Q d) (by simp only [A,Q]; ring) (by simp [B,Q,pow_two]),
        side (side₀ d) (by simp [A,side₀,pow_two]) (by simp [B,side₀]),
        side (side₁ d) (by simp [A,side₁,pow_two]) (by simp [B,side₁])]
      unfold h L
      ring
    rw [spectral,price,eq,volumeA,volumeB,Real.log_pow,
      Real.log_mul (mul_pos bp mp).ne' (mul_pos cp mp).ne',
      Real.log_mul bp.ne' mp.ne',Real.log_mul cp.ne' mp.ne',cap]
    unfold gain
    dsimp only
    rw [sq]
    change s*(↑(4:ℕ)*log a)+t*((log b+log (radius d))+(log c+log (radius d))) -
        2*log h - 2*t*log (radius d) =
      2*(1-t)*log (a/h)+t*(log (b/h)+log (c/h))
    rw [Real.log_div ap.ne' hp.ne',Real.log_div bp.ne' hp.ne',Real.log_div cp.ne' hp.ne']
    push_cast
    unfold s
    ring
  refine ⟨fit,sub_pos.mp ?_⟩
  rw [value]
  rcases hyp with ⟨h,n0⟩ | ⟨h,n0⟩
  · have zs : 22/9 ≤ z := by
      have q : 6 ≤ (d:ℝ) := by exact_mod_cast h
      nlinarith only [zp,sq,q]
    exact larger z 2 n zp (by norm_num) (by exact_mod_cast n0) (small _ _ (Or.inl ⟨rfl,zs⟩))
  · have zs : 21/8 ≤ z := by
      have q : 7 ≤ (d:ℝ) := by exact_mod_cast h
      nlinarith only [zp,sq,q]
    exact larger z 1 n zp (by norm_num) (by exact_mod_cast n0) (small _ _ (Or.inr ⟨rfl,zs⟩))

/-! ## Odd multiplicities in dimension two -/

namespace Odd

noncomputable def loss (x : Shape) := 2*rate x - bill 2 x

noncomputable def best (m : ℕ) := t*log ((25*(m:ℝ)^2-9)/(16*(m:ℝ)^2))

def Near {m : ℕ} (X : Fin m → Shape) : Prop :=
  (∀ j, X j=P 2 ∨ X j=Q 2) ∧ (2*copies 2 X+1=m ∨ 2*copies 2 X=m+1)

def threshold (x : Shape) : ℕ := 293*S x + 332*U x

def shifted (x : Shape) := (4+x.1)*(4+x.2.1)*(4+x.2.2.1)*(4+x.2.2.2.1)

def tick (x : Shape) :=
  let n := threshold x
  let low := if S x = 6 ∧ shifted x = 900 ∧ n ≤ 2754 then 74 else 148
  max ((n+low+1)/2) ((4*n+6-2000)/7)

def check (x : Shape) : Bool :=
  decide (x=P 2) || decide (x=Q 2) ||
    (decide (0 < tick x ∧ 0 < A x ∧ 0 < B x ∧ A x ≤ B x ^ 2) &&
      decide ((tick x)^20 ≤ 1000^20*A x^3*B x^4) &&
      decide (threshold x + 74 ≤ 2*tick x ∧ 4*threshold x ≤ 2000+7*tick x) &&
      decide (threshold x + 148 ≤ 2*tick x ∨ (S x = 6 ∧ shifted x = 900 ∧ threshold x ≤ 2754)))

theorem binary_odd_optimum (m : ℕ) [NeZero m] (hm : 3 ≤ m) (odd : m%2=1) :
    (∀ X : Fin m → Shape, (∀ i, X i ∈ catalogue) →
      excess X ≤ spectral X ∧ spectral X ≤ best m ∧
      (spectral X = best m ↔ Near X) ∧ (excess X = best m ↔ Near X)) ∧
    ∃ X : Fin m → Shape, (∀ i, X i ∈ catalogue) ∧ excess X = best m ∧ spectral X = best m := by
  let d : ℕ := 2
  have small : 2 ≤ d := le_rfl
  have dp : 0 < (d:ℝ) := by norm_num [d]
  have mp : 0 < radius d := by unfold radius; positivity
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have sp : 0 < s := by linarith only [tu,law]
  have tp : 0 < t := by linarith only [tl]
  have cm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have pos (X : Fin m → Shape) : 0 < total X :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have compare (X : Fin m → Shape) : excess X ≤ spectral X := by
    let M := Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j))
    have u : total X ≤ ∑ _ : Fin m, exp (M/2) :=
      Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (Finset.le_sup' (fun j => price (X j)) (Finset.mem_univ j)) (by norm_num))
    have h := Real.log_le_log (pos X) u
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.log_mul cm.ne' (Real.exp_pos _).ne',Real.log_exp] at h
    change price (pack X)-M-2*log m ≤ _
    unfold spectral
    linarith only [h]
  have full (x : Shape) (p : x=P d ∨ x=Q d) :
      price x = 2*log d ∧ rate x = d ∧ bill d x = 2*d := by
    have e : A x = d^4 ∧ B x = d^2 ∧ S x = 4*d ∧ U x = d^2+1 := by
      rcases p with rfl|rfl <;> simp only [P,Q,A,B,S,U] <;> repeat' apply And.intro
      all_goals ring
    obtain ⟨a,b,c,u⟩ := e
    have h : price x = 2*log d := by
      rw [price,a,b,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
      norm_num
      unfold s; ring
    refine ⟨h,by rw [rate,h,mul_div_cancel_left₀ _ (by norm_num),Real.exp_log dp],?_⟩
    rw [bill,c,u]
    push_cast
    have eq : t*((d:ℝ)^2+1)/radius d = 2*d*t := by
      unfold radius
      field_simp
    rw [eq]
    linarith only [congrArg (· * (d:ℝ)) law]
  have distinct : Q d ≠ P d := by
    have b : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul small small)
    intro eq
    exact b.ne' (congrArg (fun x : Shape => x.2.2.2.2.1) eq)
  have pureBounds (X : Fin m → Shape) (pure : ∀ j, X j = P d ∨ X j = Q d) :
      excess X = spectral X ∧ spectral X ≤ best m ∧ (spectral X = best m ↔ 2*copies d X+1=m ∨ 2*copies d X=m+1) := by
    let k := copies d X
    let M := radius d
    let H := (m:ℝ)*d
    have hp : 0 < H := by unfold H; positivity
    have hm : 0 < M := mp
    have unit (i : Fin m) := full (X i) (pure i)
    have mass : total X = H := by
      simp only [total,(unit _).2.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,H]
    have cost : Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j)) = 2*log d := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => (unit i).1.le) ?_
      exact (unit 0).1.ge.trans (Finset.le_sup' (fun i => price (X i)) (Finset.mem_univ 0))
    constructor
    · rw [excess,spectral,mass,cost,show log H = log m + log d from Real.log_mul cm.ne' dp.ne']
      ring
    let z := pack X
    have sites (i : Fin m) : (X i).1=d ∧ (X i).2.1=d ∧ (X i).2.2.1=d ∧ (X i).2.2.2.1=d := by
      rcases pure i with h|h <;> simp [h,P,Q]
    have sa : (A z:ℝ) = H^4 := by
      simp only [A,z,pack,(sites _).1,(sites _).2.1,(sites _).2.2.1,(sites _).2.2.2,
        Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,H]
      push_cast
      ring
    let mark := fun i : Fin m => if X i = P d then (1:ℝ) else 0
    have count : ∑ i, mark i = (k:ℝ) := Finset.sum_boole _ _
    have h1 (i : Fin m) :
        ((X i).2.2.2.2.1:ℝ) = (d:ℝ)^2 - mark i*(d^2-1) := by
      rcases pure i with h|h
      · rw [show mark i = 1 by simp [mark,h],h]
        change ((1:ℕ):ℝ) = _
        push_cast; ring
      rw [show mark i = 0 by simp [mark,h,distinct],h]
      change ((d*d:ℕ):ℝ) = _
      push_cast; ring
    have h2 (i : Fin m) :
        ((X i).2.2.2.2.2:ℝ) = 1 + mark i*(d^2-1) := by
      rcases pure i with h|h
      · rw [show mark i = 1 by simp [mark,h],h]
        change ((d*d:ℕ):ℝ) = _
        push_cast; ring
      rw [show mark i = 0 by simp [mark,h,distinct],h]
      change ((1:ℕ):ℝ) = _
      push_cast; ring
    let error := ((k:ℝ) - (m:ℝ)/2)*(d^2-1)
    have sb : (B z:ℝ) = (M*H)^2-error^2 := by
      simp only [B,z,pack,Nat.cast_mul,Nat.cast_sum,h1,h2,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,← Finset.sum_mul,count,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold error M H radius
      field_simp
      ring
    have bp : 0 < (B z:ℝ) := by
      have up (i : Fin m) : 0 < (X i).2.2.2.2.1 ∧ 0 < (X i).2.2.2.2.2 := by
        have dn : 0 < d := by omega
        rcases pure i with h|h <;> simp [h,P,Q,mul_pos dn dn]
      exact Nat.cast_pos.mpr (mul_pos (Finset.sum_pos (fun i _ => (up i).1) Finset.univ_nonempty)
        (Finset.sum_pos (fun i _ => (up i).2) Finset.univ_nonempty))
    let Z := (25*(m:ℝ)^2-9)/4
    have formula : spectral X = t*(log (B z)-2*log H) := by
      rw [spectral,mass,price]
      change s*log (A z) + t*log (B z)-2*log H = _
      rw [sa,Real.log_pow]
      push_cast
      linarith only [congrArg (· * log H) law]
    have quad : (B z:ℝ) = (25*(m:ℝ)^2 - 9*(2*(k:ℝ)-m)^2)/4 := by
      rw [sb]
      norm_num [M,H,radius,error,d]
      ring
    have evenGap : (1:ℝ) ≤ (2*(k:ℝ)-m)^2 := by
      rcases (show 2*k+1 ≤ m ∨ m+1 ≤ 2*k by omega) with a|a
      · have t : 2*(k:ℝ)+1 ≤ m := by exact_mod_cast a
        nlinarith only [t]
      · have t : (m:ℝ)+1 ≤ 2*k := by exact_mod_cast a
        nlinarith only [t]
    have bz : (B z:ℝ) ≤ Z := by unfold Z; linarith only [quad,evenGap]
    have goal : best m = t*(log Z-2*log H) := by
      rw [best,show (25*(m:ℝ)^2-9)/(16*(m:ℝ)^2) = Z/H^2 by
        unfold Z H d; push_cast; ring,Real.log_div (bp.trans_le bz).ne' (by positivity),
        Real.log_pow]
      push_cast
      rfl
    rw [formula,goal]
    refine ⟨mul_le_mul_of_nonneg_left (sub_le_sub (Real.log_le_log bp bz) le_rfl) tp.le,?_⟩
    constructor
    · intro eq
      by_contra! neq
      have larger : 1 < (2*(k:ℝ)-m)^2 := by
        rcases (show 2*k+2 ≤ m ∨ m+2 ≤ 2*k by omega) with a|a
        · have t : 2*(k:ℝ)+2 ≤ m := by exact_mod_cast a
          nlinarith only [t]
        · have t : (m:ℝ)+2 ≤ 2*k := by exact_mod_cast a
          nlinarith only [t]
      have e : (B z:ℝ) < Z := by unfold Z; linarith only [quad,larger]
      linarith only [eq,mul_lt_mul_of_pos_left (Real.log_lt_log bp e) tp]
    · intro cnt
      have eq : (2*(k:ℝ)-m)^2 = 1 := by
        rcases cnt with h|h
        · have v : 2*(k:ℝ)+1 = m := by exact_mod_cast h
          rw [← v]; ring
        · have v : 2*(k:ℝ) = m+1 := by exact_mod_cast h
          rw [v]; ring
      rw [quad,eq]
      unfold Z
      ring_nf
  have tested : catalogue.all check = true := by decide
  have certified (x : Shape) (h : x ∈ catalogue) (ne : ¬(x=P 2 ∨ x=Q 2)) :
      74/1000 ≤ loss x ∧ rate x ≤ 2+4*loss x ∧
      (148/1000 ≤ loss x ∨ S x=6 ∧ shifted x=900 ∧ bill 2 x ≤ 2754/1000) := by
    have z := List.all_eq_true.mp tested x h
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
    obtain ⟨⟨⟨⟨kp,ap,bp,e⟩,power⟩,p,q⟩,r⟩ := z.resolve_left ne
    have low : (tick x:ℝ) ≤ 1000*rate x := by
      have k : 0 < (tick x:ℝ) := Nat.cast_pos.mpr kp
      have a : 0 < (A x:ℝ) := Nat.cast_pos.mpr ap
      have b : 0 < (B x:ℝ) := Nat.cast_pos.mpr bp
      have u := Real.log_le_log a (show (A x:ℝ) ≤ (B x:ℝ)^2 by exact_mod_cast e)
      rw [Real.log_pow] at u
      have v := Real.log_le_log (pow_pos k 20)
        (show (tick x:ℝ)^20 ≤ 1000^20*(A x:ℝ)^3*(B x:ℝ)^4 by exact_mod_cast power)
      rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at v
      apply (Real.log_le_log_iff k (mul_pos (by norm_num) (Real.exp_pos _))).mp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,price]
      push_cast at u v
      unfold s
      linarith only [v,mul_le_mul_of_nonneg_right (show 2/5 ≤ t by linarith only [tl]) (sub_nonneg.mpr u)]
    have upper : 1000*bill 2 x ≤ threshold x := by
      have a := mul_le_mul_of_nonneg_right (show s ≤ 293/1000 by linarith only [law,tl])
        (Nat.cast_nonneg (α := ℝ) (S x))
      have b := mul_le_mul_of_nonneg_right (show t ≤ 415/1000 by linarith only [tu])
        (Nat.cast_nonneg (α := ℝ) (U x))
      unfold bill threshold radius
      push_cast
      linarith only [a,b]
    have i : (threshold x:ℝ)+74 ≤ 2*tick x := by exact_mod_cast p
    have j : 4*(threshold x:ℝ) ≤ 2000+7*tick x := by exact_mod_cast q
    unfold loss
    refine ⟨by linarith only [i,low,upper],by linarith only [j,low,upper],?_⟩
    rcases r with u|⟨a,b,u⟩
    · left
      linarith only [show (threshold x:ℝ)+148 ≤ 2*tick x by exact_mod_cast u,low,upper]
    exact .inr ⟨a,b,by linarith only [upper,show (threshold x:ℝ) ≤ 2754 by exact_mod_cast u]⟩
  have tangent (X : Fin m → Shape) (hx : ∀ i, X i ∈ catalogue) (pad : ℝ)
      (rule : pad=0 ∨ (A (pack X) = 900 ∧ S (pack X) = 22 ∧ pad=2/121)) :
      total X*(spectral X - cap d + 2 + s*pad) ≤ ∑ j, bill d (X j) := by
    let z := pack X
    let H := total X
    let M := radius d
    have hp : 0 < H := pos X
    have r : 0 < M := mp
    have px (i : Fin m) : 0 < (X i).1 ∧ 0 < (X i).2.1 ∧
        0 < (X i).2.2.1 ∧ 0 < (X i).2.2.2.1 ∧ 0 < (X i).2.2.2.2.1 ∧
        0 < (X i).2.2.2.2.2 := by
      let test := fun x : Shape => decide (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧
        0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2.1 ∧ 0 < x.2.2.2.2.2)
      have valid : catalogue.all test = true := by dsimp [test]; decide
      exact of_decide_eq_true (List.all_eq_true.mp valid _ (hx i))
    have ok : 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧
        0 < z.2.2.2.2.1 ∧ 0 < z.2.2.2.2.2 :=
      ⟨Finset.sum_pos (fun i _ => (px i).1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.2) Finset.univ_nonempty⟩
    have sum : bill d z = ∑ j, bill d (X j) := by
      simp only [z,pack,bill,S,U,Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib,div_eq_mul_inv,
        ← Finset.mul_sum,← Finset.sum_mul]
    have single (x : ℕ) (h : 0 < x) : H*(log x-log H+1) ≤ x := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos p hp)
      rw [Real.log_div p.ne' hp.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    have pair (x : ℕ) (h : 0 < x) : H*(log x-log H-log M+1) ≤ x/M := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos (div_pos p r) hp)
      rw [Real.log_div (div_pos p r).ne' hp.ne',Real.log_div p.ne' r.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    have site : H*(log (A z)-4*log H+4+pad) ≤ S z := by
      rcases rule with h|⟨a,b,c⟩
      · rcases z with ⟨a,b,c,e,u,v⟩
        obtain ⟨pa,pb,pc,pe,_,_⟩ := ok
        simp only [A,S,Nat.cast_mul,Nat.cast_add,h]
        rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        linarith only [single a pa,single b pb,single c pc,single e pe]
      · change A z = 900 at a
        change S z = 22 at b
        have slope := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 11/2) hp)
        rw [Real.log_div (by norm_num) hp.ne'] at slope
        have ratio := Real.log_le_sub_one_of_pos (show (0:ℝ) < 30 / ((11/2)^2) by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at ratio
        rw [a,b,c]
        push_cast at ratio ⊢
        rw [show (900:ℝ) = 30^2 by norm_num,Real.log_pow]
        push_cast
        have q : H*(log (11/2)-log H+1) ≤ 11/2 := by
          rw [mul_comm]
          exact (le_div_iff₀ hp).mp (by linarith only [slope])
        linarith only [q,mul_le_mul_of_nonneg_left ratio hp.le]
    have bands : H*(log (B z)-2*log H-2*log M+2) ≤ U z/M := by
      obtain ⟨_,_,_,_,pu,pv⟩ := ok
      simp only [B,U,Nat.cast_mul,Nat.cast_add]
      rw [Real.log_mul (by positivity) (by positivity),add_div]
      linarith only [pair _ pu,pair _ pv]
    rw [← sum]
    change H*(s*log (A z)+t*log (B z)-2*log H-2*t*log M+2+s*pad) ≤ s*S z + t*U z/M
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left site sp.le,mul_le_mul_of_nonneg_left bands tp.le,
      congrArg (· * H) law,congrArg (· * (H*log H)) law]
  have ratio : cap d - best m ≤ 9*t/(25*(m:ℝ)^2-9) := by
    have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 < 25*(m:ℝ)^2-9 := by nlinarith only [h3]
    have r : 0 < (25*(m:ℝ)^2-9)/(16*(m:ℝ)^2) := by positivity
    have diff : (radius d)^2/((25*(m:ℝ)^2-9)/(16*(m:ℝ)^2)) =
        1+9/(25*(m:ℝ)^2-9) := by
      rw [show radius d = 5/4 by norm_num [radius,d]]
      field_simp
      ring
    have v := Real.log_le_sub_one_of_pos (div_pos (pow_pos mp 2) r)
    rw [Real.log_div (by positivity) r.ne',Real.log_pow,diff] at v
    push_cast at v
    rw [cap,best,mul_comm (9:ℝ) t,mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left v tp.le]
  have mixed (X : Fin m → Shape) (hx : ∀ i, X i ∈ catalogue)
      (bad : ¬∀ i, X i = P d ∨ X i = Q d) : spectral X < best m := by
    let H := total X
    let D := ∑ i, loss (X i)
    have hp : 0 < H := pos X
    obtain ⟨j,ne⟩ := not_forall.mp bad
    have cost (i : Fin m) : 0 ≤ loss (X i) ∧ rate (X i) ≤ 2+4*loss (X i) := by
      by_cases k : X i=P d ∨ X i=Q d
      · obtain ⟨_,u,v⟩ := full _ k
        unfold loss
        rw [u,v]
        norm_num [d]
      obtain ⟨a,b,_⟩ := certified _ (hx i) k
      exact ⟨by linarith only [a],b⟩
    have mass : H ≤ 2*m+4*D := by
      have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cost i).2)
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum] at b
      rw [mul_comm (m:ℝ) 2] at b
      exact b
    have exactSum : D = 2*H - ∑ i, bill d (X i) := by
      simp only [D,H,total,loss,Finset.sum_sub_distrib,← Finset.mul_sum,d]
    have low (pad : ℝ)
        (rule : pad=0 ∨ (A (pack X) = 900 ∧ S (pack X) = 22 ∧ pad=2/121))
        (cover : 9*t/(25*(m:ℝ)^2-9)*H < D+s*pad*H) : spectral X < best m := by
      apply lt_of_mul_lt_mul_left _ hp.le
      have h := tangent X hx pad rule
      change H*(spectral X-cap d+2+s*pad) ≤ _ at h
      linarith only [h,exactSum,cover,mul_le_mul_of_nonneg_right ratio hp.le]
    have inside : loss (X j) ≤ D :=
      Finset.single_le_sum (f := fun i => loss (X i)) (fun i _ => (cost i).1) (Finset.mem_univ j)
    obtain ⟨smallLoss,_,row⟩ := certified _ (hx j) ne
    have floor := smallLoss.trans inside
    have crude (ok : 5 ≤ m ∨ 148/1000 ≤ D) : spectral X < best m := by
      apply low 0 (Or.inl rfl)
      rw [div_mul_eq_mul_div]
      have h3 : 3 ≤ (m:ℝ) := by exact_mod_cast hm
      have den : 0 < 25*(m:ℝ)^2-9 := by nlinarith only [h3]
      rw [div_lt_iff₀ den]
      have up := mul_le_mul_of_nonneg_right tu hp.le
      rcases ok with h|h
      · have h5 : 5 ≤ (m:ℝ) := by exact_mod_cast h
        linarith only [up,mass,mul_le_mul_of_nonneg_right floor
          (show 0 ≤ 25*(m:ℝ)^2-24 by nlinarith only [h5]),
          mul_nonneg (sub_nonneg.mpr h5) cm.le,h5,hp]
      · linarith only [up,mass,mul_le_mul_of_nonneg_right h
          (show 0 ≤ 25*(m:ℝ)^2-24 by nlinarith only [h3]),
          mul_nonneg (sub_nonneg.mpr h3) cm.le,h3,hp]
    by_cases easy : 5 ≤ m ∨ 148/1000 ≤ D
    · exact crude easy
    have short : D < 148/1000 := lt_of_not_ge fun h => easy (.inr h)
    have three : m=3 := by have e : ¬5 ≤ m := fun h => easy (.inl h); omega
    obtain ⟨u,v,p⟩ := row.resolve_left (fun h => short.not_ge (h.trans inside))
    have other (i : Fin m) (n : i ≠ j) : X i=P d ∨ X i=Q d := by
      by_contra k
      have hi : loss (X i) ≤ ∑ z ∈ Finset.univ.erase j, loss (X z) :=
        Finset.single_le_sum (f := fun z => loss (X z)) (fun z _ => (cost z).1)
          (Finset.mem_erase.mpr ⟨n,Finset.mem_univ i⟩)
      have eq : loss (X j) + ∑ z ∈ Finset.univ.erase j, loss (X z) = D :=
        Finset.add_sum_erase Finset.univ (fun z => loss (X z)) (Finset.mem_univ j)
      linarith only [hi,eq,short,smallLoss,(certified _ (hx i) k).1]
    have rest (f : Shape → ℕ) (a : ℕ) (h : f (P d) = a) (k : f (Q d) = a) :
        (∑ i, f (X i)) = 2*a+f (X j) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have e : (∑ i ∈ Finset.univ.erase j, f (X i)) = ∑ _ ∈ Finset.univ.erase j, a := by
        apply Finset.sum_congr rfl
        intro i h1
        rcases other i (Finset.mem_erase.mp h1).1 with t|t
        · rw [t,h]
        rw [t,k]
      rw [e,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,three,smul_eq_mul]
    have a : A (pack X) = 900 := by
      unfold A pack
      rw [rest (fun x => x.1) 2 rfl rfl,rest (fun x => x.2.1) 2 rfl rfl,
        rest (fun x => x.2.2.1) 2 rfl rfl,rest (fun x => x.2.2.2.1) 2 rfl rfl]
      exact v
    have b : S (pack X) = 22 := by
      unfold S pack
      rw [rest (fun x => x.1) 2 rfl rfl,rest (fun x => x.2.1) 2 rfl rfl,
        rest (fun x => x.2.2.1) 2 rfl rfl,rest (fun x => x.2.2.2.1) 2 rfl rfl]
      unfold S at u
      dsimp only
      omega
    have bound : H ≤ 11/2 := by
      have e : (∑ i ∈ Finset.univ.erase j, bill d (X i)) = ∑ _ ∈ Finset.univ.erase j, (4:ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i h
        rw [(full _ (other i (Finset.mem_erase.mp h).1)).2.2]
        norm_num [d]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),e,
        Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
        Fintype.card_fin,three,nsmul_eq_mul] at exactSum
      norm_num at exactSum
      change bill d (X j) ≤ 2754/1000 at p
      linarith only [exactSum,p,short]
    refine low (2/121) (.inr ⟨a,b,rfl⟩) ?_
    rw [three]
    push_cast
    linarith only [bound,floor,hp,mul_le_mul_of_nonneg_right tu hp.le,congrArg (· * H) law]
  have answer (X : Fin m → Shape) (hx : ∀ i, X i ∈ catalogue) :
      excess X ≤ spectral X ∧ spectral X ≤ best m ∧
      (spectral X = best m ↔ Near X) ∧ (excess X = best m ↔ Near X) := by
    refine ⟨compare X,?_⟩
    by_cases h : ∀ i, X i=P d ∨ X i=Q d
    · obtain ⟨eq,le,iff⟩ := pureBounds X h
      have test : spectral X = best m ↔ Near X := iff.trans ⟨fun q => ⟨h,q⟩,And.right⟩
      exact ⟨le,test,by rw [eq]; exact test⟩
    have a := mixed X hx h
    have b : ¬ Near X := fun k => h k.1
    exact ⟨a.le,iff_of_false a.ne b,iff_of_false ((compare X).trans_lt a).ne b⟩
  refine ⟨answer,?_⟩
  have make (n : ℕ) : ∃ X : Fin (n+(n+1)) → Shape, (∀ i, X i ∈ catalogue) ∧ Near X := by
    let X := Fin.append (fun _ : Fin n => P 2) (fun _ : Fin (n+1) => Q 2)
    have hw : ∀ i, X i=P 2 ∨ X i=Q 2 := by
      simp only [X,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
      simp
    have cnt : copies 2 X = n := by
      have k := Finset.sum_boole (R := ℕ) (fun i => X i=P 2) Finset.univ
      simp only [X,Fin.sum_univ_add,Fin.append_left,Fin.append_right] at k
      simpa [copies,X,show Q 2 ≠ P 2 by decide] using k.symm
    refine ⟨X,?_,hw,.inl (by rw [cnt]; omega)⟩
    intro i
    rcases hw i with h|h <;> rw [h] <;> decide
  obtain ⟨X,a,b⟩ : ∃ X : Fin m → Shape, (∀ i, X i ∈ catalogue) ∧ Near X := by
    have e : m = m/2+(m/2+1) := by omega
    rw [e]
    exact make (m/2)
  exact ⟨X,a,(answer X a).2.2.2.mpr b,(answer X a).2.2.1.mpr b⟩

end Odd

/-! ## Five remaining small cases -/

namespace Finite

def cases : List (ℕ × ℕ) := [(3,3),(4,3),(5,3),(6,3),(6,4)]

def drop (d m : ℕ) : ℕ :=
  if m = 4 then 0 else if d = 3 then 31 else if d = 4 then 29 else if d = 5 then 22 else 14

def slack (d m : ℕ) : ℕ :=
  if m = 4 then 143 else if d = 3 then 94 else if d = 4 then 118 else if d = 5 then 113 else 177

def Valid (d : ℕ) (x : Shape) : Prop :=
  Fits d x ∧ x.1 ≤ B x ∧ x.2.1 ≤ B x ∧ x.2.2.1 ≤ B x ∧ x.2.2.2.1 ≤ B x

noncomputable def floorScore (d m : ℕ) : ℝ := cap d - drop d m/1000

def atoms (d m : ℕ) : List Shape :=
  if d = 3 ∧ m = 3 then
    [(1,1,3,3,1,3),
     (1,3,3,1,3,1),
     (2,2,3,3,1,6),
     (2,3,3,2,6,1),
     (3,1,1,3,3,1),
     (3,2,2,3,6,1),
     (3,3,1,1,1,3),
     (3,3,2,2,1,6),
     (3,3,3,3,1,9),
     (3,3,3,3,9,1)] else
  if d = 4 ∧ m = 3 then
    [(1,1,4,4,1,4),
     (1,4,4,1,4,1),
     (3,3,4,4,1,12),
     (3,4,4,3,12,1),
     (4,1,1,4,4,1),
     (4,3,3,4,12,1),
     (4,4,1,1,1,4),
     (4,4,3,3,1,12),
     (4,4,4,4,1,16),
     (4,4,4,4,16,1)] else
  if d = 5 ∧ m = 3 then
    [(1,1,5,5,1,5),
     (1,5,5,1,5,1),
     (5,1,1,5,5,1),
     (5,5,1,1,1,5),
     (5,5,5,5,1,25),
     (5,5,5,5,25,1)] else
  if d = 6 ∧ m = 3 then
    [(1,1,5,5,1,5),
     (1,1,6,6,1,6),
     (1,5,5,1,5,1),
     (1,6,6,1,6,1),
     (5,1,1,5,5,1),
     (5,5,1,1,1,5),
     (5,5,6,6,1,30),
     (5,6,6,5,30,1),
     (6,1,1,6,6,1),
     (6,5,5,6,30,1),
     (6,6,1,1,1,6),
     (6,6,5,5,1,30),
     (6,6,6,6,1,36),
     (6,6,6,6,36,1)] else
  if d = 6 ∧ m = 4 then
    [(1,1,4,4,1,4),
     (1,1,5,5,1,5),
     (1,1,6,6,1,6),
     (1,4,4,1,4,1),
     (1,5,5,1,5,1),
     (1,6,6,1,6,1),
     (4,1,1,4,4,1),
     (4,4,1,1,1,4),
     (5,1,1,5,5,1),
     (5,5,1,1,1,5),
     (5,5,6,6,1,30),
     (5,6,6,5,30,1),
     (6,1,1,6,6,1),
     (6,5,5,6,30,1),
     (6,6,1,1,1,6),
     (6,6,5,5,1,30),
     (6,6,6,6,1,36),
     (6,6,6,6,36,1)] else
  []

def base (d : ℕ) := 99*70*(d^2+1)

def num (d : ℕ) (x : Shape) := 29*(70*(d^2+1)*S x + 198*d*U x)

def den (d m : ℕ) := (2000-drop d m)*base d

def test (d m r h : ℕ) (x : Shape) :=
  let n := 1000*num d x+r*base d-h*base d
  decide (0 < n) &&
  decide (n ^ 116 < den d m ^ 116 * A x ^ 17 * B x ^ 24) &&
  decide (n ^ 164 < den d m ^ 164 * A x ^ 24 * B x ^ 34)

def corner (d m : ℕ) := test d m ((m-1)*slack d m) 0

def penalty (d : ℕ) := if d = 6 then 429 else 2*slack d 3

def bulk (d : ℕ) := test d 3 (penalty d) 0

def box (d a b c e l r : ℕ) : Bool :=
  let u := min (a*b) (c*e)
  let v := min (b*c) (e*a)
  let lo := if a = 1 then max l b else l
  let hi := if a = 1 then max r e else r
  if lo ≤ u ∧ hi ≤ v then
    bulk d (a,b,c,e,lo,hi) && bulk d (a,b,c,e,u,hi) &&
    bulk d (a,b,c,e,lo,v) && bulk d (a,b,c,e,u,v)
  else true

def boundary (d a b c e : ℕ) : Bool :=
  if a ≤ b ∧ a ≤ c ∧ b ≤ e then
    if c ≤ 4 ∧ e ≤ 4 then box d a b c e 2 2
    else box d a b c e 3 2 && box d a b c e 2 3
  else true

def grid (d : ℕ) : Bool :=
  let axes := List.range d
  axes.all fun a => axes.all fun b => axes.all fun c => axes.all fun e =>
    boundary d (a+1) (b+1) (c+1) (e+1)

def links (d m : ℕ) : Bool :=
  (List.range d).all fun a => (List.range d).all fun c =>
    let i := a+1
    let j := c+1
    let p : Shape := (i,i,j,j,1,i*j)
    let q : Shape := (j,i,i,j,i*j,1)
    test d m 0 (slack d m) p && (corner d m p || decide (p ∈ atoms d m ∧ q ∈ atoms d m))

theorem small_spectral_screen (d m : ℕ) (ok : (d,m) ∈ cases) :
    ∀ X : Fin m → Shape, (∀ j, Valid d (X j)) → floorScore d m ≤ spectral X →
      ∀ j, X j ∈ atoms d m := by
  have data : (d=3 ∧ m=3) ∨ (d=4 ∧ m=3) ∨ (d=5 ∧ m=3) ∨ (d=6 ∧ m=3) ∨ (d=6 ∧ m=4) := by
    simpa [cases] using ok
  have dpos : 0 < d := by omega
  have mpos : 0 < m := by omega
  have small : drop d m < 2000 := by unfold drop; split_ifs <;> decide
  have cert : cases.all (fun z => links z.1 z.2 &&
      decide (drop z.1 z.2 ≤ drop z.1 3 ∧ (z.2-1)*slack z.1 z.2 ≤ penalty z.1)) = true := by decide
  have v := List.all_eq_true.mp cert (d,m) ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨allLinks,dropLe,penLe⟩ := v
  have allGrid : grid d = true := by
    have h : ([3,4,5,6] : List ℕ).all grid = true := by decide
    exact List.all_eq_true.mp h d (by simp; omega)
  let scale := 2000 - (drop d m:ℝ)
  have scaleP : 0 < scale := sub_pos.mpr (by exact_mod_cast small)
  let fee := ((m:ℝ)-1)*slack d m
  have feeP : 0 ≤ fee := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast mpos)) (by positivity)
  let loss := fun x : Shape => scale * rate x - 1000*bill d x
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have mp : 0 < radius d := by unfold radius; positivity
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have sp : 0 < s := by linarith only [tu,law]
  have tp : 0 < t := by linarith only [tl]
  have charge (size : ℕ) (cmp : drop d m ≤ drop d size) (x : Shape) (r h : ℕ) (ax : 0 < A x) (bx : 0 < B x)
      (ok : test d size r h x = true) : (r:ℝ)-h < loss x := by
    let n := 1000*num d x+r*base d-h*base d
    change (decide (0 < n) && decide (n^116 < den d size^116 * A x^17 * B x^24) &&
      decide (n^164 < den d size^164 * A x^24 * B x^34)) = true at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr ok.1.1
    have ap : 0 < (A x:ℝ) := Nat.cast_pos.mpr ax
    have bp : 0 < (B x:ℝ) := Nat.cast_pos.mpr bx
    have kp : 0 < (base d:ℝ) := Nat.cast_pos.mpr (by unfold base; positivity)
    have denp : 0 < (den d size:ℝ) := by
      have u : drop d size < 2000 := by unfold drop; split_ifs <;> decide
      exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.sub_pos_iff_lt.mpr u) (Nat.cast_pos.mp kp))
    have denle : (den d size:ℝ) ≤ scale*base d := by
      have eq : (den d m:ℝ) = scale*base d := by
        rw [den,Nat.cast_mul,Nat.cast_sub small.le,Nat.cast_ofNat]
      rw [← eq]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left cmp 2000))
    have hi : bill d x ≤ (num d x:ℝ)/base d := by
      have first := mul_le_mul_of_nonneg_right (show s ≤ 29/99 by linarith only [tl,law])
        (Nat.cast_nonneg (α := ℝ) (S x))
      have second := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (α := ℝ) (U x))) mp.le
      refine (add_le_add first second).trans_eq ?_
      unfold num base radius
      push_cast
      field_simp
      ring
    have high : (n:ℝ)/den d size < rate x := by
      apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
      rw [Real.log_exp,Real.log_div np.ne' denp.ne',price]
      have ct (i j k : ℕ) (h : n ^ i < den d size ^ i * A x ^ j * B x ^ k) :
          i * (log n - log (den d size)) < j * log (A x) + k * log (B x) := by
        have v := Real.log_lt_log (pow_pos np i)
          (show (n:ℝ)^i < (den d size:ℝ)^i * A x^j * B x^k by exact_mod_cast h)
        rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
          Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at v
        linarith only [v]
      have i := ct 116 17 24 ok.1.2
      have j := ct 164 24 34 ok.2
      norm_num only [Nat.cast_ofNat] at i j
      unfold s
      rcases le_total (log (A x)) (2*log (B x)) with h|h
      · linarith only [i,mul_le_mul_of_nonneg_right (show 12/29 ≤ t by linarith only [tl])
          (sub_nonneg.mpr h)]
      linarith only [j,mul_le_mul_of_nonneg_right (show t ≤ 17/41 by linarith only [tu])
        (sub_nonneg.mpr h)]
    have ne : h*base d ≤ 1000*num d x+r*base d := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp ok.1.1)
    have low := ((div_lt_iff₀ denp).mp high).trans_le (mul_le_mul_of_nonneg_left denle
      (show 0 ≤ rate x from (Real.exp_pos _).le))
    unfold n at low
    rw [Nat.cast_sub ne] at low
    push_cast at low
    unfold loss
    apply lt_of_mul_lt_mul_right _ kp.le
    linarith only [low,(le_div_iff₀ kp).mp hi]
  have proved (x : Shape) (ax : 0 < A x) (bx : 0 < B x) (k : corner d m x = true) :
      fee < loss x := by
    have h := charge m le_rfl _ _ _ ax bx k
    rw [Nat.cast_mul,Nat.cast_sub mpos,Nat.cast_one,Nat.cast_zero,sub_zero] at h
    exact h
  -- Convexity in a single log rank after dividing out its price.
  have segment (a b k u : ℝ) (ap : 0 ≤ a) (bp : 0 ≤ b)
      (l r x : ℝ) (lp : 0 < l) (lo : l ≤ x) (hi : x ≤ r)
      (e : a+b*l < scale*exp (u+k*log l)) (f : a+b*r < scale*exp (u+k*log r)) :
      a+b*x < scale*exp (u+k*log x) := by
    let g := fun z => a*exp (-k*z)+b*exp ((1-k)*z)
    have turn (y : ℝ) (py : 0 < y) :
        a+b*y < scale*exp (u+k*log y) ↔ g (log y) < scale*exp u := by
      rw [Real.exp_add,← mul_assoc,← div_lt_iff₀ (Real.exp_pos _)]
      have eq : g (log y) = (a+b*y)/exp (k*log y) := by
        unfold g
        rw [neg_mul,Real.exp_neg,sub_mul,one_mul,Real.exp_sub,Real.exp_log py]
        ring
      rw [eq]
    rw [turn x (lp.trans_le lo)]
    rw [turn l lp] at e
    rw [turn r (lp.trans_le (lo.trans hi))] at f
    have tangent (y z : ℝ) : exp z*(y-z+1) ≤ exp y := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,add_sub_cancel]
    let z := log x
    have bound (v : ℝ) : g z + (b*exp ((1-k)*z)*(1-k) - a*exp (-k*z)*k)*(v-z) ≤ g v := by
      unfold g
      linarith only [mul_le_mul_of_nonneg_left (tangent (-k*v) (-k*z)) ap,
        mul_le_mul_of_nonneg_left (tangent ((1-k)*v) ((1-k)*z)) bp]
    rcases le_total (b*exp ((1-k)*z)*(1-k)) (a*exp (-k*z)*k) with h|h
    · have p := Real.log_le_log lp lo
      change _ ≤ z at p
      exact (le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr h) (sub_nonpos.mpr p))) (bound (log l))).trans_lt e
    have p := Real.log_le_log (lp.trans_le lo) hi
    change z ≤ _ at p
    exact (le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr p))) (bound (log r))).trans_lt f
  have atAxis (l : ℕ) (p : ℕ → Bool) (ok : (List.range d).all p = true)
      (lp : 0 < l) (le : l ≤ d) : p (l-1) = true :=
    List.all_eq_true.mp ok _ (List.mem_range.mpr (by omega))
  let Interior (a b c e u v : ℕ) :=
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ a ≤ d ∧ b ≤ d ∧ c ≤ d ∧ e ≤ d ∧
    Bounds a b u ∧ Bounds c e u ∧ Bounds b c v ∧ Bounds e a v ∧
    2 ≤ u ∧ 2 ≤ v ∧ a ≤ u*v ∧ b ≤ u*v ∧ c ≤ u*v ∧ e ≤ u*v
  have sorted (a b c e u v : ℕ) (ok : Interior a b c e u v)
      (ab : a ≤ b) (ac : a ≤ c) (be : b ≤ e) :
      fee < loss (a,b,c,e,u,v) := by
    obtain ⟨pa,pb,pc,pe,da,db,dc,de,h,i,j,k,l,g,_,_,cc,ee⟩ := ok
    let P₀ := min (a*b) (c*e)
    let Q₀ := min (b*c) (e*a)
    have h1 : u ≤ P₀ := le_min h.2.2 i.2.2
    have h2 : v ≤ Q₀ := le_min j.2.2 k.2.2
    have cert4 := atAxis e _ (atAxis c _ (atAxis b _ (atAxis a _ allGrid pa da) pb db) pc dc) pe de
    simp only [Nat.sub_add_cancel pa,Nat.sub_add_cancel pb,Nat.sub_add_cancel pc,
      Nat.sub_add_cancel pe] at cert4
    change boundary d a b c e = true at cert4
    rw [boundary,ite_eq_left (show a ≤ b ∧ a ≤ c ∧ b ≤ e from ⟨ab,ac,be⟩)] at cert4
    obtain ⟨L,R,lp,rp,low,high,cert⟩ : ∃ L R, 0 < L ∧ 0 < R ∧ L ≤ u ∧ R ≤ v ∧ box d a b c e L R = true := by
      split at cert4
      · exact ⟨2,2,by decide,by decide,l,g,cert4⟩
      next neg =>
        obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp cert4
        by_cases le : 3 ≤ u
        · exact ⟨3,2,by decide,by decide,le,g,x⟩
        have le' : 3 ≤ v := by
          by_contra! no
          have : u=2 := by omega
          have : v=2 := by omega
          subst u v
          exact neg ⟨cc,ee⟩
        exact ⟨2,3,by decide,by decide,l,le',y⟩
    let A₀ := if a=1 then max L b else L
    let B₀ := if a=1 then max R e else R
    have at1 : a=1 → b ≤ u ∧ e ≤ v := by
      intro z
      exact ⟨by simpa only [z,one_mul] using h.2.1,by simpa only [z,one_mul] using k.1⟩
    have start : 0 < A₀ ∧ 0 < B₀ ∧ A₀ ≤ u ∧ B₀ ≤ v := by
      unfold A₀ B₀
      split
      · next z =>
          exact ⟨lp.trans_le (le_max_left _ _),rp.trans_le (le_max_left _ _),
            max_le low (at1 z).1,max_le high (at1 z).2⟩
      exact ⟨lp,rp,low,high⟩
    obtain ⟨ap,bp,au,bv⟩ := start
    dsimp only [box] at cert
    rw [ite_eq_left (show A₀ ≤ P₀ ∧ B₀ ≤ Q₀ from ⟨au.trans h1,bv.trans h2⟩)] at cert
    simp only [Bool.and_eq_true] at cert
    let W := fun r q : ℕ => fee < loss (a,b,c,e,r,q)
    have pass (r q : ℕ) (rp : 0 < r) (qp : 0 < q) (k : bulk d (a,b,c,e,r,q) = true) :
        W r q := by
      have z := charge 3 dropLe (a,b,c,e,r,q) (penalty d) 0 (by simp only [A]; positivity)
        (by simp only [B]; positivity) k
      rw [Nat.cast_zero,sub_zero] at z
      have f : fee ≤ (penalty d:ℝ) := by
        have c : (((m-1)*slack d m:ℕ):ℝ) ≤ penalty d := Nat.cast_le.mpr penLe
        rw [Nat.cast_mul,Nat.cast_sub mpos,Nat.cast_one] at c
        exact c
      exact lt_of_le_of_lt f z
    have form (r q : ℕ) (rp : 0 < r) (qp : 0 < q) :
        W r q ↔ fee + 1000*(s*↑(a+b+c+e:ℕ) + t*((r:ℝ)+q)/radius d) <
          scale*exp (s*log ((a*b*c*e:ℕ):ℝ)/2+t/2*(log r + log q)) := by
      simp only [W,loss,lt_sub_iff_add_lt,bill,rate,price,S,A,B,U,Nat.cast_add,Nat.cast_mul]
      rw [Real.log_mul (by positivity : (r:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0)]
      ring_nf
    have swap (r q : ℕ) : W r q ↔ W q r := by
      simp only [W,loss,bill,rate,price,S,A,B,U]
      rw [Nat.add_comm r q,Nat.mul_comm r q]
    have spread (q n x r : ℕ) (qp : 0 < q) (start : 0 < r) (low : r ≤ x) (high : x ≤ n)
        (b0 : W r q) (b1 : W n q) : W x q := by
      let C := fee + 1000*(s*↑(a+b+c+e:ℕ)+t*q/radius d)
      let E := s*log ((a*b*c*e:ℕ):ℝ)/2+t/2*log q
      have rep (i : ℕ) (ip : 0 < i) :
          W i q ↔ C+(1000*t/radius d)*i < scale*exp (E+t/2*log i) := by
        rw [form _ _ ip qp]
        unfold C E
        ring_nf
      have cp : 0 ≤ C := by unfold C; positivity
      rw [rep _ (by omega)]
      exact segment C _ (t/2) E cp (by positivity) _ _ _ (Nat.cast_pos.mpr start)
        (Nat.cast_le.mpr low) (Nat.cast_le.mpr high)
        ((rep _ start).mp b0) ((rep _ (by omega)).mp b1)
    have np : 0 < P₀ := (ap.trans_le au).trans_le h1
    have nq : 0 < Q₀ := (bp.trans_le bv).trans_le h2
    apply (swap u v).mpr
    exact spread u Q₀ v B₀ (ap.trans_le au) bp bv h2
      ((swap _ _).mpr (spread B₀ P₀ u A₀ bp ap au h1
        (pass _ _ ap bp cert.1.1.1) (pass _ _ np bp cert.1.1.2)))
      ((swap _ _).mpr (spread Q₀ P₀ u A₀ nq ap au h1
        (pass _ _ ap nq cert.1.2) (pass _ _ np nq cert.2)))
  have invariant (a b c e u v i j k l p q : ℕ)
      (sites : a*b*c*e = i*j*k*l) (sum : a+b+c+e = i+j+k+l)
      (bands : u*v=p*q) (add : u+v=p+q) :
      loss (a,b,c,e,u,v) = loss (i,j,k,l,p,q) := by
    simp only [loss,rate,price,bill,A,B,S,U,sites,sum,bands,add]
  have flip {a b u : ℕ} (h : Bounds a b u) : Bounds b a u :=
    ⟨h.2.1,h.1,(Nat.mul_comm a b) ▸ h.2.2⟩
  have ordered (a b c e u v : ℕ) (ok : Interior a b c e u v)
      (ac : a ≤ c) (be : b ≤ e) : fee < loss (a,b,c,e,u,v) := by
    rcases le_total a b with p|p
    · exact sorted _ _ _ _ _ _ ok p ac be
    obtain ⟨x,y,z,w,pa,pb,pc,pe,h,i,j,k,l,g,o,b₁,b₂,b₃⟩ := ok
    have f := sorted b a e c u v ⟨y,x,w,z,pb,pa,pe,pc,flip h,flip i,flip k,flip j,
      l,g,b₁,o,b₃,b₂⟩ p be ac
    rw [invariant a b c e u v b a e c u v (by ac_rfl) (by ac_rfl) rfl rfl]
    exact f
  have first (a b c e u v : ℕ) (ok : Interior a b c e u v)
      (ac : a ≤ c) : fee < loss (a,b,c,e,u,v) := by
    rcases le_total b e with p|p
    · exact ordered _ _ _ _ _ _ ok ac p
    obtain ⟨x,y,z,w,pa,pb,pc,pe,h,i,j,k,l,g,o,b₁,b₂,b₃⟩ := ok
    rw [Nat.mul_comm u v] at o b₁ b₂ b₃
    have f := ordered a e c b v u ⟨x,w,z,y,pa,pe,pc,pb,flip k,flip j,flip i,flip h,
      g,l,o,b₃,b₂,b₁⟩ ac p
    rw [invariant a b c e u v a e c b v u (by ac_rfl) (by ac_rfl) (Nat.mul_comm _ _) (Nat.add_comm _ _)]
    exact f
  have inside (a b c e u v : ℕ) (ok : Interior a b c e u v) : fee < loss (a,b,c,e,u,v) := by
    rcases le_total a c with p|p
    · exact first _ _ _ _ _ _ ok p
    obtain ⟨x,y,z,w,pa,pb,pc,pe,h,i,j,k,l,g,o,b₁,b₂,b₃⟩ := ok
    rw [Nat.mul_comm u v] at o b₁ b₂ b₃
    have f := first c b a e v u ⟨z,y,x,w,pc,pb,pa,pe,flip j,flip k,flip h,flip i,
      g,l,b₂,b₁,o,b₃⟩ p
    rw [invariant a b c e u v c b a e v u (by ac_rfl) (by ac_rfl) (Nat.mul_comm _ _) (Nat.add_comm _ _)]
    exact f
  have edge (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (il : i ≤ d) (jl : j ≤ d) :
      -(slack d m:ℝ) < loss (i,i,j,j,1,i*j) ∧
      (fee < loss (i,i,j,j,1,i*j) ∨
        (i,i,j,j,1,i*j) ∈ atoms d m ∧ (j,i,i,j,i*j,1) ∈ atoms d m) := by
    have e := atAxis i _ allLinks ip il
    have p := atAxis j _ e jp jl
    simp only [Nat.sub_add_cancel ip,Nat.sub_add_cancel jp,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at p
    have a : 0 < A (i,i,j,j,1,i*j) := by simp only [A]; positivity
    have b : 0 < B (i,i,j,j,1,i*j) := by simp only [B]; positivity
    refine ⟨?_,p.2.imp_left (proved _ a b)⟩
    simpa only [Nat.cast_zero,zero_sub] using charge m le_rfl _ _ _ a b p.1
  have row (x : Shape) (hx : Valid d x) :
      -(slack d m:ℝ) < loss x ∧ (fee < loss x ∨ x ∈ atoms d m) := by
    rcases x with ⟨a,b,c,e,u,v⟩
    obtain ⟨⟨pa,pb,pc,pe,da,db,dc,de,h,i,j,k,p,q⟩,ba,bb,bc,be⟩ := hx
    have up : 0 < u := Nat.pos_of_ne_zero fun z => by
      have t := h.1
      rw [z,mul_zero] at t
      exact pa.not_ge t
    have vp : 0 < v := Nat.pos_of_ne_zero fun z => by
      have t := j.1
      rw [z,mul_zero] at t
      exact pb.not_ge t
    have tie {a b : ℕ} (g : Bounds a b 1) : a=b := by
      obtain ⟨k,l,_⟩ := g
      rw [mul_one] at k l
      exact le_antisymm k l
    by_cases r : u=1
    · have eq := p r
      subst u
      have x := tie h
      have y := tie i
      subst b e v
      have t := edge a c pa pc da dc
      exact ⟨t.1,t.2.imp_right And.left⟩
    by_cases z : v=1
    · have eq := q z
      subst v
      have x := tie j
      have y := tie k
      subst c e u
      have t := edge b a pb pa db da
      rw [invariant a b b a (b*a) 1 b b a a 1 (b*a) (by ac_rfl) (by ac_rfl)
        (Nat.mul_comm _ _) (Nat.add_comm _ _)]
      exact ⟨t.1,t.2.imp_right And.right⟩
    have g := inside a b c e u v ⟨pa,pb,pc,pe,da,db,dc,de,h,i,j,k,
      by omega,by omega,ba,bb,bc,be⟩
    exact ⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt (feeP.trans_lt g),.inl g⟩
  let _ : NeZero m := ⟨mpos.ne'⟩
  have pos (X : Fin m → Shape) : 0 < total X :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have tangent (X : Fin m → Shape) (hx : ∀ j, Fits d (X j)) :
      total X * (spectral X-cap d+2) ≤ ∑ j, bill d (X j) := by
    let z := pack X
    let H := total X
    let M := radius d
    have hp : 0 < H := pos X
    have r : 0 < M := mp
    have px (i : Fin m) : 0 < (X i).1 ∧ 0 < (X i).2.1 ∧
        0 < (X i).2.2.1 ∧ 0 < (X i).2.2.2.1 ∧ 0 < (X i).2.2.2.2.1 ∧
        0 < (X i).2.2.2.2.2 := by
      specialize hx i
      generalize X i = x at hx ⊢
      rcases x with ⟨a,b,c,e,u,v⟩
      obtain ⟨pa,pb,pc,pe,_,_,_,_,h,_,j,_⟩ := hx
      have pu : 0 < u := Nat.pos_of_ne_zero fun z => by
        have w := h.1
        rw [z,mul_zero] at w
        exact pa.not_ge w
      have pv : 0 < v := Nat.pos_of_ne_zero fun z => by
        have w := j.1
        rw [z,mul_zero] at w
        exact pb.not_ge w
      exact ⟨pa,pb,pc,pe,pu,pv⟩
    have ok : 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧
        0 < z.2.2.2.2.1 ∧ 0 < z.2.2.2.2.2 :=
      ⟨Finset.sum_pos (fun i _ => (px i).1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.2) Finset.univ_nonempty⟩
    have sum : bill d z = ∑ j, bill d (X j) := by
      simp only [z,pack,bill,S,U,Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib,div_eq_mul_inv,
        ← Finset.mul_sum,← Finset.sum_mul]
    rw [← sum]
    change H*(price z-2*log H-2*t*log M+2) ≤ s*S z + t*U z/M
    have single (x : ℕ) (h : 0 < x) : H*(log x-log H+1) ≤ x := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos p hp)
      rw [Real.log_div p.ne' hp.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    have pair (x : ℕ) (h : 0 < x) : H*(log x-log H-log M+1) ≤ x/M := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos (div_pos p r) hp)
      rw [Real.log_div (div_pos p r).ne' hp.ne',Real.log_div p.ne' r.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    rcases z with ⟨a,b,c,e,u,v⟩
    obtain ⟨pa,pb,pc,pe,pu,pv⟩ := ok
    simp only [price,A,B,S,U,Nat.cast_mul,Nat.cast_add]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      mul_div_assoc,add_div]
    linarith only [mul_le_mul_of_nonneg_left (single _ pa) sp.le,
      mul_le_mul_of_nonneg_left (single _ pb) sp.le,mul_le_mul_of_nonneg_left (single _ pc) sp.le,
      mul_le_mul_of_nonneg_left (single _ pe) sp.le,mul_le_mul_of_nonneg_left (pair _ pu) tp.le,
      mul_le_mul_of_nonneg_left (pair _ pv) tp.le,
      congrArg (· * H) law,congrArg (· * (H*log H)) law]
  intro X good high i
  by_contra neg
  have special := ((row _ (good i)).2.resolve_right neg)
  have all (j : Fin m) : (if j=i then fee else -(slack d m:ℝ)) < loss (X j) := by
    split
    · next h => exact h.symm ▸ special
    exact (row _ (good j)).1
  have inequality : 0 < ∑ j, loss (X j) := by
    have add := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => all j)
    have zero : (∑ j : Fin m, if j=i then fee else -(slack d m:ℝ)) = 0 := by
      have eq (j : Fin m) : (if j=i then fee else -(slack d m:ℝ)) =
          (if j=i then fee+slack d m else 0)-slack d m := by split <;> ring
      simp only [eq,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,fee]
      ring
    exact zero ▸ add
  have hi := tangent X (fun j => (good j).1)
  simp only [loss,Finset.sum_sub_distrib,← Finset.mul_sum] at inequality
  change 0 < scale*total X-1000*∑ j, bill d (X j) at inequality
  unfold scale at inequality
  unfold floorScore at high
  linarith only [inequality,hi,mul_le_mul_of_nonneg_left high (pos X).le]

def tick (x : Shape) : ℕ :=
  let p := x.1*x.2.2.1
  if p=3 then 1732050 else
  if p=4 then 2000000 else
  if p=5 then 2236067 else
  if p=6 then 2449489 else
  if p=9 then 3000000 else
  if p=12 then 3464101 else
  if p=16 then 4000000 else
  if p=25 then 5000000 else
  if p=30 then 5477225 else
  if p=36 then 6_000_000 else
  0

def oneSide (d : ℕ) (x : Shape) : Bool :=
  x == (d,d,1,1,1,d) || x == (1,d,d,1,d,1) || x == (1,1,d,d,1,d) || x == (d,1,1,d,d,1)

abbrev Record := Shape × ℕ × ℕ × ℕ × ℕ

def entry (d : ℕ) (x : Shape) : Record :=
  (x,tick x,if x=P d then 1 else 0,if x=Q d then 1 else 0,if oneSide d x then 1 else 0)

def wins (d m : ℕ) (r : Record) : Bool :=
  let p := r.2.2.1
  let q := r.2.2.2.1
  let s := r.2.2.2.2
  if m=4 then decide (p=2 ∧ q=2 ∧ s=0)
  else if d=3 then decide (((p=1 ∧ q=2) ∨ (p=2 ∧ q=1)) ∧ s=0)
  else decide (p=1 ∧ q=1 ∧ s=1)

def required (d m : ℕ) : ℕ := if m=4 ∨ d=3 then 0 else 1

def targetA (d m : ℕ) : ℕ := if m=4 ∨ d=3 then (m*d)^4 else (3*d)^2*(2*d+1)^2

def targetB (d m : ℕ) : ℕ :=
  if m=4 then (2*(d^2+1))^2 else if d=3 then (2*d^2+1)*(d^2+2)
  else (d^2+2)*(d^2+1+d)

def upper (d m : ℕ) : ℕ :=
  if m=4 then 24000000 else if d=3 then 9000000 else if d=4 then 10000000
  else if d=5 then 12236068 else 14449490

noncomputable def targetH (d m : ℕ) : ℝ :=
  ((m:ℝ)-required d m)*d + required d m * √(d:ℝ)

noncomputable def best (d m : ℕ) : ℝ :=
  s*log (targetA d m) + t*log (targetB d m)-2*log (targetH d m)

def check (d m : ℕ) (r : Record) : Bool :=
  let a := A r.1
  let b := B r.1
  let h := r.2.1
  let c := targetA d m
  let e := targetB d m
  let k := upper d m
  if wins d m r then decide (a=c ∧ b=e) else
    decide (a^17*b^24*k^116 < c^17*e^24*h^116) &&
    decide (a^24*b^34*k^164 < c^24*e^34*h^164)

def tails (f : Shape → List Shape → Bool) : List Shape → Bool
  | [] => true
  | x::xs => f x (x::xs) && tails f xs

def scan (d m : ℕ) : ℕ → Record → List Shape → Bool
  | 0, r, _ => check d m r
  | n+1, r, l => tails (fun x t => scan d m n (r+entry d x) t) l

def witness (d m : ℕ) (i : Fin m) : Shape :=
  if i.val=0 then P d else if i.val=1 then Q d else
  if m=4 then (if i.val=2 then P d else Q d) else
  if d=3 then P d else (d,d,1,1,1,d)

def boundCheck (d m : ℕ) : Bool :=
  let a := (d^2+1)^2
  let h := (2000+drop d m)*1000000
  let c := targetA d m
  let e := targetB d m * (2*d)^2
  let k := 2000*upper d m
  decide (1^17*a^24*(k^2)^58 ≤ c^17*e^24*(h^2)^58) &&
  decide (1^41*a^58*(k^2)^140 ≤ c^41*e^58*(h^2)^140)

def flag (d : ℕ) (x : Shape) : Bool :=
  let r := entry d x
  let p := r.2.2.1+r.2.2.2.1
  let q := r.2.2.2.2
  decide (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2.1) &&
  decide (0 < x.2.2.2.2.1 ∧ 0 < x.2.2.2.2.2) &&
  decide (A x=(B x)^2 ∧ 0 < tick x ∧ tick x^2 ≤ 1000000^2*B x) &&
  decide ((p=1 ∧ q=0 ∧ B x=d^2) ∨ (p=0 ∧ q=1 ∧ B x=d) ∨ (p=0 ∧ q=0))

/-- The recursive scan covers every multiset of surviving rows of the required size. -/
theorem finite_scan (d m : ℕ) (ok : (d,m) ∈ cases) :
    ∀ X : Fin m → Shape, (∀ i, X i ∈ atoms d m) →
      check d m (∑ i, entry d (X i)) = true := by
  have scanned (n : ℕ) (L rows : List Shape) (x : Record) (count : rows.length = n)
      (sub : rows ⊆ L) (h : scan d m n x L = true) :
      check d m (x+(rows.map (entry d)).sum) = true := by
    induction n generalizing rows L x with
    | zero =>
      have e := List.eq_nil_of_length_eq_zero count
      simpa only [e,List.map_nil,List.sum_nil,add_zero] using (show check d m x = true from h)
    | succ n ih =>
      induction L with
      | nil =>
        cases rows with
        | nil => simp at count
        | cons a l => exact (List.not_mem_nil (sub List.mem_cons_self)).elim
      | cons a l alt =>
        change (scan d m n (x+entry d a) (a::l) && scan d m (n+1) x l) = true at h
        obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp h
        by_cases found : a ∈ rows
        · have p := List.perm_cons_erase found
          have len := p.length_eq
          rw [count,List.length_cons] at len
          have g := ih (a::l) (rows.erase a) (x+entry d a)
            (Nat.succ.inj len.symm) (List.Subset.trans List.erase_subset sub) yes
          rw [(p.map (entry d)).sum_eq,List.map_cons,List.sum_cons,← add_assoc]
          exact g
        refine alt ?_ no
        intro a' ha
        exact (List.mem_cons.mp (sub ha)).resolve_left (fun e => found (e ▸ ha))
  have table (X : Fin m → Shape) (okX : ∀ i, X i ∈ atoms d m) :
      check d m (∑ i, entry d (X i)) = true := by
    have c : cases.all (fun p => scan p.1 p.2 p.2 0 (atoms p.1 p.2)) = true := by decide
    have h := List.all_eq_true.mp c (d,m) ok
    have s : List.ofFn X ⊆ atoms d m := by
      intro a p
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp p
      exact okX i
    have e := scanned m (atoms d m) (List.ofFn X) 0 List.length_ofFn s h
    simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,zero_add] using e
  exact table

theorem small_spectral_winners (d m : ℕ) (ok : (d,m) ∈ cases) :
    (∀ i : Fin m, Valid d (witness d m i)) ∧ spectral (witness d m) = best d m ∧
    floorScore d m ≤ best d m ∧
    (∀ X : Fin m → Shape, (∀ i, X i ∈ atoms d m) →
      if wins d m (∑ i, entry d (X i)) then spectral X = best d m else spectral X < best d m) := by
  have data : (d=3 ∧ m=3) ∨ (d=4 ∧ m=3) ∨ (d=5 ∧ m=3) ∨ (d=6 ∧ m=3) ∨ (d=6 ∧ m=4) := by
    simpa [cases] using ok
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pd : 0 < d := Nat.cast_pos.mp dp
  have cm : 0 < m := by omega
  let _ : NeZero m := ⟨cm.ne'⟩
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have ta : 0 < (targetA d m:ℝ) := by unfold targetA; split <;> positivity
  have tb : 0 < (targetB d m:ℝ) := by unfold targetB; split_ifs <;> positivity
  have mp : (required d m:ℝ) < m := by
    exact_mod_cast (show required d m < m by unfold required; split <;> omega)
  have th : 0 < targetH d m := by
    have h := sub_pos.mpr mp
    unfold targetH
    positivity
  have ceil : 1000000 * targetH d m ≤ upper d m := by
    have h4 : √(4:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have h5 : √(5:ℝ) ≤ 2236068/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
    have h6 : √(6:ℝ) ≤ 2449490/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
    rcases data with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [upper,targetH,required] <;> linarith only [h4,h5,h6]
  have up : 0 < (upper d m:ℝ) := lt_of_lt_of_le (by positivity) ceil
  let bill := fun a b h : ℕ => s*log a+t*log b-2*log h
  have lowerCost (a b h c e k : ℕ) (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ)) (hp : 0 < (h:ℝ))
      (cp : 0 < (c:ℝ)) (ep : 0 < (e:ℝ)) (kp : 0 < (k:ℝ))
      (p : a^17*b^24*k^116 < c^17*e^24*h^116)
      (q : a^24*b^34*k^164 < c^24*e^34*h^164) : bill a b h < bill c e k := by
    have cmp (i j n : ℕ) (z : a^i*b^j*k^n < c^i*e^j*h^n) :
        i*log a+j*log b+n*log k < i*log c+j*log e+n*log h := by
      have w := Real.log_lt_log (by positivity)
        (show (a:ℝ)^i*b^j*k^n < (c:ℝ)^i*e^j*h^n by exact_mod_cast z)
      repeat' rw [Real.log_mul (by positivity) (by positivity)] at w
      simpa only [Real.log_pow] using w
    have i := cmp _ _ _ p
    have j := cmp _ _ _ q
    norm_num only [Nat.cast_ofNat] at i j
    unfold bill s
    rcases le_total (log a+2*log e) (log c+2*log b) with r|r
    · linarith only [j,mul_le_mul_of_nonneg_right (show t ≤ 17/41 by linarith only [tu])
        (sub_nonneg.mpr r)]
    linarith only [i,mul_le_mul_of_nonneg_right (show 12/29 ≤ t by linarith only [tl])
      (sub_nonneg.mpr r)]
  have below (a b h c e k : ℕ) (ap : 0 < (a:ℝ)) (bp : 0 < (b:ℝ)) (hp : 0 < (h:ℝ))
      (cp : 0 < (c:ℝ)) (ep : 0 < (e:ℝ)) (kp : 0 < (k:ℝ))
      (p : a^17*b^24*(k^2)^58 ≤ c^17*e^24*(h^2)^58)
      (q : a^41*b^58*(k^2)^140 ≤ c^41*e^58*(h^2)^140) : bill a b h ≤ bill c e k := by
    have cmp (i j n : ℕ) (z : a^i*b^j*(k^2)^n ≤ c^i*e^j*(h^2)^n) :
        i*log a+j*log b+n*(2*log k) ≤ i*log c+j*log e+n*(2*log h) := by
      have w := Real.log_le_log (by positivity)
        (show (a:ℝ)^i*b^j*(k^2)^n ≤ (c:ℝ)^i*e^j*(h^2)^n by exact_mod_cast z)
      repeat' rw [Real.log_mul (by positivity) (by positivity)] at w
      simpa only [Real.log_pow,Nat.cast_ofNat] using w
    have i := cmp _ _ _ p
    have j := cmp _ _ _ q
    norm_num only [Nat.cast_ofNat] at i j
    unfold bill s
    rcases le_total (log a+2*log e) (log c+2*log b) with r|r
    · linarith only [j,mul_le_mul_of_nonneg_right tu (sub_nonneg.mpr r)]
    linarith only [i,mul_le_mul_of_nonneg_right (show 12/29 ≤ t by linarith only [tl]) (sub_nonneg.mpr r)]
  have reach : floorScore d m ≤ best d m := by
    have all : cases.all (fun z => boundCheck z.1 z.2) = true := by decide
    have h := List.all_eq_true.mp all (d,m) ok
    simp only [boundCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have y : 0 < targetB d m := Nat.cast_pos.mp tb
    have z : 0 < upper d m := Nat.cast_pos.mp up
    have le := below 1 ((d^2+1)^2) ((2000+drop d m)*1000000)
      (targetA d m) (targetB d m*(2*d)^2) (2000*upper d m)
      (by norm_num) (by positivity) (by positivity) ta (by positivity) (by positivity) h.1 h.2
    unfold bill at le
    push_cast at le
    rw [Real.log_one,Real.log_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by norm_num : (2000:ℝ) ≠ 0) up.ne'] at le
    have e := Real.log_le_sub_one_of_pos (show 0 < (2000+(drop d m:ℝ))/2000 by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at e
    have p := Real.log_le_log (by positivity) ceil
    rw [Real.log_mul (by positivity) th.ne'] at p
    unfold floorScore cap radius best
    rw [Real.log_div (by positivity) (by positivity)]
    norm_num only [Nat.cast_ofNat] at le
    linarith only [p,le,e]
  have table := finite_scan d m ok
  have checked : cases.all (fun z => (atoms z.1 z.2).all (flag z.1)) = true := by decide
  have atom (x : Shape) (p : x ∈ atoms d m) : flag d x = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked (d,m) ok) x p
  have result (X : Fin m → Shape) (hx : ∀ i, X i ∈ atoms d m) :
      if wins d m (∑ j, entry d (X j)) then spectral X = best d m else spectral X < best d m := by
    let R := ∑ i, entry d (X i)
    let u := fun i => (entry d (X i)).2.2.1+(entry d (X i)).2.2.2.1
    let v := fun i => (entry d (X i)).2.2.2.2
    let z := pack X
    have stk : R.1 = z := by
      rw [Prod.fst_sum]
      change (∑ i, X i) = z
      ext <;> simp only [z,pack,Prod.fst_sum,Prod.snd_sum]
    have status (i : Fin m) := atom _ (hx i)
    simp only [flag,Bool.and_eq_true,decide_eq_true_eq] at status
    have sites (i) := (status i).1.1.1
    have bands (i) := (status i).1.1.2
    have az : 0 < (A z:ℝ) := Nat.cast_pos.mpr (mul_pos (mul_pos (mul_pos
      (Finset.sum_pos (fun i _ => (sites i).1) Finset.univ_nonempty)
      (Finset.sum_pos (fun i _ => (sites i).2.1) Finset.univ_nonempty))
      (Finset.sum_pos (fun i _ => (sites i).2.2.1) Finset.univ_nonempty))
      (Finset.sum_pos (fun i _ => (sites i).2.2.2) Finset.univ_nonempty))
    have bz : 0 < (B z:ℝ) := Nat.cast_pos.mpr (mul_pos
      (Finset.sum_pos (fun i _ => (bands i).1) Finset.univ_nonempty)
      (Finset.sum_pos (fun i _ => (bands i).2) Finset.univ_nonempty))
    have bp (i) : 0 < (B (X i):ℝ) := Nat.cast_pos.mpr (mul_pos (bands i).1 (bands i).2)
    have cost (i) : rate (X i) = √(B (X i):ℝ) := by
      rw [rate,Real.exp_half,price,(status i).1.2.1,Nat.cast_pow,Real.log_pow]
      push_cast
      rw [show s*(2*log (B (X i)))+t*log (B (X i))=log (B (X i)) by
        linarith only [congrArg (· * log (B (X i):ℝ)) law],Real.exp_log (bp i)]
    have counted : R.2.1 = ∑ i, tick (X i) := by simp only [R,Prod.fst_sum,Prod.snd_sum,entry]
    have rp : 0 < (R.2.1:ℝ) := Nat.cast_pos.mpr (counted.symm ▸ Finset.sum_pos
      (fun i _ => (status i).1.2.2.1) Finset.univ_nonempty)
    have size : (R.2.1:ℝ) ≤ 1000000*total X := by
      rw [counted,Nat.cast_sum,total,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [cost]
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
      rw [mul_pow,Real.sq_sqrt (bp i).le]
      exact_mod_cast (status i).1.2.2.2
    have checked : check d m R = true := table X hx
    change (if wins d m R then spectral X = best d m else spectral X < best d m)
    split
    · next win =>
        have pattern : R.2.2.1+R.2.2.2.1+R.2.2.2.2=m ∧ R.2.2.2.2=required d m := by
          simp only [wins] at win
          unfold required
          split_ifs at win ⊢ <;> simp only [decide_eq_true_eq] at win <;> omega
        have count : (∑ i, (u i + v i)) = ∑ _ : Fin m, 1 := by
          simp only [R,Prod.fst_sum,Prod.snd_sum,u,v,Finset.sum_add_distrib,Finset.sum_const,
            Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at pattern ⊢
          exact pattern.1
        have cnt (i) : u i+v i ≤ 1 := by
          have f := (status i).2
          change (u i=1 ∧ v i=0 ∧ B (X i)=d^2) ∨ (u i=0 ∧ v i=1 ∧ B (X i)=d) ∨
            (u i=0 ∧ v i=0) at f
          omega
        have correct (i : Fin m) : rate (X i) = (1-(v i:ℝ))*d+v i*√(d:ℝ) := by
          have sum := (Finset.sum_eq_sum_iff_of_le (fun j _ => cnt j)).mp count i (Finset.mem_univ _)
          have f := (status i).2
          change (u i=1 ∧ v i=0 ∧ B (X i)=d^2) ∨ (u i=0 ∧ v i=1 ∧ B (X i)=d) ∨
            (u i=0 ∧ v i=0) at f
          rw [cost]
          rcases f with ⟨_,p,q⟩|⟨_,p,q⟩|⟨p,q⟩
          · simp [p,q,Real.sqrt_sq (Nat.cast_nonneg d)]
          · simp [p,q]
          omega
        have h : total X = targetH d m := by
          have j : ∑ i, v i = required d m := by
            simpa only [v,R,Prod.snd_sum] using pattern.2
          have cast : (∑ i, (v i:ℝ)) = required d m := by rw [← Nat.cast_sum,j]
          simp only [total,correct,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
            Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,cast,targetH]
        have eq := checked
        simp only [check,win,ite_true,decide_eq_true_eq,stk] at eq
        change s*log (A z)+t*log (B z)-2*log (total X) = best d m
        rw [eq.1,eq.2,h,best]
    next lose =>
      simp only [check,ite_eq_right lose,Bool.and_eq_true,
        decide_eq_true_eq,stk] at checked
      have hi := lowerCost (A z) (B z) R.2.1 (targetA d m) (targetB d m) (upper d m)
        az bz rp ta tb up checked.1 checked.2
      have l := Real.log_le_log rp size
      have r := Real.log_le_log (by positivity) ceil
      rw [Real.log_mul (by positivity) (by exact ((show 0 < total X from
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)).ne')] at l
      rw [Real.log_mul (by positivity) th.ne'] at r
      unfold bill at hi
      change s*log (A z)+t*log (B z)-2*log (total X) < best d m
      unfold best
      linarith only [l,r,hi]
  have exemplar : (∀ i : Fin m, Valid d (witness d m i) ∧ witness d m i ∈ atoms d m) ∧
      wins d m (∑ i, entry d (witness d m i)) = true := by
    unfold Valid
    rcases data with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have e := result (witness d m) (fun i => (exemplar.1 i).2)
  rw [ite_eq_left exemplar.2] at e
  exact ⟨fun i => (exemplar.1 i).1,e,reach,result⟩

/-- Combining the screen and the finite comparisons removes the restriction to atoms. -/
theorem small_spectral_maximum (d m : ℕ) (ok : (d,m) ∈ cases) :
    IsGreatest {u : ℝ | ∃ X : Fin m → Shape, (∀ j, Valid d (X j)) ∧ spectral X = u}
      (best d m) := by
  obtain ⟨hw, eq, floor, top⟩ := small_spectral_winners d m ok
  refine ⟨⟨witness d m, hw, eq⟩, ?_⟩
  rintro _ ⟨X, valid, rfl⟩
  rcases le_total (spectral X) (floorScore d m) with h|h
  · exact h.trans floor
  have result := top X (small_spectral_screen d m ok X valid h)
  split at result
  · exact result.le
  exact result.le

end Finite

end Small

end SquareCutRank
