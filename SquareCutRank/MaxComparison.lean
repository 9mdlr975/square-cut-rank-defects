import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import SquareCutRank.Defs

/-!
# Finite reduction and the maximum
The finite menu supplies a common price. Two explicit families attain the competing
values. The remaining price sections are bounded using rational certificates.
-/

namespace SquareCutRank

open Real Set

namespace Comparison

/-! ## Reduction to a finite menu -/

def Corner (L : ℝ) (x : CutProfile) : Prop :=
  Admissible L x ∧
  (x 0 = 0 ∨ x 0 = L) ∧ (x 1 = 0 ∨ x 1 = L) ∧
  (x 2 = 0 ∨ x 2 = L) ∧ (x 3 = 0 ∨ x 3 = L) ∧
  (x 4 = 0 ∨ x 4 = L ∨ x 4 = 2*L) ∧ (x 5 = 0 ∨ x 5 = L ∨ x 5 = 2*L) ∧
  (x 0 = L → x 1 = L → x 2 = L → x 3 = L →
    (x 4 = 0 ∨ x 4 = 2*L) ∧ (x 5 = 0 ∨ x 5 = 2*L))

noncomputable def mirror (x : CutProfile) : CutProfile := ![x 1,x 0,x 3,x 2,x 4,x 5]

noncomputable def reflect (x : CutProfile) : CutProfile := ![x 3,x 2,x 1,x 0,x 4,x 5]

noncomputable def blend (x y : CutProfile) (a : ℝ) : CutProfile := fun i => (1-a)*x i+a*y i

noncomputable def slice (wts : CutProfile) (x y : CutProfile) (c : ℝ) := blend x y ((c-cutPrice wts x)/(cutPrice wts y-cutPrice wts x))

def Menu (wts : CutProfile) (L : ℝ) (m : ℕ) : Set (Fin m → CutProfile) :=
  {Y | ∃ z : CutProfile, Corner L z ∧ ∀ j, ∃ a b, Corner L a ∧ Corner L b ∧
    cutPrice wts a ≤ cutPrice wts z ∧ cutPrice wts z ≤ cutPrice wts b ∧ Y j = slice wts a b (cutPrice wts z)}

noncomputable def weightedSpectralDefect (wts : CutProfile) (M : ℝ) {m : ℕ} (X : Fin m → CutProfile) :=
  cutPrice wts (stack X) - M*log (∑ j, exp (cutPrice wts (X j)/M))

def Spine (wts : CutProfile) (L : ℝ) (m : ℕ) : Set (Fin m → CutProfile) :=
  {Y | (∃ j, Corner L (Y j)) ∧ ∀ j, ∃ a b, Corner L a ∧ Corner L b ∧
    cutPrice wts a ≤ cutPrice wts (Y j) ∧ cutPrice wts (Y j) ≤ cutPrice wts b ∧ Y j = slice wts a b (cutPrice wts (Y j))}

theorem finite_max_principle (wts : CutProfile) (price : ∀ i, 0 ≤ wts i) (M : ℝ) (hM : 0 < M)
    (L : ℝ) (hL : 0 < L) (m : ℕ) [NeZero m] :
    (∀ x w : CutProfile, Admissible L x → ∃ v, Corner L v ∧ dot w x ≤ dot w v) ∧
    (Menu wts L m).Finite ∧
    (∀ Y ∈ Menu wts L m, ∀ i, Admissible L (Y i)) ∧
    (∀ X : Fin m → CutProfile, (∀ i, Admissible L (X i)) →
      ∃ Y ∈ Menu wts L m, directSumGap wts X ≤ directSumGap wts Y) ∧
    (∀ Y ∈ Spine wts L m, ∀ i, Admissible L (Y i)) ∧
    (∀ X : Fin m → CutProfile, (∀ i, Admissible L (X i)) →
      ∃ Y ∈ Spine wts L m, weightedSpectralDefect wts M X ≤ weightedSpectralDefect wts M Y) := by
  classical
  have finite : {x | Corner L x}.Finite := by
    let grid := ({0,L,2*L} : Set ℝ)
    have fg : grid.Finite := by unfold grid; exact (finite_singleton _).insert _ |>.insert _
    refine (Set.Finite.pi' (fun _ : Fin 6 => fg)).subset ?_
    intro x hx i
    obtain ⟨_,a,b,c,d,u,v,_⟩ := hx
    have bin {z : ℝ} (h : z = 0 ∨ z = L) : z ∈ grid := by simp [grid,h.imp_right Or.inl]
    have tri {z : ℝ} (h : z = 0 ∨ z = L ∨ z = 2*L) : z ∈ grid := by simpa [grid] using h
    fin_cases i
    · exact bin a
    · exact bin b
    · exact bin c
    · exact bin d
    · exact tri u
    · exact tri v
  have zero : Corner L ![0,0,0,0,0,0] := by
    simp [Corner, Admissible, Sites, Face, hL.le, hL.ne]
  have north (x w : CutProfile) (hx : Admissible L x)
      (hor : x 2+x 3 ≤ x 0+x 1) (ver : x 1+x 2 ≤ x 0+x 3)
      (B : ℝ) (bound : ∀ z, Corner L z → dot w z ≤ L*B) : dot w x ≤ L*B := by
    have b0 : 0 ≤ B := by
      have z := bound _ zero
      simp [dot] at z
      exact nonneg_of_mul_nonneg_right z hL
    have e : w 0+w 1+w 5 ≤ B := by
      have h := bound ![L,L,0,0,0,L] (by
        simp [Corner,Admissible,Sites,Face,hL.le,hL.ne,abs_of_pos hL])
      simp [dot] at h
      apply le_of_mul_le_mul_left _ hL
      linarith only [h]
    have h : w 0+w 3+w 4 ≤ B := by
      have z := bound ![L,0,0,L,L,0] (by
        simp [Corner,Admissible,Sites,Face,hL.le,hL.ne,abs_of_pos hL])
      simp [dot] at z
      apply le_of_mul_le_mul_left _ hL
      linarith only [z]
    have g : w 0+w 2+w 4+w 5 ≤ B := by
      have z := bound ![L,0,L,0,L,L] (by
        simp [Corner,Admissible,Sites,Face,hL.le,hL.ne,abs_of_pos hL])
      simp [dot] at z
      apply le_of_mul_le_mul_left _ hL
      linarith only [z]
    have j : w 1+w 3+w 4+w 5 ≤ B := by
      have z := bound ![0,L,0,L,L,L] (by
        simp [Corner,Admissible,Sites,Face,hL.le,hL.ne,abs_of_pos hL])
      simp [dot] at z
      apply le_of_mul_le_mul_left _ hL
      linarith only [z]
    have tri : w 0+w 1+w 3+w 4+w 5 ≤ B := by
      have z := bound ![L,L,0,L,L,L] (by
        simp [Corner,Admissible,Sites,Face,hL.le,hL.ne,abs_of_pos hL])
      simp [dot] at z
      apply le_of_mul_le_mul_left _ hL
      linarith only [z]
    have high : w 0+w 1+w 2+w 3+2*max 0 (w 4)+2*max 0 (w 5) ≤ B := by
      have endpoint (u : ℝ) : ∃ r, (r = 0 ∨ r = 2*L) ∧ u*r = 2*L*max 0 u := by
        rcases le_total u 0 with n|n
        · exact ⟨0,.inl rfl,by rw [max_eq_left n,mul_zero,mul_zero]⟩
        · exact ⟨2*L,.inr rfl,by rw [max_eq_right n,mul_comm]⟩
      obtain ⟨u,hu,eu⟩ := endpoint (w 4)
      obtain ⟨v,hv,ev⟩ := endpoint (w 5)
      have z := bound ![L,L,L,L,u,v] (by
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
          simp [Corner,Admissible,Sites,Face,hL.le,two_mul])
      simp [dot] at z
      apply le_of_mul_le_mul_left _ hL
      linarith only [z,eu,ev]
    have charge (k u l z : ℝ) (lo : l ≤ u) (hi : u ≤ l+2*z) :
        k*u ≤ k*l+2*max 0 k*z := by
      rcases le_total k 0 with n|n
      · rw [max_eq_left n]; linarith only [mul_le_mul_of_nonpos_left lo n]
      · rw [max_eq_right n]; linarith only [mul_le_mul_of_nonneg_left hi n]
    obtain ⟨⟨a,b,c,d⟩,i,k,l,m⟩ := hx
    let E := (x 0+x 1-x 2-x 3)/2
    let H := (x 0+x 3-x 1-x 2)/2
    have ep : 0 ≤ E := by unfold E; linarith only [hor]
    have hp : 0 ≤ H := by unfold H; linarith only [ver]
    -- The three residual edges form a star or a triangle. In the triangle,
    -- convert their common minimum to twice the three-terminal profile.
    rcases le_total (x 1+x 3) (x 0+x 2) with order|order
    · let G := (x 0+x 2-x 1-x 3)/2
      let w0 := (x 1+x 2+x 3-x 0)/2
      have gp : 0 ≤ G := by unfold G; linarith only [order]
      have wp : 0 ≤ w0 := by unfold w0; linarith only [(abs_le.mp i.1).2,k.2]
      have cu := charge (w 4) (x 4) (x 0-x 1) w0 (abs_le.mp i.1).2 (by unfold w0; linarith only [k.2])
      have cv := charge (w 5) (x 5) (x 0-x 3) w0 (by linarith only [(abs_le.mp m.1).1])
        (by unfold w0; linarith only [l.2])
      have P := mul_le_mul_of_nonneg_right high wp
      have Q := mul_le_mul_of_nonneg_right e ep
      have U := mul_le_mul_of_nonneg_right h hp
      have V := mul_le_mul_of_nonneg_right g gp
      unfold w0 at P cu cv
      unfold E at Q
      unfold H at U
      unfold G at V
      unfold dot
      linarith only [cu,cv,P,Q,U,V,mul_le_mul_of_nonneg_right a.2 b0]
    · let G := (x 1+x 3-x 0-x 2)/2
      have gp : 0 ≤ G := by unfold G; linarith only [order]
      let r := min E (min H G)
      have rp : 0 ≤ r := le_min ep (le_min hp gp)
      have cap : x 2+E+H+G-r ≤ L := by
        unfold r E H G
        rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_min_iff,le_min_iff]
        exact ⟨by linarith only [d.2],by linarith only [b.2],by linarith only [a.2]⟩
      have cu := charge (w 4) (x 4) (x 3-x 2) (x 2) (by linarith only [(abs_le.mp k.1).1])
        (by linarith only [k.2])
      have cv := charge (w 5) (x 5) (x 1-x 2) (x 2) (abs_le.mp l.1).2 (by linarith only [l.2])
      have P := mul_le_mul_of_nonneg_right high c.1
      have Q := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (show r ≤ E from min_le_left _ _))
      have U := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr
        (show r ≤ H from (min_le_right _ _).trans (min_le_left _ _)))
      have V := mul_le_mul_of_nonneg_right j (sub_nonneg.mpr
        (show r ≤ G from (min_le_right _ _).trans (min_le_right _ _)))
      have top := mul_le_mul_of_nonneg_right cap b0
      unfold E H G at top
      unfold E at Q
      unfold H at U
      unfold G at V
      unfold dot
      linarith only [cu,cv,P,Q,U,V,mul_le_mul_of_nonneg_right tri rp,top]
  have flip {a b u : ℝ} (f : Face a b u) : Face b a u := by
    rw [Face,abs_sub_comm,add_comm]; exact f
  have mir {x : CutProfile} (hx : Admissible L x) : Admissible L (mirror x) := by
    obtain ⟨⟨a,b,c,d⟩,i,j,k,l⟩ := hx
    exact ⟨⟨b,a,d,c⟩,flip i,flip j,flip l,flip k⟩
  have refl {x : CutProfile} (hx : Admissible L x) : Admissible L (reflect x) := by
    obtain ⟨⟨a,b,c,d⟩,i,j,k,l⟩ := hx
    exact ⟨⟨d,c,b,a⟩,flip j,flip i,flip k,flip l⟩
  have mirV {x : CutProfile} (hx : Corner L x) : Corner L (mirror x) := by
    obtain ⟨ok,a,b,c,d,u,v,h⟩ := hx
    exact ⟨mir ok,b,a,d,c,u,v,fun q p s r => h p q r s⟩
  have reflV {x : CutProfile} (hx : Corner L x) : Corner L (reflect x) := by
    obtain ⟨ok,a,b,c,d,u,v,h⟩ := hx
    exact ⟨refl ok,d,c,b,a,u,v,fun s r q p => h p q r s⟩
  have mval (x w : CutProfile) : dot (mirror w) x = dot w (mirror x) := by
    simp [dot,mirror]
    ring
  have rval (x w : CutProfile) : dot (reflect w) x = dot w (reflect x) := by
    simp [dot,reflect]
    ring
  have half (x w : CutProfile) (hx : Admissible L x)
      (hor : x 2+x 3 ≤ x 0+x 1)
      (B : ℝ) (bound : ∀ z, Corner L z → dot w z ≤ L*B) : dot w x ≤ L*B := by
    rcases le_total (x 1+x 2) (x 0+x 3) with e|e
    · exact north _ _ hx hor e B bound
    have h := north (mirror x) (mirror w) (mir hx)
      (show x 3+x 2 ≤ x 1+x 0 by linarith only [hor]) e B
      (fun z hz => (mval _ w).le.trans (bound _ (mirV hz)))
    rw [mval,show mirror (mirror x) = x by funext i; fin_cases i <;> rfl] at h
    exact h
  have support (x w : CutProfile) (hx : Admissible L x) : ∃ v, Corner L v ∧ dot w x ≤ dot w v := by
    obtain ⟨v,hv,bestSquareExcess⟩ := finite.toFinset.exists_max_image (dot w)
      ⟨_,finite.mem_toFinset.mpr zero⟩
    let B := dot w v/L
    have lb : L*B = dot w v := mul_div_cancel₀ _ hL.ne'
    have cap (z : CutProfile) (hz : Corner L z) : dot w z ≤ L*B :=
      (bestSquareExcess z (finite.mem_toFinset.mpr hz)).trans_eq lb.symm
    refine ⟨v,finite.mem_toFinset.mp hv,le_trans ?_ lb.le⟩
    rcases le_total (x 2+x 3) (x 0+x 1) with e|e
    · exact half _ _ hx e B cap
    have h := half (reflect x) (reflect w) (refl hx)
      (show x 1+x 0 ≤ x 3+x 2 by linarith only [e]) B
      (fun z hz => (rval _ w).le.trans (cap _ (reflV hz)))
    rw [rval,show reflect (reflect x) = x by funext i; fin_cases i <;> rfl] at h
    exact h
  have separate (lo hi : Finset ℝ) (lt : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
      ∃ t, (∀ a ∈ lo, a < t) ∧ (∀ b ∈ hi, t < b) := by
    by_cases h : lo.Nonempty
    · obtain ⟨a,ha,al⟩ := lo.exists_max_image id h
      by_cases k : hi.Nonempty
      · obtain ⟨b,hb,bu⟩ := hi.exists_min_image id k
        obtain ⟨t,ta,tb⟩ := exists_between (lt a ha b hb)
        exact ⟨t,fun z hz => (al z hz).trans_lt ta,fun z hz => tb.trans_le (bu z hz)⟩
      · exact ⟨a+1,fun z hz => (al z hz).trans_lt (lt_add_one _),fun z hz => (k ⟨z,hz⟩).elim⟩
    by_cases k : hi.Nonempty
    · obtain ⟨b,hb,bu⟩ := hi.exists_min_image id k
      exact ⟨b-1,fun z hz => (h ⟨z,hz⟩).elim,fun z hz => (sub_one_lt _).trans_le (bu z hz)⟩
    exact ⟨0,fun z hz => (h ⟨z,hz⟩).elim,fun z hz => (k ⟨z,hz⟩).elim⟩
  have interpolate (x y w : CutProfile) (k : ℝ) :
      dot w (blend x y k) = (1-k)*dot w x+k*dot w y := by
    simp only [dot,blend]
    ring
  have mix {x y : CutProfile} (hx : Admissible L x) (hy : Admissible L y) {k : ℝ}
      (k0 : 0 ≤ k) (k1 : k ≤ 1) : Admissible L (blend x y k) := by
    have p := sub_nonneg.mpr k1
    have cap {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
        (1-k)*a+k*b ∈ Icc 0 L := by
      exact ⟨add_nonneg (mul_nonneg p ha.1) (mul_nonneg k0 hb.1),
        (add_le_add (mul_le_mul_of_nonneg_left ha.2 p) (mul_le_mul_of_nonneg_left hb.2 k0)).trans_eq
          (by ring)⟩
    have tri {a b c d u v : ℝ} (h : Face a b u) (g : Face c d v) :
        Face ((1-k)*a+k*c) ((1-k)*b+k*d) ((1-k)*u+k*v) := by
      rw [Face,abs_le]
      have lin {i j r s : ℝ} (a : i ≤ j) (b : r ≤ s) : (1-k)*i+k*r ≤ (1-k)*j+k*s :=
        add_le_add (mul_le_mul_of_nonneg_left a p) (mul_le_mul_of_nonneg_left b k0)
      exact ⟨⟨by linarith only [lin (abs_le.mp h.1).1 (abs_le.mp g.1).1],
        by linarith only [lin (abs_le.mp h.1).2 (abs_le.mp g.1).2]⟩,by linarith only [lin h.2 g.2]⟩
    obtain ⟨⟨a,b,c,d⟩,i,j,r,s⟩ := hx
    obtain ⟨⟨a',b',c',d'⟩,i',j',r',s'⟩ := hy
    exact ⟨⟨cap a a',cap b b',cap c c',cap d d'⟩,tri i i',tri j j',tri r r',tri s s'⟩
  have atLevel {a b : CutProfile} {c : ℝ} (ha : Admissible L a) (hb : Admissible L b)
      (ac : cutPrice wts a ≤ c) (cb : c ≤ cutPrice wts b) :
      Admissible L (slice wts a b c) ∧ cutPrice wts (slice wts a b c) = c := by
    have den := sub_nonneg.mpr (ac.trans cb)
    refine ⟨mix ha hb (div_nonneg (sub_nonneg.mpr ac) den)
      (div_le_one_of_le₀ (sub_le_sub cb le_rfl) den),?_⟩
    change dot wts (blend a b _) = c
    rw [interpolate]
    change (1-(c-cutPrice wts a)/(cutPrice wts b-cutPrice wts a))*cutPrice wts a+
      (c-cutPrice wts a)/(cutPrice wts b-cutPrice wts a)*cutPrice wts b = c
    rcases den.eq_or_lt with e|p
    · rw [← e,div_zero]
      linarith only [e,ac,cb]
    field_simp
    ring
  have sumProfile (x : CutProfile) (hx : Admissible L x) (w : CutProfile) :
      ∃ a b, Corner L a ∧ Corner L b ∧ cutPrice wts a ≤ cutPrice wts x ∧ cutPrice wts x ≤ cutPrice wts b ∧
        dot w x ≤ dot w (slice wts a b (cutPrice wts x)) := by
    by_contra none
    have strict {a b : CutProfile} (ha : Corner L a) (hb : Corner L b)
        (ac : cutPrice wts a ≤ cutPrice wts x) (cb : cutPrice wts x ≤ cutPrice wts b) :
        dot w (slice wts a b (cutPrice wts x)) < dot w x :=
      lt_of_not_ge fun h => none ⟨a,b,ha,hb,ac,cb,h⟩
    let ratio := fun v => (dot w v-dot w x)/(cutPrice wts v-cutPrice wts x)
    let A := finite.toFinset.filter (fun v => cutPrice wts x < cutPrice wts v)
    let B := finite.toFinset.filter (fun v => cutPrice wts v < cutPrice wts x)
    have sep : ∀ r ∈ A.image ratio, ∀ s ∈ B.image ratio, r < s := by
      intro r hr s hs
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨a₁,ax⟩ := Finset.mem_filter.mp ha
      obtain ⟨b₁,xb⟩ := Finset.mem_filter.mp hb
      have bound := strict (finite.mem_toFinset.mp a₁) (finite.mem_toFinset.mp b₁) ax.le xb.le
      rw [slice, interpolate] at bound
      have pos := sub_pos.mpr (ax.trans xb)
      field_simp at bound
      unfold ratio
      rw [show (dot w a-dot w x)/(cutPrice wts a-cutPrice wts x) = (dot w x-dot w a)/(cutPrice wts x-cutPrice wts a) by
        rw [← neg_sub (dot w x),← neg_sub (cutPrice wts x),neg_div_neg_eq],
        div_lt_div_iff₀ (sub_pos.mpr xb) (sub_pos.mpr ax)]
      linarith only [bound]
    obtain ⟨t,lo,hi⟩ := separate _ _ sep
    let r : CutProfile := fun i => w i-t*wts i
    have pay (v : CutProfile) : dot r v = dot w v-t*cutPrice wts v := by
      simp only [dot,r,cutPrice]; ring
    obtain ⟨v,hv,h⟩ := support x r hx
    rw [pay,pay] at h
    rcases lt_trichotomy (cutPrice wts x) (cutPrice wts v) with ev|ev|ev
    · have bad := lo (ratio v) (Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr hv,ev⟩,rfl⟩)
      linarith only [h,(div_lt_iff₀ (sub_pos.mpr ev)).mp bad]
    · have bad := strict hv hv ev.ge ev.le
      rw [slice,interpolate,sub_self,div_zero] at bad
      rw [ev] at h
      linarith only [h,bad]
    · have bad := hi (ratio v) (Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr hv,ev⟩,rfl⟩)
      linarith only [h,(lt_div_iff_of_neg (sub_neg.mpr ev)).mp bad]
  -- A supporting linear functional of each log-sum-exp coordinate.
  have tangent (X : Fin m → CutProfile) :
      ∃ w : Fin m → CutProfile, (∀ j i, 0 ≤ w j i) ∧
      ∀ Y : Fin m → CutProfile, (∑ j, dot (w j) (Y j)) - (∑ j, dot (w j) (X j)) ≤
        cutPrice wts (stack Y) - cutPrice wts (stack X) := by
    let mass := fun (Z : Fin m → CutProfile) (i : Fin 6) => ∑ j, exp (Z j i)
    have pos (Z : Fin m → CutProfile) (i : Fin 6) : 0 < mass Z i :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    let w := fun (j : Fin m) (i : Fin 6) => wts i * (exp (X j i) / mass X i)
    refine ⟨w, fun j i => mul_nonneg (price i) (div_nonneg (Real.exp_pos _).le (pos X i).le),?_⟩
    intro Y
    have line (i : Fin 6) :
        (∑ j, w j i * Y j i) - (∑ j, w j i * X j i) ≤
          wts i * stack Y i - wts i * stack X i := by
      let D := log (mass Y i)-log (mass X i)
      have step (j : Fin m) :
          (exp (X j i)/mass X i)*(Y j i-X j i-D+1) ≤ exp (Y j i)/mass Y i := by
        have a := pos X i
        have b := pos Y i
        refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Y j i-X j i-D))
          (div_nonneg (Real.exp_pos _).le a.le)).trans_eq ?_
        rw [Real.exp_sub,Real.exp_sub,show exp D = mass Y i/mass X i by
          rw [show D = log (mass Y i)-log (mass X i) by rfl,Real.exp_sub,
            Real.exp_log b,Real.exp_log a]]
        field_simp
      have unit (Z : Fin m → CutProfile) : ∑ j, exp (Z j i)/mass Z i = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ (pos Z i).ne'
      have aj (j : Fin m) : w j i * Y j i - w j i * X j i ≤
          wts i * (exp (Y j i)/mass Y i) +
            (wts i * (D-1)) * (exp (X j i)/mass X i) := by
        unfold w
        linarith only [mul_le_mul_of_nonneg_left (step j) (price i)]
      have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => aj j)
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        unit Y,unit X] at total
      change _ ≤ wts i * log (mass Y i) - wts i * log (mass X i)
      unfold D at total
      linarith only [total]
    simp only [cutPrice,dot,Finset.sum_add_distrib]
    linarith only [line 0,line 1,line 2,line 3,line 4,line 5]
  have slopeUp (x y w : CutProfile) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ≤ y i) :
      dot w x ≤ dot w y := by
    have ge (i : Fin 6) := mul_le_mul_of_nonneg_left (h i) (hw i)
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (ge 0) (ge 1)) (ge 2)) (ge 3)) (ge 4)) (ge 5)
  have upperPlane (X : Fin m → CutProfile) (hx : ∀ i, Admissible L (X i)) (w : Fin m → CutProfile)
      (hw : ∀ j i, 0 ≤ w j i) (j : Fin m) :
      ∃ a b, Corner L a ∧ Corner L b ∧ cutPrice wts a ≤ highest wts X ∧ highest wts X ≤ cutPrice wts b ∧
        dot (w j) (X j) ≤ dot (w j) (slice wts a b (highest wts X)) := by
    let y : CutProfile := ![L,L,L,L,2*L,2*L]
    have hy : Admissible L y := by simp [y,Admissible,Sites,Face,hL.le,two_mul]
    have up (j : Fin m) (i : Fin 6) : X j i ≤ y i := by
      obtain ⟨⟨a,b,c,d⟩,u,_,v,_⟩ := hx j
      fin_cases i
      · exact a.2
      · exact b.2
      · exact c.2
      · exact d.2
      · exact u.2.trans ((add_le_add a.2 b.2).trans_eq (two_mul L).symm)
      · exact v.2.trans ((add_le_add b.2 c.2).trans_eq (two_mul L).symm)
    have top : highest wts X ≤ cutPrice wts y := by
      apply Finset.sup'_le
      intro j _
      exact slopeUp _ _ _ price (up j)
    have le : cutPrice wts (X j) ≤ highest wts X := Finset.le_sup' (fun i => cutPrice wts (X i)) (Finset.mem_univ j)
    let Z := slice wts (X j) y (highest wts X)
    have step (i : Fin 6) : X j i ≤ Z i := by
      let k := (highest wts X - cutPrice wts (X j))/(cutPrice wts y-cutPrice wts (X j))
      have k0 := div_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (le.trans top))
      change X j i ≤ (1-k)*X j i+k*y i
      linarith only [mul_le_mul_of_nonneg_left (up j i) (show 0 ≤ k from k0)]
    obtain ⟨ok,eq⟩ := atLevel (hx j) hy le top
    obtain ⟨a,b,ha,hb,ac,cb,e⟩ := sumProfile _ ok (w j)
    rw [eq] at ac cb e
    exact ⟨a,b,ha,hb,ac,cb,(slopeUp (X j) Z (w j) (hw j) step).trans e⟩
  -- At fixed input prices each support problem needs at most two corners.
  -- Translate every selected price by the same amount. The supporting
  -- payoff is affine in this amount. Either endpoint makes one input a corner.
  have sweep (X w a b : Fin m → CutProfile) (c : Fin m → ℝ)
      (tan : ∀ Y : Fin m → CutProfile, (∑ j, dot (w j) (Y j)) - (∑ j, dot (w j) (X j)) ≤
        cutPrice wts (stack Y) - cutPrice wts (stack X))
      (ca : ∀ j, cutPrice wts (a j) ≤ c j) (cb : ∀ j, c j ≤ cutPrice wts (b j))
      (improved : ∀ j, dot (w j) (X j) ≤ dot (w j) (slice wts (a j) (b j) (c j))) :
      ∃ δ : ℝ, (∀ i, cutPrice wts (a i) ≤ c i+δ) ∧ (∀ i, c i+δ ≤ cutPrice wts (b i)) ∧
        (∃ k, c k+δ = cutPrice wts (a k) ∨ c k+δ = cutPrice wts (b k)) ∧
        cutPrice wts (stack X)+δ ≤ cutPrice wts (stack (fun i => slice wts (a i) (b i) (c i+δ))) := by
    let slope := fun i => (dot (w i) (b i)-dot (w i) (a i))/(cutPrice wts (b i)-cutPrice wts (a i))
    have endpoint : ∃ δ : ℝ, (∀ i, cutPrice wts (a i) ≤ c i+δ) ∧ (∀ i, c i+δ ≤ cutPrice wts (b i)) ∧
        (∃ k, c k+δ = cutPrice wts (a k) ∨ c k+δ = cutPrice wts (b k)) ∧ δ ≤ (∑ j, slope j)*δ := by
      rcases le_total (∑ j, slope j) 1 with d|d
      · obtain ⟨k,_,bestSquareExcess⟩ := Finset.univ.exists_max_image (fun i => cutPrice wts (a i)-c i) Finset.univ_nonempty
        have n := sub_nonpos.mpr (ca k)
        refine ⟨cutPrice wts (a k)-c k,fun i => ?_,fun i => ?_,⟨k,.inl (by ring)⟩,?_⟩
        · exact sub_le_iff_le_add'.mp (bestSquareExcess i (Finset.mem_univ i))
        · exact (add_le_of_nonpos_right n).trans (cb i)
        · simpa using mul_le_mul_of_nonpos_right d n
      · obtain ⟨k,_,bestSquareExcess⟩ := Finset.univ.exists_min_image (fun i => cutPrice wts (b i)-c i) Finset.univ_nonempty
        have n := sub_nonneg.mpr (cb k)
        refine ⟨cutPrice wts (b k)-c k,fun i => ?_,fun i => ?_,⟨k,.inr (by ring)⟩,?_⟩
        · exact (ca i).trans (le_add_of_nonneg_right n)
        · exact le_sub_iff_add_le'.mp (bestSquareExcess i (Finset.mem_univ i))
        · simpa using mul_le_mul_of_nonneg_right d n
    obtain ⟨δ,lo,hi,hit,step⟩ := endpoint
    let Y := fun i => slice wts (a i) (b i) (c i+δ)
    let Z := fun i => slice wts (a i) (b i) (c i)
    have better : (∑ j, dot (w j) (X j)) ≤ ∑ j, dot (w j) (Z j) :=
      Finset.sum_le_sum fun j _ => improved j
    have changePrice : (∑ j, dot (w j) (Y j)) - (∑ j, dot (w j) (Z j)) =
        (∑ j, slope j)*δ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold Y Z slope slice
      rw [interpolate,interpolate]
      ring
    refine ⟨δ,lo,hi,hit,?_⟩
    change _ ≤ cutPrice wts (stack Y)
    linarith only [better,tan Y,step,changePrice]
  have finiteMenu : (Menu wts L m).Finite := by
    let C := {x : CutProfile // Corner L x}
    let : Fintype C := finite.fintype
    let make := fun (entry : C × (Fin m → C × C)) (i : Fin m) =>
      slice wts (entry.2 i).1.val (entry.2 i).2.val (cutPrice wts entry.1.val)
    refine (Set.finite_range make).subset ?_
    rintro Y ⟨v,hv,h⟩
    choose a b ha hb _ _ e using h
    exact ⟨(⟨v,hv⟩,fun i => (⟨a i,ha i⟩,⟨b i,hb i⟩)),funext fun i => (e i).symm⟩
  refine ⟨support,finiteMenu,?_,?_,?_,?_⟩
  · rintro Y ⟨v,hv,h⟩ i
    obtain ⟨a,b,ha,hb,ca,cb,e⟩ := h i
    rw [e]
    exact (atLevel ha.1 hb.1 ca cb).1
  · intro X hx
    obtain ⟨w,hw,lower⟩ := tangent X
    choose a b ha hb ca cb improved using upperPlane X hx w hw
    obtain ⟨δ,lo,hi,⟨j,e⟩,score⟩ := sweep X w a b (fun _ => highest wts X) lower ca cb improved
    have existsPrice : ∃ v, Corner L v ∧ highest wts X+δ = cutPrice wts v := by
      rcases e with h|h
      · exact ⟨_,ha j,h⟩
      · exact ⟨_,hb j,h⟩
    obtain ⟨v,hv,price⟩ := existsPrice
    let Y := fun i => slice wts (a i) (b i) (highest wts X+δ)
    have cap : highest wts Y ≤ highest wts X+δ :=
      Finset.sup'_le _ _ fun i _ => (atLevel (ha i).1 (hb i).1 (lo i) (hi i)).2.le
    refine ⟨Y,⟨v,hv,fun i => ⟨a i,b i,ha i,hb i,(lo i).trans_eq price,price.ge.trans (hi i),?_⟩⟩,?_⟩
    · unfold Y; rw [price]
    · change cutPrice wts (stack X)+δ ≤ cutPrice wts (stack Y) at score
      unfold directSumGap
      linarith only [score,cap]
  · rintro Y ⟨_,h⟩ i
    obtain ⟨a,b,ha,hb,ca,cb,e⟩ := h i
    exact e.symm ▸ (atLevel ha.1 hb.1 ca cb).1
  · intro X hx
    obtain ⟨w,_,lower⟩ := tangent X
    choose a b ha hb ca cb improved using fun i => sumProfile (X i) (hx i) (w i)
    obtain ⟨δ,lo,hi,⟨j,e⟩,score⟩ := sweep X w a b (fun i => cutPrice wts (X i)) lower ca cb improved
    let Y := fun i => slice wts (a i) (b i) (cutPrice wts (X i)+δ)
    have eq (i : Fin m) : cutPrice wts (Y i) = cutPrice wts (X i)+δ :=
      (atLevel (ha i).1 (hb i).1 (lo i) (hi i)).2
    have corner : Corner L (Y j) := by
      unfold Y slice
      rcases e with h|h
      · rw [h,sub_self,zero_div,show blend (a j) (b j) 0 = a j by funext i; simp [blend]]
        exact ha j
      · rw [h]
        by_cases tie : cutPrice wts (b j) - cutPrice wts (a j) = 0
        · rw [tie,zero_div,show blend (a j) (b j) 0 = a j by funext i; simp [blend]]
          exact ha j
        rw [div_self tie,show blend (a j) (b j) 1 = b j by funext i; simp [blend]]
        exact hb j
    refine ⟨Y,⟨⟨j,corner⟩,fun i => ⟨a i,b i,ha i,hb i,(lo i).trans_eq (eq i).symm,
      (eq i).le.trans (hi i),?_⟩⟩,?_⟩
    · rw [eq]
    · have pos : 0 < ∑ i, exp (cutPrice wts (X i)/M) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have scale : (∑ i, exp (cutPrice wts (Y i)/M)) = (∑ i, exp (cutPrice wts (X i)/M))*exp (δ/M) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [eq,add_div,Real.exp_add]
      change cutPrice wts (stack X)+δ ≤ cutPrice wts (stack Y) at score
      rw [weightedSpectralDefect,weightedSpectralDefect,scale,Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_exp]
      linarith only [score, mul_div_cancel₀ δ hM.ne']

/-! ## The two pure families and the crossing -/

abbrev RealRanks := Fin 6 → ℝ

noncomputable def score (x : RealRanks) :=
  s * (log (x 0) + log (x 1) + log (x 2) + log (x 3)) +
    t * (log (x 4) + log (x 5))

noncomputable def AB (d : ℝ) : RealRanks := ![d,d,1,1,1,d]

noncomputable def BC (d : ℝ) : RealRanks := ![1,d,d,1,d,1]

noncomputable def CD (d : ℝ) : RealRanks := ![1,1,d,d,1,d]

noncomputable def DA (d : ℝ) : RealRanks := ![d,1,1,d,d,1]

noncomputable def P (d : ℝ) : RealRanks := ![d,d,d,d,d^2,1]

noncomputable def Q (d : ℝ) : RealRanks := ![d,d,d,d,1,d^2]

noncomputable def sides (d : ℝ) (a b c e : ℕ) : ℝ :=
  score (fun i => a * AB d i + b * BC d i + c * CD d i + e * DA d i) -
    log d - 2 * log (↑(a+b+c+e) : ℝ)

noncomputable def matchingGap (d : ℝ) (a b : ℕ) : ℝ :=
  score (fun i => a * P d i + b * Q d i) - 2 * log d - 2 * log (↑(a+b) : ℝ)

theorem side_wire_phase (d : ℝ) (hd : 1 ≤ d) (m : ℕ) (hm : 3 ≤ m) :
    (score (AB d) = log d ∧ score (BC d) = log d ∧ score (CD d) = log d ∧
      score (DA d) = log d ∧ score (P d) = 2*log d ∧ score (Q d) = 2*log d) ∧
    (∀ a b c e : ℕ, a+b+c+e = m →
      sides d a b c e = s*(J_m d m (a+e) + J_m d m (a+b)) + t*J_m d m (b+e)) ∧
    (∀ a b : ℕ, a+b = m → matchingGap d a b = t * J_m (d^2) m a) ∧
    IsGreatest {z | ∃ a b c e : ℕ, a+b+c+e = m ∧ z = sides d a b c e} (sideOptimum d m) ∧
    IsGreatest {z | ∃ a b : ℕ, a+b = m ∧ z = matchingGap d a b} (t * J_m (d^2) m (m/2)) ∧
    (256 ≤ d → t * J_m (d^2) m (m/2) < sideOptimum d m) := by
  have sp : 0 < s := by
    unfold s t
    linarith only [(Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (by norm_num)]
  have st : s ≤ t := by
    unfold s t
    linarith only [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)).mpr (by norm_num : (4 / 3 : ℝ)^2 < 2)]
  have tp := sp.trans_le st
  have law : 2*s+t = 1 := by unfold s; ring
  have mass : 1-s = s+t := by linarith only [law]
  have dp := zero_lt_one.trans_le hd
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have scale (q : ℝ) (h : 1 ≤ q) (k : ℕ) (hk : k ≤ m) :
      log (m + (k : ℝ)*(q-1)) + log (m + ((m:ℝ)-k)*(q-1)) =
      J_m q m k + 2*log m + log q := by
    have qp := zero_lt_one.trans_le h
    have kn : 0 ≤ (m:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    have delta := sub_nonneg.mpr h
    have prod : ((m:ℝ)+k*(q-1)) * (m+((m:ℝ)-k)*(q-1)) =
        (1 + ((k:ℝ)*(m-k)/(m:ℝ)^2)*((q-1)^2/q)) * ((m:ℝ)^2) * q := by
      field_simp
      ring
    rw [← Real.log_mul (by positivity) (by positivity), prod, Real.log_mul (by positivity) qp.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num [J_m]
  have split (a b c e : ℕ) (eq : a+b+c+e = m) :
      sides d a b c e = s*(J_m d m (a+e) + J_m d m (a+b)) + t*J_m d m (b+e) := by
    have x := scale d hd (a+e) (by omega)
    have y := scale d hd (a+b) (by omega)
    have z := scale d hd (b+e) (by omega)
    subst m
    simp [sides,score,AB,BC,CD,DA]
    push_cast at x y z
    ring_nf at x y z ⊢
    unfold s
    linear_combination ((1-t)/2)*x + ((1-t)/2)*y + t*z
  have wires (a b : ℕ) (eq : a+b = m) : matchingGap d a b = t * J_m (d^2) m a := by
    have z := scale (d^2) (by nlinarith only [hd]) a (by omega)
    have l : log ((a:ℝ)*d + b*d) = log m+log d := by
      rw [← add_mul, ← Nat.cast_add, eq, Real.log_mul mp.ne' dp.ne']
    rw [Real.log_pow] at z
    norm_num at z
    subst m
    simp [matchingGap,score,P,Q,l]
    push_cast at z
    ring_nf at z ⊢
    unfold s
    linear_combination t*z
  have mono {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
      (near : (i ≤ j ∧ i+j ≤ m) ∨ (j ≤ i ∧ m ≤ i+j)) : J_m d m i ≤ J_m d m j := by
    have a : 0 ≤ (m:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
    have prod : (i:ℝ)*(m-i) ≤ (j:ℝ)*(m-j) := by
      rcases near with ⟨e,f⟩|⟨e,f⟩
      · have l : (i:ℝ) ≤ j := by exact_mod_cast e
        have k : (i:ℝ)+j ≤ m := by exact_mod_cast f
        linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)]
      · have l : (j:ℝ) ≤ i := by exact_mod_cast e
        have k : (m:ℝ) ≤ i+j := by exact_mod_cast f
        linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)]
    exact Real.log_le_log (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right prod (by positivity)) (by positivity)))
  have peak (k : ℕ) (hk : k ≤ m) : J_m d m k ≤ J_m d m (m/2) :=
    mono hk (by omega) (by omega)
  have off (k : ℕ) (hk : k ≤ m) (bad : k ≠ m/2) (par : m%4 = 2) :
      J_m d m k ≤ J_m d m (m/2-1) := mono hk (by omega) (by omega)
  have value (k : ℕ) (near : k=m/2 ∨ k+m/2=m) : J_m d m k = J_m d m (m/2) :=
    le_antisymm (peak k (by omega)) (mono (by omega) (by omega) (by omega))
  have top (a b c e : ℕ) (eq : a+b+c+e = m) : sides d a b c e ≤ sideOptimum d m := by
    rw [split a b c e eq, sideOptimum]
    have x := peak (a+e) (by omega)
    have y := peak (a+b) (by omega)
    have z := peak (b+e) (by omega)
    split
    · next par =>
      have bx : a+e ≠ m/2 ∨ a+b ≠ m/2 ∨ b+e ≠ m/2 := by omega
      rw [mass]
      rcases bx with k|k|k
      · linarith only [mul_le_mul_of_nonneg_left (off _ (by omega) k par) sp.le,
          mul_le_mul_of_nonneg_left y sp.le, mul_le_mul_of_nonneg_left z tp.le]
      · linarith only [mul_le_mul_of_nonneg_left x sp.le,
          mul_le_mul_of_nonneg_left (off _ (by omega) k par) sp.le, mul_le_mul_of_nonneg_left z tp.le]
      · have loss := sub_nonneg.mpr (peak (m/2-1) (by omega))
        linarith only [mul_le_mul_of_nonneg_left x sp.le,mul_le_mul_of_nonneg_left y sp.le,
          mul_le_mul_of_nonneg_left (off _ (by omega) k par) tp.le,
          mul_nonneg (sub_nonneg.mpr st) loss]
    · linarith only [mul_le_mul_of_nonneg_left x sp.le,mul_le_mul_of_nonneg_left y sp.le,
        mul_le_mul_of_nonneg_left z tp.le,congrArg (· * J_m d m (m/2)) law]
  have hit : ∃ a b c e : ℕ, a+b+c+e = m ∧ sideOptimum d m = sides d a b c e := by
    let n := m/4
    have hitOdd (a b c e : ℕ) (eq : a+b+c+e=m) (par : m%4 ≠ 2)
        (x : a+e = m/2 ∨ a+e+m/2=m) (y : a+b=m/2 ∨ a+b+m/2=m)
        (z : b+e=m/2 ∨ b+e+m/2=m) : sideOptimum d m = sides d a b c e := by
      rw [split _ _ _ _ eq, sideOptimum, ite_eq_right par, value _ x, value _ y, value _ z]
      linarith only [congrArg (· * J_m d m (m/2)) law]
    have rem : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
    rcases rem with k|k|k|k
    · refine ⟨n,n,n,n,by omega,hitOdd _ _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> omega
    · refine ⟨n+1,n,n,n,by omega,hitOdd _ _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> omega
    · refine ⟨n+1,n+1,n,n,by omega,?_⟩
      rw [split _ _ _ _ (by omega), sideOptimum, ite_eq_left k, show n+1+n=m/2 by omega,
        show J_m d m (n+1+(n+1)) = J_m d m (m/2-1) from
          le_antisymm (mono (by omega) (by omega) (by omega)) (mono (by omega) (by omega) (by omega)),
        mass]
      ring
    · refine ⟨n+1,n+1,n+1,n,by omega,hitOdd _ _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> omega
  have matchTop (a b : ℕ) (h : a+b=m) : matchingGap d a b ≤ t * J_m (d^2) m (m/2) := by
    rw [wires a b h]
    apply mul_le_mul_of_nonneg_left _ tp.le
    have ge : ((a:ℝ)*(m-a)) ≤ (↑(m/2):ℝ)*(m-↑(m/2)) := by
      rcases le_total a (m/2) with h|h
      · have ab : (a:ℝ) ≤ ↑(m/2) := by exact_mod_cast h
        have le : (a:ℝ)+↑(m/2) ≤ m := by exact_mod_cast (show a+m/2 ≤ m by omega)
        linarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr le)]
      · have ab : (↑(m/2):ℝ) ≤ a := by exact_mod_cast h
        rcases h.eq_or_lt with e|lt
        · rw [e]
        have le : (m:ℝ) ≤ (a:ℝ)+↑(m/2) := by exact_mod_cast (show m ≤ a+m/2 by omega)
        linarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr le)]
    have h0 : 0 ≤ (m:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast (show a ≤ m by omega))
    exact Real.log_le_log (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ge (by positivity)) (by positivity)))
  refine ⟨?_,split,wires,⟨hit,?_⟩,⟨?_,?_⟩,?_⟩
  · simp [score,AB,BC,CD,DA,P,Q,s,Real.log_pow]
    repeat' apply And.intro
    all_goals ring
  · rintro _ ⟨a,b,c,e,eq,rfl⟩
    exact top _ _ _ _ eq
  · exact ⟨m/2,m-m/2,by omega,(wires _ _ (by omega)).symm⟩
  · rintro _ ⟨a,b,eq,rfl⟩
    exact matchTop _ _ eq
  intro big
  have lower (k : ℕ) (h : m ≤ 3*k) (h' : 3*k ≤ 2*m) :
      log (2/9*d) ≤ J_m d m k := by
    have l : (m:ℝ) ≤ 3*k := by exact_mod_cast h
    have u : 3*(k:ℝ) ≤ 2*m := by exact_mod_cast h'
    have wt : 2/9 ≤ (k:ℝ)*(m-k)/(m:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
    apply Real.log_le_log (by positivity)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right wt
      (by positivity : 0 ≤ (d-1)^2/d)))
    field_simp
    linarith only [dp]
  have lb : log (2/9*d) ≤ sideOptimum d m := by
    have center := lower (m/2) (by omega) (by omega)
    unfold sideOptimum
    split
    · next e =>
      have near := lower (m/2-1) (by omega) (by omega)
      have weight : 0 ≤ 1-s := by rw [mass]; positivity
      linarith only [mul_le_mul_of_nonneg_left near sp.le, mul_le_mul_of_nonneg_left center weight]
    · exact center
  let Z := (d^2+1)/(2*d)
  have z1 : 1 ≤ Z := by unfold Z; field_simp; linarith only [sq_nonneg (d-1)]
  have maxBand : J_m (d^2) m (m/2) ≤ 2*log Z := by
    have small : (↑(m/2) : ℝ) * (m - ↑(m/2))/(m:ℝ)^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg ((m:ℝ)-2*↑(m/2))]
    have non : 0 ≤ (m:ℝ) - ↑(m/2) := sub_nonneg.mpr (by exact_mod_cast (show m/2 ≤ m by omega))
    have e : 2*log Z = log (Z^2) := by rw [Real.log_pow]; norm_num
    rw [e,J_m]
    apply Real.log_le_log (by positivity)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right small
      (by positivity : 0 ≤ (d^2-1)^2/(d^2)))).trans_eq ?_
    unfold Z
    field_simp
    ring
  have cap : 2*t ≤ 29/35 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have factor : Z ≤ (65537/131072)*d := by
    unfold Z
    field_simp
    nlinarith only [big]
  have numerical : 29*log (65537/131072) < 35*log (2/9) + 6*log 256 := by
    have ineq := Real.log_lt_log (by positivity : (0:ℝ) < (65537/131072)^29)
      (show (65537/131072:ℝ)^29 < (2/9)^35 * 256^6 by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at ineq
    norm_num at ineq
    exact ineq
  have strict : 29/35*log Z < log (2/9*d) := by
    have cmp := Real.log_le_log (zero_lt_one.trans_le z1) factor
    rw [Real.log_mul (by norm_num) dp.ne'] at cmp ⊢
    linarith only [cmp,numerical,Real.log_le_log (by norm_num) big]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left maxBand tp.le).trans
    (by linarith only [mul_le_mul_of_nonneg_right cap (Real.log_nonneg z1)] :
      t * (2 * log Z) ≤ 29/35 * log Z)) (strict.trans_le lb)

noncomputable def balance (m k : ℕ) := (k:ℝ) * ((m:ℝ)-k)/((m:ℝ)^2)

noncomputable def stretch (d : ℝ) := (d-1)^2/d

noncomputable def difference (a b x : ℝ) :=
  s * log (1+b*x) + (1-s)*log (1+a*x) - t*log (1 + a*(x*(x+4)))

noncomputable def contrast (m : ℕ) (x : ℝ) :=
  difference (balance m (m/2)) (balance m (if m%4 = 2 then m/2-1 else m/2)) x

theorem unique_family_transition :
    (∀ m : ℕ, 3 ≤ m →
      (∀ d : ℝ, 1 < d → sideOptimum d m - t * J_m (d^2) m (m/2) = contrast m (stretch d)) ∧
      ∃ z ∈ Ioo (1:ℝ) 256, contrast m z = 0 ∧
        (∀ x ∈ Ioo 0 z, contrast m x < 0) ∧ (∀ x > z, 0 < contrast m x)) ∧
    (∀ n : ℕ, 1 < n →
      (sideOptimum n 3 < t * J_m ((n:ℝ)^2) 3 1 ↔ n ≤ 154) ∧
      (t * J_m ((n:ℝ)^2) 3 1 < sideOptimum n 3 ↔ 155 ≤ n)) := by
  have tlo : 41/99 < t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr
      (by norm_num : (140/99:ℝ)^2 < 2)]
  have thi : t < 99/239 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 338/239)).mpr
      (by norm_num)]
  have tp : 0 < t := by linarith only [tlo]
  have sp : 0 < s := by unfold s; linarith only [thi]
  have sc : 0 < 1-s := by unfold s; linarith only [tp]
  have unique (a b : ℝ) (low : 2/9 ≤ b) (le : b ≤ a) (cap : a ≤ 1/4) :
      ∃ z ∈ Ioo (1:ℝ) 256, difference a b z = 0 ∧
        (∀ x ∈ Ioo 0 z, difference a b x < 0) ∧ (∀ x > z, 0 < difference a b x) := by
    have bp : 0 < b := by linarith only [low]
    have ap := bp.trans_le le
    let w := s*b+(1-s)*a
    have wa : w ≤ a := by unfold w; linarith only [mul_le_mul_of_nonneg_left le sp.le]
    let c₀ := w-4*t*a
    let c₁ := a*(4*w+b-t*(2+4*(a+b)))
    let c₂ := a*(w+4*a*b-t*(2*(a+b)+4*a*b))
    let c₃ := a^2*b*(1-2*t)
    let N := fun x : ℝ => c₀ + c₁*x + c₂*x^2 + c₃*x^3
    have n₀ : c₀ < 0 := by
      unfold c₀
      linarith only [wa, mul_lt_mul_of_pos_right tlo ap,ap]
    have n₁ : c₁ ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos ap.le
      have e := mul_le_mul_of_nonneg_right tlo.le (show 0 ≤ 2+4*(a+b) by positivity)
      linarith only [e,wa,le,cap,low]
    have n₂ : c₂ ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos ap.le
      have e := mul_le_mul_of_nonneg_right tlo.le (show 0 ≤ 2*(a+b)+4*a*b by positivity)
      linarith only [e, wa, mul_le_mul_of_nonneg_right cap bp.le,cap,low]
    let D := fun x : ℝ => (1+a*x)*(1+b*x)*(1+a*(x*(x+4)))
    have den (x : ℝ) (hx : 0 ≤ x) : 0 < D x := by unfold D; positivity
    have deriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (difference a b) (N x / D x) x := by
      have logD (k : ℝ) (hk : 0 < k) :
          HasDerivAt (fun y => log (1+k*y)) (k/(1+k*x)) x := by
        simpa using ((((hasDerivAt_id' x).const_mul k).const_add 1).log
          (show 1+k*x ≠ 0 by positivity))
      have dd : HasDerivAt (fun y => log (1+a*(y*(y+4))))
          (a*(2*x+4)/(1+a*(x*(x+4)))) x := by
        convert (((((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).add_const 4)).const_mul a).const_add
          1).log (by positivity)) using 1
        ring
      convert (((logD b bp).const_mul s).add ((logD a ap).const_mul (1-s))).sub
        (dd.const_mul t) using 1
      · rfl
      · unfold N D c₀ c₁ c₂ c₃ w
        field_simp
        ring
    have cont : ContinuousOn (difference a b) (Ici 0) := fun x hx =>
      (deriv x hx).continuousAt.continuousWithinAt
    -- Cancelling the leading term avoids root-finding for a cubic.
    have ordered (x y : ℝ) (px : 0 ≤ x) (lt : x < y) : y^3*N x < x^3*N y := by
      have py := px.trans_lt lt
      have A' := mul_pos (neg_pos.mpr n₀) (sub_pos.mpr (pow_lt_pow_left₀ lt px (by decide : (3:ℕ) ≠ 0)))
      have B := mul_nonneg (neg_nonneg.mpr n₁)
        (mul_nonneg (mul_nonneg px py.le) (sub_nonneg.mpr (pow_le_pow_left₀ px lt.le 2)))
      have C := mul_nonneg (neg_nonneg.mpr n₂)
        (mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)) (sub_nonneg.mpr lt.le))
      unfold N
      linarith only [A',B,C]
    have grow (x : ℝ) (hx : 0 < x) (non : 0 ≤ difference a b x) :
        ∀ y > x, difference a b x < difference a b y := by
      have pos : 0 < N x := by
        by_contra! hn
        have anti : StrictAntiOn (difference a b) (Icc 0 x) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont.mono Icc_subset_Ici_self) ?_
          intro y hy
          rw [interior_Icc] at hy
          have e := (ordered y x hy.1.le hy.2).trans_le
            (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hy.1.le _) hn)
          rw [(deriv y hy.1.le).deriv]
          exact div_neg_of_neg_of_pos (neg_of_mul_neg_right e (pow_nonneg hx.le _)) (den y hy.1.le)
        have e := anti (show (0:ℝ) ∈ Icc 0 x from ⟨le_rfl,hx.le⟩) ⟨hx.le,le_rfl⟩ hx
        simp [difference] at e
        exact (not_lt_of_ge non) (sub_neg.mpr e)
      have inc : StrictMonoOn (difference a b) (Ici x) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _) (cont.mono (Ici_subset_Ici.mpr hx.le)) ?_
        intro y hy
        rw [interior_Ici,mem_Ioi] at hy
        have yp := hx.trans hy
        have e := (mul_pos (pow_pos yp 3) pos).trans (ordered x y hx.le hy)
        rw [(deriv y yp.le).deriv]
        exact div_pos (pos_of_mul_pos_right e (pow_nonneg hx.le _)) (den y yp.le)
      exact fun y hy => inc (show x ∈ Ici x by simp) (show y ∈ Ici x from hy.le) hy
    have lowSign : difference a b 1 < 0 := by
      have u := Real.log_le_log (by positivity : 0 < 1+a*1) (by linarith only [cap] : 1+a*1 ≤ 5/4)
      have v := Real.log_le_log (by positivity : 0 < 1+b*1) (by linarith only [le,cap] : 1+b*1 ≤ 5/4)
      have bnd := Real.log_le_log (by norm_num : (0:ℝ)<19/9)
        (by linarith only [low,le] : 19/9 ≤ 1+a*(1*(1+4)))
      have e := Real.log_lt_log (by positivity : (0:ℝ)<(5/4)^5)
        (show (5/4:ℝ)^5 < (19/9)^2 by norm_num)
      rw [Real.log_pow,Real.log_pow] at e
      push_cast at e
      have cut : (2:ℝ)/5 ≤ t := by linarith only [tlo]
      apply sub_neg.mpr
      calc
        _ ≤ s*log (5/4) + (1-s)*log (5/4) :=
          add_le_add (mul_le_mul_of_nonneg_left v sp.le) (mul_le_mul_of_nonneg_left u sc.le)
        _ = log (5/4) := by ring
        _ < 2/5*log (19/9) := by linarith only [e]
        _ ≤ t*log (1+a*(1*(1+4))) :=
          mul_le_mul cut bnd (Real.log_nonneg (by norm_num)) tp.le
    have highSign : 0 < difference a b 256 := by
      have u := Real.log_le_log (by norm_num : (0:ℝ)<521/9)
        (by linarith only [low,le] : 521/9 ≤ 1+a*256)
      have v := Real.log_le_log (by norm_num : (0:ℝ)<521/9)
        (by linarith only [low] : 521/9 ≤ 1+b*256)
      have bnd := Real.log_le_log (by positivity : 0 < 1+a*(256*(256+4)))
        (by linarith only [cap] : 1+a*(256*(256+4)) ≤ 129^2)
      rw [Real.log_pow] at bnd
      push_cast at bnd
      have e := Real.log_lt_log (by positivity : (0:ℝ)<129^29)
        (show (129:ℝ)^29 < (521/9)^35 by norm_num)
      rw [Real.log_pow,Real.log_pow] at e
      push_cast at e
      unfold difference
      linarith only [e,mul_le_mul_of_nonneg_left u sc.le, mul_le_mul_of_nonneg_left v sp.le,
        mul_le_mul_of_nonneg_left bnd tp.le, mul_le_mul_of_nonneg_right thi.le
          (Real.log_nonneg (by norm_num : (1:ℝ)≤129)),Real.log_nonneg (by norm_num : (1:ℝ)≤129)]
    obtain ⟨z,hz,e⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)≤256)
      (cont.mono (fun x hx => show 0 ≤ x from zero_le_one.trans hx.1)) ⟨lowSign,highSign⟩
    refine ⟨z,hz,e,?_,fun x hx => e.ge.trans_lt (grow z (zero_lt_one.trans hz.1) e.ge x hx)⟩
    intro x hx
    by_contra! h
    exact (grow x hx.1 h z hx.2).not_ge (e.le.trans h)
  have allm (m : ℕ) (hm : 3 ≤ m) :
      (∀ d : ℝ, 1 < d → sideOptimum d m - t * J_m (d^2) m (m/2) = contrast m (stretch d)) ∧
      ∃ z ∈ Ioo (1:ℝ) 256, contrast m z = 0 ∧
        (∀ x ∈ Ioo 0 z, contrast m x < 0) ∧ (∀ x > z, 0 < contrast m x) := by
    let k := if m%4=2 then m/2-1 else m/2
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    constructor
    · intro d hd
      have dp := zero_lt_one.trans hd
      have sq : (d^2-1)^2/d^2 = stretch d * (stretch d+4) := by
        unfold stretch
        field_simp
        ring
      have norm (x : ℝ) (k : ℕ) : J_m x m k = log (1+balance m k*stretch x) := rfl
      rw [sideOptimum,norm (d^2),show stretch (d^2) = stretch d * (stretch d+4) from sq]
      change _ = difference (balance m (m/2)) (balance m k) (stretch d)
      unfold k difference
      split_ifs <;> simp only [norm,balance]
      ring
    have l : m ≤ 3*k := by unfold k; split <;> omega
    have u : 3*k ≤ 2*m := by unfold k; split <;> omega
    have a : k ≤ m/2 := by unfold k; split <;> omega
    have b : k+m/2 ≤ m := by omega
    have l' : (m:ℝ) ≤ 3*k := by exact_mod_cast l
    have u' : 3*(k:ℝ) ≤ 2*m := by exact_mod_cast u
    have a' : (k:ℝ) ≤ ↑(m/2) := by exact_mod_cast a
    have b' : (k:ℝ)+↑(m/2) ≤ m := by exact_mod_cast b
    apply unique (balance m (m/2)) (balance m k)
    · rw [balance,le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg (sub_nonneg.mpr l') (sub_nonneg.mpr u')]
    · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr b')]
    · rw [balance,div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg ((m:ℝ)-2*↑(m/2))]
  refine ⟨allm,?_⟩
  have v154 : sideOptimum 154 3 < t*J_m (154^2) 3 1 := by
    have h := Real.log_lt_log (by positivity : (0:ℝ)<(2678/77)^99)
      (show (2678/77:ℝ)^99 < (62500883/11858)^41 by norm_num)
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    have lhs : sideOptimum 154 3 = log (2678/77) := by norm_num [sideOptimum,J_m]
    have rhs : J_m (154^2) 3 1 = log (62500883/11858) := by norm_num [J_m]
    rw [lhs,rhs]
    linarith only [h,mul_le_mul_of_nonneg_right tlo.le
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 62500883/11858))]
  have v155 : t*J_m (155^2) 3 1 < sideOptimum 155 3 := by
    have h := Real.log_lt_log (by positivity : (0:ℝ)<(128280153/24025)^99)
      (show (128280153/24025:ℝ)^99 < (48827/1395)^239 by norm_num)
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    have lhs : sideOptimum 155 3 = log (48827/1395) := by norm_num [sideOptimum,J_m]
    have rhs : J_m (155^2) 3 1 = log (128280153/24025) := by norm_num [J_m]
    rw [lhs,rhs]
    linarith only [h,mul_le_mul_of_nonneg_right thi.le
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 128280153/24025))]
  obtain ⟨eq,z,hz,zero,low,high⟩ := allm 3 (by decide)
  have inc (x y : ℝ) (x1 : 1 < x) (xy : x ≤ y) : stretch x ≤ stretch y := by
    have px := zero_lt_one.trans x1
    have py := px.trans_le xy
    have prod : 1 ≤ x*y := one_le_mul_of_one_le_of_one_le x1.le (x1.le.trans xy)
    unfold stretch
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr prod)]
  have left : stretch 154 < z := by
    have h : contrast 3 (stretch 154) < 0 := (eq 154 (by norm_num)).symm.trans_lt (sub_neg.mpr v154)
    by_contra! g
    rcases g.eq_or_lt with e|e
    · rw [← e,zero] at h; exact lt_irrefl _ h
    · exact h.not_ge (high _ e).le
  have right : z < stretch 155 := by
    have h : 0 < contrast 3 (stretch 155) := (sub_pos.mpr v155).trans_eq (eq 155 (by norm_num))
    by_contra! g
    rcases g.eq_or_lt with e|e
    · rw [e,zero] at h; exact lt_irrefl _ h
    · exact h.not_ge (low _ ⟨by norm_num [stretch],e⟩).le
  intro n hn
  have np : (1:ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt n 154 with a|a
  · have small := (inc n 154 np (by exact_mod_cast a)).trans_lt left
    have lt := low _ ⟨div_pos (sq_pos_of_pos (sub_pos.mpr np)) (zero_lt_one.trans np),small⟩
    have le : sideOptimum n 3 < t*J_m ((n:ℝ)^2) 3 1 := sub_neg.mp ((eq n np).trans_lt lt)
    exact ⟨iff_of_true le a,iff_of_false le.not_gt (by omega)⟩
  · have big := right.trans_le (inc 155 n (by norm_num) (by exact_mod_cast (show 155 ≤ n by omega)))
    have gt := high _ big
    have le : t*J_m ((n:ℝ)^2) 3 1 < sideOptimum n 3 := sub_pos.mp (gt.trans_eq (eq n np).symm)
    exact ⟨iff_of_false le.not_gt a.not_ge,iff_of_true le (by omega)⟩

namespace Internal

/-! ## Price sections and integer certificates -/

abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def num (x : Code) : Fin 6 → ℕ :=
  ![x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2]

def oneSum (x : Code) := x.1+x.2.1+x.2.2.1+x.2.2.2.1

def twoSum (x : Code) := x.2.2.2.2.1+x.2.2.2.2.2

def corners : List Code :=
  [(0,0,0,0,0,0),
   (0,0,1,1,0,1),(0,1,1,0,1,0),(1,1,0,0,0,1),(1,0,0,1,1,0),
   (1,1,1,1,0,0),
   (0,1,0,1,1,1),(1,0,1,0,1,1),
   (0,1,1,1,1,1),(1,0,1,1,1,1),(1,1,0,1,1,1),(1,1,1,0,1,1),
   (1,1,1,1,0,2),(1,1,1,1,2,0),(1,1,1,1,2,2)]

def tag (x : Code) :=
  if oneSum x = 0 then 0 else if oneSum x = 2 then (if twoSum x = 1 then 1 else 3)
  else if oneSum x = 3 then 4 else if twoSum x = 0 then 2 else if twoSum x = 2 then 5 else 6

def singles (k : ℕ) := if k=0 then 0 else if k=1 ∨ k=3 then 2 else if k=4 then 3 else 4

def doubles (k : ℕ) := if k=0 ∨ k=2 then 0 else if k=1 then 1 else if k=6 then 4 else 2

noncomputable def grade (k : ℕ) := s*singles k+t*doubles k

def lo (k : ℕ) := 585786*singles k+828426*doubles k

def hi (k : ℕ) := 585787*singles k+828428*doubles k

def stepR (k i j : ℕ) := 128*(hi k-lo i)/(lo j-lo i)+1

def stepL (k i j : ℕ) := 128*(hi j-lo k)/(hi j-hi i)+1

def notch (k i j a b : ℕ) :=
  if a ≤ b then 128*a+stepR k i j*(b-a) else 128*b+stepL k i j*(a-b)

def bound (k : ℕ) (x y : Code) : Code :=
  let f := notch k (tag x) (tag y)
  (f x.1 y.1,f x.2.1 y.2.1,f x.2.2.1 y.2.2.1,f x.2.2.2.1 y.2.2.2.1,
    f x.2.2.2.2.1 y.2.2.2.2.1,f x.2.2.2.2.2 y.2.2.2.2.2)

noncomputable def point (x : Code) : CutProfile := fun i => num x i

noncomputable def scale (l : ℝ) (x : CutProfile) : CutProfile := fun i => l*x i

def Cover (x : CutProfile) (n : Code) := ∀ i, 128*x i ≤ num n i

def Section (k : ℕ) (x : CutProfile) :=
  cutPrice squareWeights x = grade k ∧ (∀ i : Fin 6, x i ≤ if i.val < 4 then 1 else grade k) ∧
  ((∃ a ∈ corners, tag a=k ∧ x=point a) ∨
   ∃ a ∈ corners, ∃ b ∈ corners, tag a < k ∧ k < tag b ∧ Cover x (bound k a b))

abbrev Tri (a b r : ℕ) := a ≤ b+r ∧ b ≤ a+r ∧ r ≤ a+b

def checkCorner (a b c d u v : ℕ) :=
  decide (Tri a b u ∧ Tri c d u) && decide (Tri b c v ∧ Tri d a v) &&
  decide (a=1 → b=1 → c=1 → d=1 → u ≠ 1 ∧ v ≠ 1)

def checkStep (i k j : ℕ) :=
  let r := stepR k i j
  let l := stepL k i j
  decide (r ≤ 128 ∧ l ≤ 128) &&
  decide (128*hi k ≤ (128-r)*lo i+r*lo j) &&
  decide ((128-l)*hi j+l*hi i ≤ 128*lo k)

noncomputable def bands (x : CutProfile) := x 4+x 5

noncomputable def bill (D A B : ℝ) (x : CutProfile) :=
  s*siteSum (fun i => exp (D*x i))/A + t*bands (fun i => exp (D*x i))/B

def anchor (j : ℕ) := if j=0 then 2 else if j=1 then 3 else if j=2 then 4 else 172

def pivot (k j : ℕ) : ℕ × ℕ :=
  if k=2 then
    if j=0 then (1582,1604) else if j=1 then (2160,2235) else if j=2 then (2738,2890) else
    if j=3 then (87273,208966) else if j=4 then (115555,139645) else (101100,175200)
  else if k=3 then
    if j=0 then (1672,1841) else if j=1 then (2297,2887) else if j=2 then (2900,4093)
    else (101542,654360)
  else
    if j=0 then (1816,2148) else if j=1 then (2594,3779) else if j=2 then (3343,5863)
    else (106088,3317224)

def charge (k j : ℕ) (v : Bool) : ℕ :=
  if k=2 ∧ j=3 ∧ v=true then 120
  else if k=2 ∧ j=4 then (if v then 70 else 85)
  else 80

noncomputable def A (k j : ℕ) := ((pivot k j).1:ℝ)/1000

noncomputable def B (k j : ℕ) := ((pivot k j).2:ℝ)/1000

def Middle (k : ℕ) := 2 ≤ k ∧ k ≤ 4

def Pure (k : ℕ) (x : CutProfile) := ∃ a ∈ corners, tag a=k ∧ x=point a

def Screen (k : ℕ) (x : CutProfile) :=
  ((k=0 ∨ k=6) → Pure k x) ∧
  (k=1 → Pure k x ∨ bill (log 32) 1 1 x ≤ 25) ∧
  (k=5 → Pure k x ∨
    bill (log 2) 2 (5/2) x ≤ 19/10 ∧ bill (log 3) 3 (9/2) x ≤ 9/5) ∧
  (Middle k → ∃ v : Bool, ∀ j : ℕ, j < 6 →
    bill (log (anchor j)) (A k j) (B k j) x ≤ (charge k j v:ℝ)/40)

def root (d : ℕ) : ℕ :=
  if d=2 then 1005429902 else if d=3 then 1008619848 else if d=4 then 1010889287
  else if d=32 then 1027445950 else 1041034365

def tick (d n : ℕ) := 100000*(root d)^n / (1000000000^n)+1

def rent (d a b n : ℕ) (x : Code) : Bool :=
  let z := tick d
  let U := z x.1 + z x.2.1 + z x.2.2.1 + z x.2.2.2.1
  let V := z x.2.2.2.2.1 + z x.2.2.2.2.2
  decide (40*29*(70*b*U+99*a*V) ≤ n*100*99*70*a*b)

def verifyMid (k : ℕ) (v : Bool) (x : Code) :=
  (List.range 6).all fun j =>
    rent (anchor j) (pivot k j).1 (pivot k j).2 (charge k j v) x

def scaled (x : Code) : Code :=
  (128*x.1,128*x.2.1,128*x.2.2.1,128*x.2.2.2.1,128*x.2.2.2.2.1,128*x.2.2.2.2.2)

def vertices : Bool :=
  corners.all fun x =>
    if 2 ≤ tag x ∧ tag x ≤ 4 then verifyMid (tag x) true (scaled x) else true

def slices : Bool :=
  corners.all fun x => corners.all fun y => (List.range 7).all fun k =>
    if tag x < k ∧ k < tag y then
      let c := bound k x y
      if k=1 then rent 32 1000 1000 1000 c
      else if k=5 then rent 2 2000 2500 76 c && rent 3 3000 4500 72 c
      else decide (2 ≤ k ∧ k ≤ 4) && verifyMid k false c
    else true

noncomputable def floorRatio (D : ℝ) := ((2*D^2+1)*(D^2+2))/(9*D^2)

noncomputable def cut (m : ℕ) : ℝ := if m=3 then 2/9 else 6/25

noncomputable def coefficient (k j : ℕ) : ℝ := if k=2 ∧ j=5 then 6/25 else 2/9

noncomputable def limit (k j : ℕ) :=
  let D := (anchor j:ℝ)
  if j < 2 then t*log (floorRatio D) else t*log (coefficient k j * D^2)

def fits (a b c d : ℕ) :=
  decide (a^58*b^82 ≤ c^58*d^82) && decide (a^41*b^58 ≤ c^41*d^58)

def ratioN (k j : ℕ) :=
  let d := anchor j
  if j < 2 then (2*d^2+1)*(d^2+2) else if k=2 ∧ j=5 then 6*d^2 else 2*d^2

def ratioD (k j : ℕ) :=
  if j < 2 then 9*(anchor j)^2 else if k=2 ∧ j=5 then 25 else 9

def audit (k j : ℕ) :=
  let d := anchor j
  let a := (pivot k j).1
  let b := (pivot k j).2
  decide (0 < d ∧ 0 < a ∧ 0 < b) && decide (0 < ratioN k j ∧ 0 < ratioD k j) &&
  fits (a^4) (b^2*ratioD k j) (1000^4*d^singles k) (1000^2*d^doubles k*ratioN k j)

def checkSmall (d : ℕ) :=
  fits ((d+1)^4) ((d+1)^2*(9*d^2)) ((4*d)^2) ((4*d)*((2*d^2+1)*(d^2+2)))

def checkTop (u v : ℕ) := fits (v^2) 172 ((u*172)^2) 1

noncomputable def scaledRows {m : ℕ} (L : ℝ) (X : Fin m → CutProfile) : Fin m → CutProfile :=
  fun j => scale L (X j)

noncomputable def net {m : ℕ} (k : ℕ) (L : ℝ) (X : Fin m → CutProfile) :=
  cutPrice squareWeights (stack (scaledRows L X))-2*log m-grade k*L

def Screening : Prop :=
  ∀ k : ℕ, k < 7 → ∀ x : CutProfile, Section k x → Screen k x

def Prices : Prop :=
  ((∀ k j : ℕ, Middle k → j < 6 → 0 < A k j ∧ 0 < B k j ∧
        4*s*log (A k j)+2*t*log (B k j)-grade k*log (anchor j) ≤ limit k j) ∧
    (∀ d : ℕ, 2 ≤ d → d < 32 → 2*log ((d+1:ℝ)/2)-log d ≤ t*log (floorRatio d)) ∧
    ∀ m : ℕ, t*log (cut m * 172^2) ≤ log (cut m * 172)) ∧
    (∀ (d : ℝ), 2 ≤ d → ∀ m : ℕ, 3 ≤ m →
    0 ≤ bestSquareExcess d m ∧ t*log (floorRatio d) ≤ bestSquareExcess d m ∧
    log (cut m*d) ≤ bestSquareExcess d m ∧ t*log (cut m*d^2) ≤ bestSquareExcess d m ∧
    2*log ((d+1)/2)-log d-2/(5*m) ≤ bestSquareExcess d m ∧
    t*(2*log ((d^2+1)/2)-log (d^2))-(if d=2 then 1 else 2)/(10*m) ≤ bestSquareExcess d m)

def Scaling : Prop :=
  ∀ (k m : ℕ) [NeZero m] (X : Fin m → CutProfile),
    (∀ L u v : ℝ, 0 < u → 0 < v →
      net k L X ≤ 4*s*log u+2*t*log v-grade k*L+((∑ j, bill L u v (X j))/m-2)) ∧
    (∀ a b u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 → net k (u*a+v*b) X ≤ u*net k a X+v*net k b X) ∧
    (1 ≤ grade k → (∀ j, Section k (X j)) → ∀ a b : ℝ, a ≤ b → net k b X ≤ net k a X+(b-a))

theorem square_price_sections (L : ℝ) (lp : 0 < L) :
    ∀ (m : ℕ) (X : Fin m → CutProfile), X ∈ Menu squareWeights L m →
      ∃ k : ℕ, k < 7 ∧ ∃ Y : Fin m → CutProfile, (∀ j, Section k (Y j)) ∧ X = fun j => scale L (Y j) := by
  have encode (x : CutProfile) (h : Corner L x) : ∃ a ∈ corners, x = scale L (point a) := by
    have edge {z : ℝ} (hz : z=0 ∨ z=L) : ∃ i : ℕ, i < 2 ∧ z = L*i := by
      rcases hz with h|h
      · exact ⟨0,by decide,by simp [h]⟩
      exact ⟨1,by decide,by simp [h]⟩
    have J_m {z : ℝ} (hz : z=0 ∨ z=L ∨ z=2*L) : ∃ i : ℕ, i < 3 ∧ z = L*i := by
      rcases hz with h|h|h
      · exact ⟨0,by decide,by simp [h]⟩
      · exact ⟨1,by decide,by simp [h]⟩
      exact ⟨2,by decide,by rw [h];push_cast;ring⟩
    obtain ⟨⟨_,p,q,r,t⟩,ha,hb,hc,hd,hu,hv,s⟩ := h
    obtain ⟨a,pa,aa⟩ := edge ha
    obtain ⟨b,pb,bb⟩ := edge hb
    obtain ⟨c,pc,cc⟩ := edge hc
    obtain ⟨d,pd,dd⟩ := edge hd
    obtain ⟨u,pu,uu⟩ := J_m hu
    obtain ⟨v,pv,vv⟩ := J_m hv
    have tri {i j k : ℕ} {g h z : ℝ} (a : g = L*i) (b : h = L*j) (c : z = L*k)
        (face : Face g h z) : Tri i j k := by
      obtain ⟨lo,hi⟩ := abs_le.mp face.1
      have toInt (x y z : ℕ) (le : L*x ≤ L*y+L*z) : x ≤ y+z := by
        rw [← mul_add,← Nat.cast_add] at le
        exact Nat.cast_le.mp (le_of_mul_le_mul_left le lp)
      exact ⟨toInt _ _ _ (by linarith only [hi,a,b,c]),toInt _ _ _ (by linarith only [lo,a,b,c]),
        toInt _ _ _ (by linarith only [face.2,a,b,c])⟩
    have pass : checkCorner a b c d u v = true := by
      simp only [checkCorner,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨⟨tri aa bb uu p,tri cc dd uu q⟩,tri bb cc vv r,tri dd aa vv t⟩,?_⟩
      rintro rfl rfl rfl rfl
      simp only [Nat.cast_one,mul_one] at aa bb cc dd
      obtain ⟨e,f⟩ := s aa bb cc dd
      constructor
      · rintro rfl
        norm_num at uu
        rcases e with e|e <;> linarith only [e,uu,lp]
      rintro rfl
      norm_num at vv
      rcases f with f|f <;> linarith only [f,vv,lp]
    let step := fun a b c d u v : ℕ => !(checkCorner a b c d u v) || decide ((a,b,c,d,u,v) ∈ corners)
    have key : (List.range 2).all (fun a => (List.range 2).all fun b =>
        (List.range 2).all fun c => (List.range 2).all fun d =>
        (List.range 3).all fun u => (List.range 3).all fun v => step a b c d u v) = true := by
      unfold step
      decide
    have axis (n a : ℕ) (ha : a < n) (f : ℕ → Bool) (all : (List.range n).all f = true) :
        f a = true := List.all_eq_true.mp all a (List.mem_range.mpr ha)
    have yes := axis _ v pv _ (axis _ u pu _ (axis _ d pd _ (axis _ c pc _ (axis _ b pb _ (axis _ a pa _ key)))))
    simp only [step,pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] at yes
    refine ⟨(a,b,c,d,u,v),yes,?_⟩
    funext i
    fin_cases i
    · exact aa
    · exact bb
    · exact cc
    · exact dd
    · exact uu
    exact vv
  have tl : 414213/1000000 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1414213/1000000)).mpr
      (by norm_num : (1414213/1000000:ℝ)^2 < 2)]
  have th : t ≤ 414214/1000000 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) ≤ 1414214/1000000)).mpr (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have tp : 0 < t := by linarith only [tl]
  have sp : 0 < s := by linarith only [law,th]
  have limits (i : ℕ) : (lo i:ℝ) ≤ 2000000*grade i ∧ 2000000*grade i ≤ hi i := by
    have a := Nat.cast_nonneg (α := ℝ) (singles i)
    have b := Nat.cast_nonneg (α := ℝ) (doubles i)
    unfold lo hi grade
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_right tl b,
        mul_le_mul_of_nonneg_right (show 585786/2000000 ≤ s by linarith only [law,th]) a]
    linarith only [mul_le_mul_of_nonneg_right th b,
      mul_le_mul_of_nonneg_right (show s ≤ 585787/2000000 by linarith only [law,tl]) a]
  have rise {i j : ℕ} (lt : i < j) (cap : j < 7) : grade i < grade j := by
    have z : (List.range 7).all (fun i => (List.range 7).all fun j =>
        decide (i < j → hi i < lo j)) = true := by decide
    have h := List.all_eq_true.mp (List.all_eq_true.mp z i (List.mem_range.mpr (lt.trans cap)))
      j (List.mem_range.mpr cap)
    have b : (hi i:ℝ) < lo j := Nat.cast_lt.mpr (of_decide_eq_true h lt)
    linarith only [(limits i).2,(limits j).1,b]
  have record (a : Code) (ha : a ∈ corners) :
      tag a < 7 ∧ cutPrice squareWeights (point a) = grade (tag a) ∧
      ∀ i : Fin 6, point a i ≤ if i.val < 4 then 1 else grade (tag a) := by
    have table : corners.all (fun z => decide (tag z < 7 ∧ singles (tag z) = oneSum z ∧
          doubles (tag z) = twoSum z) &&
        (List.range 6).all fun i =>
          let v := if h : i < 6 then num z ⟨i,h⟩ else 0
          if i<4 then decide (v ≤ 1) else decide (2*v ≤ oneSum z ∧ v ≤ twoSum z)) = true := by decide
    have f := List.all_eq_true.mp table a ha
    simp only [Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨⟨it,e,r⟩,p⟩ := f
    refine ⟨it,?_,?_⟩
    · change s*a.1+s*a.2.1+s*a.2.2.1+s*a.2.2.2.1+t*a.2.2.2.2.1+t*a.2.2.2.2.2=_
      rw [grade,e,r,oneSum,twoSum]
      push_cast
      ring
    intro i
    have h := List.all_eq_true.mp p i.val (List.mem_range.mpr i.isLt)
    simp only [dite_eq_left i.isLt,Fin.eta] at h
    change (num a i:ℝ) ≤ _
    split_ifs at h ⊢
    · exact_mod_cast of_decide_eq_true h
    obtain ⟨l,m⟩ := of_decide_eq_true h
    rw [grade,e,r]
    have l' : 2*(num a i:ℝ) ≤ oneSum a := by exact_mod_cast l
    linarith only [mul_le_mul_of_nonneg_left l' sp.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m : (num a i:ℝ) ≤ twoSum a) tp.le,
      congrArg (· * (num a i:ℝ)) law]
  have cert (i k j : ℕ) (ik : i < k) (kj : k < j) (cap : j < 7) : checkStep i k j = true := by
    have a : (List.range 7).all (fun x => (List.range 7).all fun y =>
        (List.range 7).all fun z => if x < y ∧ y < z then checkStep x y z else true) = true := by decide
    have b := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp a i
      (List.mem_range.mpr (ik.trans (kj.trans cap)))) k (List.mem_range.mpr (kj.trans cap))) j
      (List.mem_range.mpr cap)
    simpa only [ite_eq_left (show i < k ∧ k < j from ⟨ik,kj⟩)] using b
  have split (i k j : ℕ) (ik : i < k) (kj : k < j) (cap : j < 7) (u : ℝ)
      (eq : (1-u)*grade i+u*grade j = grade k) :
      128*u ≤ stepR k i j ∧ 128*(1-u) ≤ stepL k i j := by
    have v := cert i k j ik kj cap
    simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨⟨mr,ml⟩,high⟩,low⟩ := v
    have g := sub_pos.mpr (rise (ik.trans kj) cap)
    let r : ℝ := stepR k i j
    let l : ℝ := stepL k i j
    have rp : 0 ≤ r := Nat.cast_nonneg _
    have r' : 0 ≤ 128-r := sub_nonneg.mpr (by unfold r;exact_mod_cast mr)
    have lp : 0 ≤ l := Nat.cast_nonneg _
    have l' : 0 ≤ 128-l := sub_nonneg.mpr (by unfold l;exact_mod_cast ml)
    have b : 128*(hi k:ℝ) ≤ (128-r)*lo i+r*lo j := by
      have z : ((128*hi k:ℕ):ℝ) ≤ (((128-stepR k i j)*lo i+stepR k i j*lo j:ℕ):ℝ) :=
        Nat.cast_le.mpr high
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub mr] at z
      push_cast at z
      exact z
    have a : (128-l)*hi j+l*hi i ≤ 128*(lo k:ℝ) := by
      have z : (((128-stepL k i j)*hi j+stepL k i j*hi i:ℕ):ℝ) ≤ ((128*lo k:ℕ):ℝ) :=
        Nat.cast_le.mpr low
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ml] at z
      push_cast at z
      exact z
    change 128*u ≤ r ∧ 128*(1-u) ≤ l
    constructor
    · apply le_of_mul_le_mul_right _ g
      linarith only [eq,b,(limits k).2,mul_le_mul_of_nonneg_left (limits i).1 r',
        mul_le_mul_of_nonneg_left (limits j).1 rp]
    apply le_of_mul_le_mul_right _ g
    linarith only [eq,a,(limits k).1,mul_le_mul_of_nonneg_left (limits i).2 lp,
      mul_le_mul_of_nonneg_left (limits j).2 l']
  have cover (i k j : ℕ) (ik : i < k) (kj : k < j) (cap : j < 7) (u : ℝ)
      (eq : (1-u)*grade i+u*grade j = grade k) (a b : ℕ) :
      128*((1-u)*a+u*b) ≤ (notch k i j a b:ℝ) := by
    obtain ⟨x,y⟩ := split i k j ik kj cap u eq
    unfold notch
    split
    next p =>
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub p]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right x (sub_nonneg.mpr (Nat.cast_le.mpr p :
        (a:ℝ) ≤ b))]
    next p =>
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (le_of_not_ge p)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right y (sub_nonneg.mpr
        (Nat.cast_le.mpr (le_of_not_ge p) : (b:ℝ) ≤ a))]
  have vertex (x : Code) (hx : x ∈ corners) (k : ℕ) (e : tag x=k) : Section k (point x) :=
    ⟨(record _ hx).2.1.trans (congrArg grade e),
      by rw [← e];exact (record _ hx).2.2,Or.inl ⟨x,hx,e,rfl⟩⟩
  have scaled (a : Code) (p : a ∈ corners) : cutPrice squareWeights (scale L (point a)) = L*grade (tag a) := by
    rw [← (record _ p).2.1]
    unfold cutPrice dot scale
    ring
  have sheet (a b : Code) (pa : a ∈ corners) (pb : b ∈ corners) (k : ℕ) (kt : k < 7)
      (lo : tag a ≤ k) (hi : k ≤ tag b) :
      ∃ x, Section k x ∧ slice squareWeights (scale L (point a)) (scale L (point b)) (L*grade k) = scale L x := by
    obtain ⟨_,ea,ua⟩ := record _ pa
    obtain ⟨bt,eb,ub⟩ := record _ pb
    unfold slice
    rw [scaled _ pa,scaled _ pb]
    rcases lo.eq_or_lt with e|e
    · refine ⟨point a,vertex _ pa _ e,?_⟩
      rw [e,sub_self,zero_div]
      funext i
      simp [blend]
    have lt := rise (e.trans_le hi) bt
    rcases hi.eq_or_lt with f|f
    · refine ⟨point b,vertex _ pb _ f.symm,?_⟩
      rw [f,div_self (sub_ne_zero.mpr (mul_lt_mul_of_pos_left lt lp).ne')]
      funext i
      simp [blend]
    let u := (grade k-grade (tag a))/(grade (tag b)-grade (tag a))
    have up : 0 ≤ u := div_nonneg (sub_nonneg.mpr (rise e kt).le) (sub_nonneg.mpr lt.le)
    have um : u ≤ 1 := (div_le_one (sub_pos.mpr lt)).mpr (sub_le_sub_right (rise f bt).le _)
    have eq : (1-u)*grade (tag a)+u*grade (tag b)=grade k := by
      linarith only [show u*(grade (tag b)-grade (tag a)) = grade k-grade (tag a) from
        div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
    have loss : (L*grade k-L*grade (tag a))/(L*grade (tag b)-L*grade (tag a)) = u := by
      rw [← mul_sub,← mul_sub,mul_div_mul_left _ _ lp.ne']
    rw [loss]
    refine ⟨blend (point a) (point b) u,⟨?_,?_,.inr ⟨a,pa,b,pb,e,f,?_⟩⟩,?_⟩
    · have lin : cutPrice squareWeights (blend (point a) (point b) u) =
          (1-u)*cutPrice squareWeights (point a)+u*cutPrice squareWeights (point b) := by
        unfold cutPrice dot blend
        ring
      rw [lin,ea,eb,eq]
    · intro i
      have h := add_le_add (mul_le_mul_of_nonneg_left (ua i) (sub_nonneg.mpr um))
        (mul_le_mul_of_nonneg_left (ub i) up)
      unfold blend
      split_ifs at h ⊢ <;> linarith only [h,eq]
    · intro i
      have bnd := cover _ _ _ e f bt u eq (num a i) (num b i)
      fin_cases i <;> exact bnd
    funext i
    unfold scale blend
    ring
  intro m X inside
  obtain ⟨z,ze,y⟩ := inside
  obtain ⟨v,vv,rfl⟩ := encode _ ze
  have vk := (record _ vv).1
  have each (j : Fin m) : ∃ x, Section (tag v) x ∧ X j = scale L x := by
    obtain ⟨a,b,pa,pb,g,h,w⟩ := y j
    obtain ⟨l,la,rfl⟩ := encode _ pa
    obtain ⟨r,rb,rfl⟩ := encode _ pb
    rw [scaled _ la,scaled _ vv] at g
    rw [scaled _ vv,scaled _ rb] at h
    rw [w,scaled _ vv]
    apply sheet l r la rb (tag v) vk
    · exact le_of_not_gt fun e => g.not_gt (mul_lt_mul_of_pos_left (rise e (record _ la).1) lp)
    exact le_of_not_gt fun e => h.not_gt (mul_lt_mul_of_pos_left (rise e vk) lp)
  choose Y y w using each
  exact ⟨tag v,vk,Y,y,funext w⟩

theorem anchor_budgets :
    ∀ k : ℕ, k < 7 → ∀ x : CutProfile, Section k x → Screen k x := by
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t=1 := by unfold s; ring
  have sp : 0 < s := by linarith only [law,tu]
  have tp : 0 < t := by linarith only [tl]
  have sup : s ≤ 29/99 := by linarith only [law,tl]
  let bases : List ℕ := [2,3,4,32,172]
  have roots (d : ℕ) (p : d ∈ bases) : 1 ≤ d ∧ d*1000000000^128 ≤ root d ^ 128 := by
    have k : bases.all (fun d => decide (1 ≤ d ∧ d*1000000000^128 ≤ root d ^ 128)) = true := by
      unfold bases
      decide
    exact of_decide_eq_true (List.all_eq_true.mp k d p)
  have estimate (d n : ℕ) (h : d ∈ bases) (x : ℝ) (hx : 128*x ≤ n) :
      100000*exp (log d * x) ≤ tick d n := by
    let r := (root d:ℝ) / 1000000000
    have rp : 0 ≤ r := by unfold r; positivity
    obtain ⟨one,k⟩ := roots d h
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast one
    have check : (d:ℝ) ≤ r^128 := by
      unfold r
      rw [div_pow,le_div_iff₀ (by positivity)]
      exact_mod_cast k
    have first : exp (log d * x) ≤ r^n := by
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (pow_nonneg rp n) (by decide : (128:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul,← pow_mul,Nat.mul_comm n, pow_mul]
      apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) check n)
      rw [← Real.exp_log (zero_lt_one.trans_le hd) |> congrArg (· ^ n), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hx (Real.log_nonneg hd)]
    apply le_trans (mul_le_mul_of_nonneg_left first (by norm_num))
    have z : 100000*root d^n ≤ 1000000000^n * tick d n :=
      (Nat.lt_mul_div_succ _ (by positivity : (0:ℕ) < 1000000000^n)).le
    unfold r
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (tick d n:ℝ)]
    exact_mod_cast z
  have chargeAt (d a b n : ℕ) (v : Code) (x : CutProfile) (d0 : d ∈ bases)
      (ap : 0 < a) (bp : 0 < b) (cv : Cover x v) (ok : rent d a b n v = true) :
      bill (log d) (a/1000) (b/1000) x ≤ (n:ℝ)/40 := by
    let z := tick d
    let U := z v.1+z v.2.1+z v.2.2.1+z v.2.2.2.1
    let V := z v.2.2.2.2.1+z v.2.2.2.2.2
    let y := fun i => exp (log d*x i)
    have item (i) := estimate d _ d0 _ (cv i)
    have site : 100000*siteSum y ≤ U := by
      unfold siteSum
      rw [mul_add,mul_add,mul_add]
      unfold U
      push_cast
      exact add_le_add (add_le_add (add_le_add (item 0) (item 1)) (item 2)) (item 3)
    have J_m : 100000*bands y ≤ V := by
      unfold bands V
      rw [mul_add,Nat.cast_add]
      exact add_le_add (item 4) (item 5)
    have f : s*siteSum y ≤ 29/99*((U:ℝ)/100000) :=
      mul_le_mul sup (by linarith only [site]) (by unfold siteSum y;positivity) (by norm_num)
    have g : t*bands y ≤ 29/70*((V:ℝ)/100000) :=
      mul_le_mul tu (by linarith only [J_m]) (by unfold bands y;positivity) (by norm_num)
    have np : 40*29*(70*b*U+99*a*V) ≤ n*100*99*70*a*b := of_decide_eq_true ok
    have z' : 40*29*(70*(b:ℝ)*U+99*a*V) ≤ (n:ℝ)*100*99*70*a*b := by exact_mod_cast np
    refine (add_le_add (div_le_div_of_nonneg_right f (by positivity : (0:ℝ) ≤ a/1000))
      (div_le_div_of_nonneg_right g (by positivity : (0:ℝ) ≤ b/1000))).trans ?_
    field_simp
    linarith only [z']
  have test (k : ℕ) (m : Middle k) (v : Bool) (y : Code) (x : CutProfile)
      (cv : Cover x y) (ok : verifyMid k v y = true) :
      ∀ j : ℕ, j < 6 → bill (log (anchor j)) (A k j) (B k j) x ≤ (charge k j v:ℝ)/40 := by
    intro j h
    have row := List.all_eq_true.mp ok j (List.mem_range.mpr h)
    have data : ([2,3,4] : List ℕ).all (fun k => (List.range 6).all fun j =>
        decide (anchor j ∈ bases) && decide (0 < (pivot k j).1 ∧ 0 < (pivot k j).2)) = true := by
      unfold bases
      decide
    have e := List.all_eq_true.mp
      (List.all_eq_true.mp data k (by unfold Middle at m;simp;omega)) j (List.mem_range.mpr h)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact chargeAt _ _ _ _ y x e.1 e.2.1 e.2.2 cv row
  have table : vertices = true ∧ slices = true := by decide
  intro k hk x hx
  rcases hx.2.2 with ⟨a,p,rfl,rfl⟩|⟨a,pa,b,pb,u,v,cv⟩
  · have g : Pure (tag a) (point a) := ⟨a,p,rfl,rfl⟩
    refine ⟨fun _ => g,fun _ => .inl g,fun _ => .inl g,?_⟩
    intro m
    have r := List.all_eq_true.mp table.1 _ p
    change (if 2 ≤ tag a ∧ tag a ≤ 4 then verifyMid (tag a) true (scaled a) else true) = true at r
    rw [ite_eq_left (show 2 ≤ tag a ∧ tag a ≤ 4 from m)] at r
    refine ⟨true,test _ m true _ _ ?_ r⟩
    intro i
    fin_cases i <;> simp [point,num,scaled]
  have r := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table.2 a pa) b pb) k (List.mem_range.mpr hk)
  rw [ite_eq_left (show tag a < k ∧ k < tag b from ⟨u,v⟩)] at r
  dsimp only at r
  split at r
  next e =>
    have f := chargeAt _ _ _ _ _ _ (by unfold bases;decide : (32:ℕ) ∈ bases)
      (by decide : 0 < (1000:ℕ)) (by decide : 0 < (1000:ℕ)) cv r
    norm_num at f
    refine ⟨by omega,fun _ => .inr f,by omega,?_⟩
    unfold Middle
    omega
  next ne =>
    split at r
    next e =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp r
      have f := chargeAt 2 2000 2500 76 _ _ (by unfold bases;decide) (by decide) (by decide) cv a
      have g := chargeAt 3 3000 4500 72 _ _ (by unfold bases;decide) (by decide) (by decide) cv b
      norm_num at f g
      refine ⟨by omega,by omega,fun _ => .inr ⟨f,g⟩,?_⟩
      unfold Middle
      omega
    next neq =>
      obtain ⟨p,t⟩ := Bool.and_eq_true_iff.mp r
      have h : 2 ≤ k ∧ k ≤ 4 := of_decide_eq_true p
      exact ⟨by omega,by omega,by omega,fun m => ⟨false,test _ m false _ _ cv t⟩⟩

theorem support_and_rounding :
    ((∀ k j : ℕ, Middle k → j < 6 → 0 < A k j ∧ 0 < B k j ∧
        4*s*log (A k j)+2*t*log (B k j)-grade k*log (anchor j) ≤ limit k j) ∧
    (∀ d : ℕ, 2 ≤ d → d < 32 → 2*log ((d+1:ℝ)/2)-log d ≤ t*log (floorRatio d)) ∧
    ∀ m : ℕ, t*log (cut m * 172^2) ≤ log (cut m * 172)) ∧
    (∀ (d : ℝ), 2 ≤ d → ∀ m : ℕ, 3 ≤ m →
    0 ≤ bestSquareExcess d m ∧ t*log (floorRatio d) ≤ bestSquareExcess d m ∧
    log (cut m*d) ≤ bestSquareExcess d m ∧ t*log (cut m*d^2) ≤ bestSquareExcess d m ∧
    2*log ((d+1)/2)-log d-2/(5*m) ≤ bestSquareExcess d m ∧
    t*(2*log ((d^2+1)/2)-log (d^2))-(if d=2 then 1 else 2)/(10*m) ≤ bestSquareExcess d m) := by
  constructor
  ·
    have tl : 41/99 ≤ t := by
      unfold t
      linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
    have tu : t ≤ 29/70 := by
      unfold t
      linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
        (by norm_num)]
    have law : 2*s+t=1 := by unfold s; ring
    have clear (a b c d : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (dp : 0 < d)
        (ok : fits a b c d = true) :
        s*(log a-log c)+t*(log b-log d) ≤ 0 := by
      have lemma1 (i j : ℕ) (p : a^i*b^j ≤ c^i*d^j) :
          i*log a+j*log b ≤ i*log c+j*log d := by
        have e := Real.log_le_log (by positivity)
          (show (a:ℝ)^i*b^j ≤ (c:ℝ)^i*d^j by exact_mod_cast p)
        rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
          Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at e
        exact e
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
      have i := lemma1 _ _ ok.1
      have j := lemma1 _ _ ok.2
      norm_num only [Nat.cast_ofNat] at i j
      unfold s
      rcases le_total (log a+2*log d) (log c+2*log b) with h|h
      · linarith only [j,mul_le_mul_of_nonneg_right tu (sub_nonneg.mpr h)]
      linarith only [i,mul_le_mul_of_nonneg_right tl (sub_nonneg.mpr h)]
    have anchorCap (k j : ℕ) (m : Middle k) (h : j < 6) :
        0 < A k j ∧ 0 < B k j ∧
        4*s*log (A k j)+2*t*log (B k j)-grade k*log (anchor j) ≤ limit k j := by
      have all : ([2,3,4] : List ℕ).all (fun k => (List.range 6).all (audit k)) = true := by decide
      have one := List.all_eq_true.mp (List.all_eq_true.mp all k (by unfold Middle at m;simp;omega)) j
        (List.mem_range.mpr h)
      simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at one
      obtain ⟨⟨⟨dp,ap,bp⟩,np,cp⟩,test⟩ := one
      have hi := clear ((pivot k j).1^4) ((pivot k j).2^2*ratioD k j)
        (1000^4*anchor j^singles k) (1000^2*anchor j^doubles k*ratioN k j)
        (by positivity) (by positivity) (by positivity) (by positivity) test
      have r : limit k j = t*log ((ratioN k j:ℝ)/ratioD k j) := by
        unfold limit coefficient floorRatio ratioN ratioD
        dsimp only
        split_ifs <;> push_cast <;> first | rfl | congr 2;ring
      refine ⟨by unfold A; positivity,by unfold B;positivity,?_⟩
      rw [r,Real.log_div (by positivity) (by positivity),A,B,grade,
        Real.log_div (by positivity) (by norm_num),Real.log_div (by positivity) (by norm_num)]
      push_cast at hi
      repeat' rw [Real.log_mul (by positivity) (by positivity)] at hi
      simp only [Real.log_pow,Nat.cast_ofNat] at hi
      rw [show log 1000000000000 = 4*log 1000 by
        rw [show (1000000000000:ℝ)=1000^4 by norm_num,Real.log_pow];norm_num,
        show log 1000000 = 2*log 1000 by
          rw [show (1000000:ℝ)=1000^2 by norm_num,Real.log_pow];norm_num] at hi
      linarith only [hi]
    have small (d : ℕ) (p : 2 ≤ d) (h : d < 32) :
        2*log ((d+1:ℝ)/2)-log d ≤ t*log (floorRatio d) := by
      have all : (List.range 32).all (fun d => if 2 ≤ d then checkSmall d else true) = true := by decide
      have e := List.all_eq_true.mp all _ (List.mem_range.mpr h)
      rw [ite_eq_left p] at e
      have dp : 0 < d := by omega
      have hi := clear ((d+1)^4) ((d+1)^2*(9*d^2)) ((4*d)^2) ((4*d)*((2*d^2+1)*(d^2+2)))
        (by positivity) (by positivity) (by positivity) (by positivity) e
      push_cast at hi
      repeat' rw [Real.log_mul (by positivity) (by positivity)] at hi
      simp only [Real.log_pow,Nat.cast_ofNat] at hi
      have four : log 4 = 2*log 2 := by
        rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num),two_mul]
      rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),four] at hi
      rw [floorRatio,Real.log_div (by positivity) (by norm_num),
        Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity : (9:ℝ) ≠ 0) (by positivity), Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      unfold s at hi
      linarith only [hi]
    have top (m : ℕ) : t*log (cut m * 172^2) ≤ log (cut m * 172) := by
      have pin (u v : ℕ) (p : 0 < u) (q : 0 < v) (z : checkTop u v = true) :
          t*log ((u:ℝ)/v * 172^2) ≤ log ((u:ℝ)/v * 172) := by
        have ok := clear (v^2) 172 ((u*172)^2) 1 (by positivity) (by decide) (by positivity) (by decide) z
        rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),Real.log_pow]
        push_cast at ok
        rw [Real.log_one,Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity)] at ok
        norm_num only [Nat.cast_ofNat] at ok ⊢
        unfold s at ok
        linarith only [ok]
      unfold cut
      split
      · simpa only [Nat.cast_ofNat] using pin 2 9 (by decide) (by decide) (by decide)
      simpa only [Nat.cast_ofNat] using pin 6 25 (by decide) (by decide) (by decide)
    exact ⟨anchorCap,small,top⟩
  intro d hd m hm
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t=1 := by unfold s; ring
  have sp : 0 < s := by linarith only [law,tu]
  have tp : 0 < t := by linarith only [tl]
  let M := (m:ℝ)
  let h := m/2
  have dp : 0 < d := by linarith only [hd]
  have mp : (3:ℝ) ≤ M := by unfold M; exact_mod_cast hm
  have pm : 0 < M := by linarith only [mp]
  have pd : 0 < d^2 := by positivity
  have lb : 2/9 ≤ cut m := by unfold cut;split <;> norm_num
  have kp : 0 < cut m := by linarith only [lb]
  let w (k : ℕ) := (k:ℝ)*(M-k)/M^2
  let val (u : ℝ) (k : ℕ) := 1+w k*((u-1)^2/u)
  have split : (M=2*h ∧ m%2=0) ∨ (M=2*h+1 ∧ m%2=1) := by
    by_cases p : m%2=0
    · exact .inl ⟨by unfold M h;exact_mod_cast (show m=2*(m/2) by omega),p⟩
    exact .inr ⟨by unfold M h;exact_mod_cast (show m=2*(m/2)+1 by omega),by omega⟩
  have hp : 1 ≤ h := by unfold h;omega
  have sr (k : ℕ) : w k ≤ 1/4 := (div_le_iff₀ (sq_pos_of_pos pm)).mpr
    (by linarith only [sq_nonneg (M-2*k)])
  have even (e : m%2=0) : w h = 1/4 := by
    have f := split.resolve_right (by omega)
    apply (div_eq_iff (sq_pos_of_pos pm).ne').mpr
    rw [f.1]
    ring
  have middle : cut m ≤ w h := by
    rcases split with i|i
    · rw [even i.2]
      unfold cut
      split <;> norm_num
    have e : (h:ℝ)*(M-h) = (M^2-1)/4 := by rw [i.1]; ring
    rw [show w h = (M^2-1)/4 / M^2 by unfold w;rw [e],le_div_iff₀ (sq_pos_of_pos pm)]
    unfold cut
    split
    next k => rw [show M=3 by unfold M;rw [k];norm_num];norm_num
    next k =>
      have ge : (5:ℝ) ≤ M := by unfold M;exact_mod_cast (show 5 ≤ m by omega)
      linarith only [pow_le_pow_left₀ (by norm_num) ge 2]
  have prev (e : m%4=2) : 2/9 ≤ w (h-1) := by
    have eq : M = 2*h := (split.resolve_right (by omega)).1
    have mg : (6:ℝ) ≤ M := by unfold M; exact_mod_cast (show 6 ≤ m by omega)
    have ex : ((h-1:ℕ):ℝ)*(M-((h-1:ℕ):ℝ)) = (M^2-4)/4 := by
      rw [eq,Nat.cast_sub hp,Nat.cast_one]
      ring
    unfold w
    rw [ex,le_div_iff₀ (sq_pos_of_pos pm)]
    linarith only [pow_le_pow_left₀ (by norm_num) mg 2]
  have lower (u : ℝ) (up : 0 < u) (k : ℕ) (x : ℝ) (xp : 0 < x) (h : x ≤ w k) :
      log (x*u) ≤ J_m u m k := by
    apply Real.log_le_log (mul_pos xp up)
    change x*u ≤ val u k
    have c : 0 ≤ 1-2*w k := by linarith only [sr k]
    calc
      _ ≤ w k*u := mul_le_mul_of_nonneg_right h up.le
      _ ≤ val u k := by
        unfold val
        field_simp
        linarith only [mul_nonneg c up.le,xp,h]
  have gain : log (cut m*d) ≤ sideOptimum d m := by
    unfold sideOptimum
    split
    next e =>
      have a := lower d dp (h-1) (2/9) (by norm_num) (prev e)
      have b := lower d dp h (1/4) (by norm_num) (even (by omega)).ge
      have p : (6/25:ℝ)^3 ≤ (2/9)*(1/4)^2 := by norm_num
      have z := Real.log_le_log (by positivity) p
      rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at z
      norm_num only [Nat.cast_ofNat] at z
      have f := Real.log_le_log (by norm_num : (0:ℝ)<2/9) (by norm_num : (2/9:ℝ)≤1/4)
      unfold cut
      rw [ite_eq_right (show m≠3 by omega),Real.log_mul (by norm_num) dp.ne']
      rw [Real.log_mul (by norm_num) dp.ne'] at a b
      linarith only [z,mul_le_mul_of_nonneg_left a sp.le,
        mul_le_mul_of_nonneg_left b (show 0 ≤ 1-s by linarith only [tl,law]),
        mul_le_mul_of_nonneg_right (show s ≤ 1/3 by linarith only [tl,law]) (sub_nonneg.mpr f)]
    exact lower _ dp _ _ kp middle
  have narrow : t*log (floorRatio d) ≤ t*J_m (d^2) m h := by
    apply mul_le_mul_of_nonneg_left _ tp.le
    apply Real.log_le_log (by unfold floorRatio;positivity)
    change floorRatio d ≤ val (d^2) h
    have e : floorRatio d = 1+(2/9)*((d^2-1)^2/d^2) := by unfold floorRatio;field_simp;ring
    rw [e]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (lb.trans middle) (by positivity)) _
  have msq : 9 ≤ M^2 := by linarith only [pow_le_pow_left₀ (by norm_num) mp 2]
  have loss (u : ℝ) (up : 0 < u) (k : ℕ) (r : ℝ) (small : r < M^2)
      (slack : (u-1)^2*(M-2*k)^2 ≤ r*(u+1)^2) :
      2*log ((u+1)/2)-log u - J_m u m k ≤ r/(M^2-r) := by
    let H := ((u+1)/2)^2/u
    have hp : 0 < H := by unfold H; positivity
    have below : H*(M^2-r) ≤ val u k*M^2 := by
      unfold H val w
      field_simp
      linarith only [slack]
    have vp : 0 < val u k := pos_of_mul_pos_left
      ((mul_pos hp (sub_pos.mpr small)).trans_le below) (sq_nonneg _)
    have ratio : H/val u k ≤ M^2/(M^2-r) := by
      rw [div_le_div_iff₀ vp (sub_pos.mpr small),mul_comm (M^2)]
      exact below
    have cap := Real.log_le_sub_one_of_pos (div_pos hp vp)
    have eq : M^2/(M^2-r)-1=r/(M^2-r) := by
      have e := sub_pos.mpr small
      field_simp
      ring
    have e := cap.trans ((sub_le_sub_right ratio 1).trans_eq eq)
    rw [Real.log_div hp.ne' vp.ne'] at e
    unfold H at e
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    exact e
  have count : (M-2*h)^2 ≤ 1 := by
    rcases split with e|e <;> rw [e.1] <;> ring_nf <;> norm_num
  have center (u : ℝ) (up : 0 < u) :
      2*log ((u+1)/2)-log u-J_m u m h ≤ 2/(5*M) := by
    have high : (u-1)^2*(M-2*h)^2 ≤ 1*(u+1)^2 := by
      linarith only [mul_le_mul_of_nonneg_left count (sq_nonneg (u-1)),up]
    apply le_trans (loss u up _ 1 (by linarith only [msq]) high)
    rw [div_le_div_iff₀ (by linarith only [msq]) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr mp) pm.le,mp]
  have sides : 2*log ((d+1)/2)-log d-2/(5*M) ≤ sideOptimum d m := by
    unfold sideOptimum
    split_ifs with e
    · have l : M=2*h := (split.resolve_right (by omega)).1
      have ge : 6 ≤ M := by unfold M;exact_mod_cast (show 6 ≤ m by omega)
      have h0 := loss d dp h 0 (by positivity) (by rw [l]; ring_nf; norm_num)
      have h1 := loss d dp (h-1) 4 (by linarith only [msq]) (by
        rw [l,Nat.cast_sub hp,Nat.cast_one]
        linarith only [dp])
      have u : s* (4/(M^2-4)) ≤ 2/(5*M) := by
        rw [← mul_div_assoc,div_le_div_iff₀ (by linarith only [msq]) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right (show s ≤ 3/10 by linarith only [law,tl]) pm.le,
          mul_nonneg (sub_nonneg.mpr ge) pm.le,ge]
      rw [zero_div] at h0
      linarith only [mul_le_mul_of_nonneg_left h1 sp.le,
        mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-s by linarith only [tl,law]),u]
    linarith only [center d dp]
  have matchBound :
      t*(2*log ((d^2+1)/2)-log (d^2))-(if d=2 then 1 else 2)/(10*M) ≤ t*J_m (d^2) m h := by
    split_ifs with e
    · have v := loss (d^2) pd h (9/25) (by linarith only [msq]) (by
        rw [e]
        linarith only [count])
      have u : t*((9/25)/(M^2-9/25)) ≤ 1/(10*M) := by
        rw [← mul_div_assoc,div_le_div_iff₀ (by linarith only [msq]) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right tu pm.le,mul_nonneg (sub_nonneg.mpr mp) pm.le,mp]
      linarith only [mul_le_mul_of_nonneg_left v tp.le,u]
    have u : t*(2/(5*M)) ≤ 2/(10*M) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right tu pm.le,pm]
    linarith only [mul_le_mul_of_nonneg_left (center (d^2) pd) tp.le,u]
  have high := mul_le_mul_of_nonneg_left (lower _ pd h _ kp middle) tp.le
  have zero : 0 ≤ t*log (floorRatio d) := by
    apply mul_nonneg tp.le
    apply Real.log_nonneg
    unfold floorRatio
    field_simp
    linarith only [sq_nonneg (d^2-1)]
  exact ⟨zero.trans (narrow.trans (le_max_right _ _)),narrow.trans (le_max_right _ _),
    gain.trans (le_max_left _ _),high.trans (le_max_right _ _),sides.trans (le_max_left _ _),
    matchBound.trans (le_max_right _ _)⟩

/-! ## Convexity in log scale and mixed layers -/

theorem stack_scaling (k m : ℕ) [NeZero m] (X : Fin m → CutProfile) :
    (∀ L u v : ℝ, 0 < u → 0 < v →
      net k L X ≤ 4*s*log u+2*t*log v-grade k*L+((∑ j, bill L u v (X j))/m-2)) ∧
    (∀ a b u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 → net k (u*a+v*b) X ≤ u*net k a X+v*net k b X) ∧
    (1 ≤ grade k → (∀ j, Section k (X j)) → ∀ a b : ℝ, a ≤ b → net k b X ≤ net k a X+(b-a)) := by
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t=1 := by unfold s; ring
  have sp : 0 < s := by linarith only [law,tu]
  have tp : 0 < t := by linarith only [tl]
  let T (L : ℝ) := stack (scaledRows L X)
  have packet (x : CutProfile) : cutPrice squareWeights x = s*(x 0+x 1+x 2+x 3)+t*(x 4+x 5) := by
    change s*x 0+s*x 1+s*x 2+s*x 3+t*x 4+t*x 5 = _
    ring
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have ps (L : ℝ) (i : Fin 6) : 0 < ∑ j, exp (L*X j i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have slope (L u v : ℝ) (up : 0 < u) (vp : 0 < v) :
      net k L X ≤ 4*s*log u+2*t*log v-grade k*L+((∑ j, bill L u v (X j))/m-2) := by
    let r (i : Fin 6) := ∑ j, exp (L*X j i)
    have sum : ∑ j, bill L u v (X j) = s*siteSum r/u + t*bands r/v := by
      simp only [bill,siteSum,bands,r,Finset.sum_add_distrib,← Finset.mul_sum,div_eq_mul_inv,
        ← Finset.sum_mul]
    have one (w : ℝ) (wp : 0 < w) (i) : T L i - log m - log w ≤ r i/w/m-1 := by
      have y := ps L i
      change 0 < r i at y
      have h := Real.log_le_sub_one_of_pos (div_pos (div_pos y wp) mp)
      rw [Real.log_div (div_pos y wp).ne' mp.ne',Real.log_div y.ne' wp.ne'] at h
      change log (r i) - log m-log w ≤ _
      linarith only [h]
    have a := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (one _ up 0) (one _ up 1))
      (add_le_add (one _ up 2) (one _ up 3))) sp.le
    have b := mul_le_mul_of_nonneg_left (add_le_add (one _ vp 4) (one _ vp 5)) tp.le
    rw [sum]
    change cutPrice squareWeights (T L)-2*log m-grade k*L ≤ _
    rw [packet,siteSum,bands]
    simp only [div_eq_mul_inv] at a b ⊢
    linarith only [a,b,law,congrArg (· * log (m:ℝ)) law]
  have chords (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (eq : u+v=1) :
      net k (u*a+v*b) X ≤ u*net k a X+v*net k b X := by
    have unit (i : Fin 6) (L : ℝ) :
        ∑ j, exp (L*X j i-T L i) = 1 := by
      simp only [T,stack,scaledRows,scale,Real.exp_sub,Real.exp_log (ps L i)]
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      exact mul_inv_cancel₀ (ps _ _).ne'
    have line (i : Fin 6) : T (u*a+v*b) i ≤ u*T a i+v*T b i := by
      have one (j) : exp ((u*a+v*b)*X j i - (u*T a i+v*T b i)) ≤
          u*exp (a*X j i-T a i)+v*exp (b*X j i-T b i) := by
        rw [show (u*a+v*b)*X j i - (u*T a i+v*T b i) =
          u*(a*X j i-T a i)+v*(b*X j i-T b i) by ring]
        exact convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv eq
      have all := Finset.sum_le_sum (s:=Finset.univ) fun j _ => one j
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,unit,unit,mul_one,mul_one,eq] at all
      simp only [Real.exp_sub,div_eq_mul_inv,← Finset.sum_mul] at all
      rw [← div_eq_mul_inv] at all
      exact (Real.log_le_iff_le_exp (ps _ _)).mpr ((div_le_one (Real.exp_pos _)).mp all)
    have p := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (line 0) (line 1))
      (add_le_add (line 2) (line 3))) sp.le
    have q := mul_le_mul_of_nonneg_left (add_le_add (line 4) (line 5)) tp.le
    change cutPrice squareWeights (T (u*a+v*b))-2*log m-grade k*(u*a+v*b) ≤
      u*(cutPrice squareWeights (T a)-2*log m-grade k*a)+v*(cutPrice squareWeights (T b)-2*log m-grade k*b)
    rw [packet,packet,packet]
    linarith only [p,q,congrArg (· * log (m:ℝ)) eq]
  have growth (cap : 1 ≤ grade k) (ok : ∀ j, Section k (X j))
      (a b : ℝ) (le : a ≤ b) : net k b X ≤ net k a X + (b-a) := by
    have row (i : Fin 6) : T b i ≤ T a i+(if i.val<4 then 1 else grade k)*(b-a) := by
      let c := if i.val<4 then 1 else grade k
      have each (j) : exp (b*X j i) ≤ exp (a*X j i)*exp (c*(b-a)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_right (show X j i ≤ c from (ok j).2.1 i) (sub_nonneg.mpr le)])
      have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
      rw [← Finset.sum_mul] at h
      have eq := Real.log_le_log (ps _ _) h
      rw [Real.log_mul (ps _ _).ne' (Real.exp_pos _).ne',Real.log_exp] at eq
      exact eq
    have site (i : Fin 6) (h : i.val < 4) : T b i ≤ T a i+1*(b-a) := by
      simpa only [ite_eq_left h] using row i
    have J_m (i : Fin 6) (h : ¬ i.val < 4) : T b i ≤ T a i+grade k*(b-a) := by
      simpa only [ite_eq_right h] using row i
    have p := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (site 0 (by decide)) (site 1 (by decide)))
      (add_le_add (site 2 (by decide)) (site 3 (by decide)))) sp.le
    have q := mul_le_mul_of_nonneg_left (add_le_add (J_m 4 (by decide)) (J_m 5 (by decide))) tp.le
    have rate : 4*s+2*t*grade k-grade k ≤ 1 := by
      linarith only [law,mul_le_mul_of_nonneg_right
        (show 2*t ≤ 1 by linarith only [tu]) (sub_nonneg.mpr cap)]
    change cutPrice squareWeights (T b)-2*log m-grade k*b ≤ cutPrice squareWeights (T a)-2*log m-grade k*a+(b-a)
    rw [packet,packet]
    linarith only [p,q,mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr le)]
  exact ⟨slope,chords,growth⟩

theorem bound_all_mixed_layers (forms : Screening) (caps : Prices) (analytic : Scaling)
    (d m k : ℕ) [NeZero m] (hd : 2 ≤ d) (hm : 3 ≤ m) (hk : k < 7)
    (X : Fin m → CutProfile) (hx : ∀ i, Section k (X i)) (hn : ∀ i j, 0 ≤ X i j) :
    net k (log d) X ≤ bestSquareExcess d m ∨
    (k=0 ∨ k=1 ∨ k=5 ∨ k=6) ∧ ∀ i, Pure k (X i) := by
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t=1 := by unfold s; ring
  have sp : 0 < s := by linarith only [law,tu]
  have tp : 0 < t := by linarith only [tl]
  let M : ℝ := m
  let D : ℝ := d
  let L := log D
  have mp : 0 < M := Nat.cast_pos.mpr (by omega)
  have dp : 2 ≤ D := by unfold D;exact_mod_cast hd
  have pd : 0 < D := by linarith only [dp]
  obtain ⟨⟨anchorCap,small,top⟩,lower⟩ := caps
  obtain ⟨nonneg,narrow,side,wire,rounded,balanced⟩ := lower D dp m hm
  obtain ⟨line,chord,tail⟩ := analytic k m X
  have screened (i) : Screen k (X i) := forms k hk _ (hx i)
  have save (f : Fin m → ℝ) (a loss : ℝ) (j : Fin m) (all : ∀ i, f i ≤ a) (one : f j ≤ a-loss) :
      (∑ i, f i) ≤ M*a-loss := by
    have l (i) : f i ≤ a - if i=j then loss else 0 := by
      split
      · next e => exact e.symm ▸ one
      rw [sub_zero]
      exact all i
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => l i)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  have chargeBound (a u v : ℝ) (up : 0 < u) (vp : 0 < v) (q r : ℝ)
      (all : (∑ i, bill a u v (X i)) ≤ M*q-r) :
      net k a X ≤ 4*s*log u+2*t*log v-grade k*a + (q-2-r/M) := by
    refine (line _ _ _ up vp).trans (add_le_add_right ?_ _)
    have h := div_le_div_of_nonneg_right all mp.le
    rw [sub_div,mul_div_cancel_left₀ _ mp.ne'] at h
    change _/M-2 ≤ _
    linarith only [h]
  have cp : 0 < cut m := by unfold cut;split <;> norm_num
  have low : 2/9 ≤ cut m := by unfold cut;split <;> norm_num
  have mid (mk : Middle k) : net k L X ≤ bestSquareExcess D m := by
    choose v hv using fun i => (screened i).2.2.2 mk
    have check (j : ℕ) (h : j < 6)
        (sum : (∑ i, (charge k j (v i):ℝ)/40) ≤ M*2) :
        net k (log (anchor j)) X ≤ limit k j := by
      obtain ⟨a,b,g⟩ := anchorCap _ j mk h
      have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i j h)
      have apply := chargeBound _ _ _ a b 2 0 ((all.trans sum).trans_eq (sub_zero _).symm)
      simpa only [zero_div,sub_self,sub_zero,add_zero] using apply.trans (by
        simpa only [zero_div,sub_self,sub_zero,add_zero] using g : _ ≤ limit k j)
    have plain (j : ℕ) (h : j < 6) (f : ∀ i, charge k j (v i) = 80) :
        net k (log (anchor j)) X ≤ limit k j := by
      apply check j h
      simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num [M]
    have early (j : ℕ) (h : j < 3) :
        net k (log (anchor j)) X ≤ limit k j := by
      apply plain j (by omega)
      intro i
      unfold charge
      rw [ite_eq_right (by omega : ¬(k=2 ∧ j=3 ∧ v i=true)),ite_eq_right (by omega : ¬(k=2 ∧ j=4))]
    have smallD (j : ℕ) (hj : j < 2) (h : anchor j = d) : net k L X ≤ bestSquareExcess D m := by
      have e := early j (by omega)
      simp only [limit,ite_eq_left hj,h] at e
      exact e.trans narrow
    rcases lt_or_ge d 4 with dlo|dhi
    · rcases show d=2 ∨ d=3 by omega with p|p
      · exact smallD 0 (by decide) p.symm
      exact smallD 1 (by decide) p.symm
    let F := fun x : ℝ => t*(log (cut m)+2*x)
    have right (j : ℕ) (n : ℝ) (h : (anchor j:ℝ) = n) (p : 0 < n) (size : 2 ≤ j)
        (c : coefficient k j ≤ cut m) (u : net k (log (anchor j)) X ≤ limit k j) :
        net k (log n) X ≤ F (log n) := by
      simp only [limit,ite_eq_right (not_lt.mpr size),h] at u
      have pos : 0 < coefficient k j := by unfold coefficient;split <;> norm_num
      have g := Real.log_le_log (mul_pos pos (sq_pos_of_pos p)) (mul_le_mul_of_nonneg_right c (sq_nonneg n))
      rw [Real.log_mul cp.ne' (sq_pos_of_pos p).ne',Real.log_pow] at g
      norm_num only [Nat.cast_ofNat] at g
      exact u.trans (mul_le_mul_of_nonneg_left g tp.le)
    have lower : net k (log 4) X ≤ F (log 4) := by
      refine right 2 4 (by norm_num [anchor]) (by norm_num) le_rfl ?_ (early _ (by decide))
      simpa only [coefficient,ite_eq_right (by omega : ¬(k=2 ∧ 2=5))] using low
    have upper : net k (log 172) X ≤ F (log 172) := by
      by_cases h : k=2 ∧ m=3
      · by_cases e : ∃ i, v i=true
        · obtain ⟨i,e⟩ := e
          have a : ∀ l, (charge k 4 (v l):ℝ)/40 ≤ 17/8 := by
            intro l
            rw [h.1]
            cases g : v l <;> norm_num [charge]
          have b : (charge k 4 (v i):ℝ)/40 ≤ 17/8-3/8 := by rw [h.1,e];norm_num [charge]
          have u := save _ _ _ i a b
          have eq : M=3 := by unfold M;rw [h.2];norm_num
          apply right 4 172 (by norm_num [anchor]) (by norm_num) (by decide)
            (by simpa [coefficient] using low)
          exact check _ (by decide) (by linarith only [u,eq])
        push Not at e
        apply right 3 172 (by norm_num [anchor]) (by norm_num) (by decide)
          (by simpa [coefficient] using low)
        exact plain _ (by decide) (fun i => by simp [charge,e i])
      refine right 5 172 (by norm_num [anchor]) (by norm_num) (by decide) ?_
        (plain _ (by decide) (fun i => by simp [charge]))
      unfold coefficient cut
      split_ifs <;> norm_num; omega
    have lineD : F L ≤ bestSquareExcess D m := by
      unfold F L
      rw [Real.log_mul cp.ne' (sq_pos_of_pos pd).ne',Real.log_pow] at wire
      norm_num only [Nat.cast_ofNat] at wire
      exact wire
    rcases le_total L (log 172) with last|last
    · apply le_trans _ lineD
      have lo : log 4 ≤ L := Real.log_le_log (by norm_num) (by unfold D;exact_mod_cast dhi : (4:ℝ) ≤ D)
      let a := log 4
      let b := log 172
      have p : 0 < b-a := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
      let u := (b-L)/(b-a)
      let w := (L-a)/(b-a)
      have up : 0 ≤ u := div_nonneg (sub_nonneg.mpr last) p.le
      have wp : 0 ≤ w := div_nonneg (sub_nonneg.mpr lo) p.le
      have one : u+w=1 := by unfold u w;field_simp;ring
      have eq : u*a+w*b=L := by unfold u w;field_simp;ring
      have g := chord a b u w up wp one
      rw [eq] at g
      refine g.trans ((add_le_add (mul_le_mul_of_nonneg_left lower up)
        (mul_le_mul_of_nonneg_left upper wp)).trans_eq ?_)
      change u*F a+w*F b=F L
      unfold F
      linarith only [congrArg (· * (t*log (cut m))) one,congrArg (· * t) eq]
    have cap : 1 ≤ grade k := by
      have h : k=2 ∨ k=3 ∨ k=4 := by unfold Middle at mk;omega
      rcases h with rfl|rfl|rfl <;> norm_num [grade,singles,doubles] <;> linarith only [law,tl,tu]
    have paid : F (log 172) ≤ log (cut m)+log 172 := by
      have f := top m
      rw [Real.log_mul cp.ne' (by norm_num),Real.log_mul cp.ne' (by norm_num),Real.log_pow] at f
      norm_num only [Nat.cast_ofNat] at f
      exact f
    rw [Real.log_mul cp.ne' pd.ne'] at side
    change log (cut m)+L ≤ _ at side
    linarith only [tail cap hx _ _ last,upper,paid,side]
  -- Propagation from a fixed numerical anchor to every larger alphabet.
  have shift (x : CutProfile) (ok : Section k x) (l u v a b : ℝ) (le : l ≤ L)
      (up : 0 < u) (vp : 0 < v) (ap : 0 < a) (bp : 0 < b)
      (site : exp (L-l)*a ≤ u) (J_m : exp ((L-l)*grade k)*b ≤ v) :
      bill L u v x ≤ bill l a b x := by
    let f := fun z : ℝ => fun i => exp (z*x i)
    have lt (i : Fin 6) : f L i ≤
        exp ((L-l)*(if i.val<4 then 1 else grade k)) * f l i := by
      unfold f
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (ok.2.1 i) (sub_nonneg.mpr le)]
    have left (i : Fin 6) (h : i.val < 4) : f L i*a ≤ f l i*u := by
      have z := lt i
      rw [ite_eq_left h,mul_one] at z
      linarith only [mul_le_mul_of_nonneg_right z ap.le,
        mul_le_mul_of_nonneg_left site (show 0 ≤ f l i from (Real.exp_pos _).le)]
    have right (i : Fin 6) (h : ¬ i.val < 4) : f L i*b ≤ f l i*v := by
      have z := lt i
      rw [ite_eq_right h] at z
      linarith only [mul_le_mul_of_nonneg_right z bp.le,
        mul_le_mul_of_nonneg_left J_m (show 0 ≤ f l i from (Real.exp_pos _).le)]
    apply add_le_add
    · rw [div_le_div_iff₀ up ap]
      change s*siteSum (f L)*a ≤ s*siteSum (f l)*u
      rw [mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ sp.le
      unfold siteSum
      linarith only [left 0 (by decide),left 1 (by decide),left 2 (by decide),left 3 (by decide)]
    rw [div_le_div_iff₀ vp bp]
    change t*bands (f L)*b ≤ t*bands (f l)*v
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ tp.le
    unfold bands
    linarith only [right 4 (by decide),right 5 (by decide)]
  have first (tag1 : k=1) (bad : ∃ i, ¬Pure k (X i)) : net k L X ≤ bestSquareExcess D m := by
    have g : grade k = 1 := by rw [tag1];norm_num [grade,singles,doubles];linarith only [law]
    let u := (D+1)/2
    have up : 0 < u := by unfold u; positivity
    have ed : exp L = D := Real.exp_log pd
    have price (i : Fin m) : s*siteSum (X i)+t*bands (X i) = 1 := by
      have h := (hx i).1.trans g
      change s*X i 0+s*X i 1+s*X i 2+s*X i 3+t*X i 4+t*X i 5 = _ at h
      unfold siteSum bands
      linarith only [h]
    have all (i) : bill L u u (X i) ≤ 2 := by
      let f := fun j => exp (L*X i j)
      have point (j : Fin 6) : f j ≤ 1+(D-1)*X i j := by
        have le : X i j ≤ 1 := by simpa only [g,ite_self] using (hx i).2.1 j
        have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ L) (sub_nonneg.mpr le)
          (hn i j) (sub_add_cancel 1 (X i j))
        simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,ed,mul_one] at h
        unfold f
        rw [mul_comm L]
        linarith only [h]
      change s*siteSum f/u+t*bands f/u ≤ _
      rw [← add_div,div_le_iff₀ up]
      have a := mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (point 0) (point 1)) (add_le_add (point 2) (point 3))) sp.le
      have b := mul_le_mul_of_nonneg_left (add_le_add (point 4) (point 5)) tp.le
      have e := price i
      unfold siteSum bands at e ⊢
      unfold u
      linarith only [a,b,law,congrArg (· * (D-1)) e]
    have raw (r : ℝ) (charge : (∑ i, bill L u u (X i)) ≤ M*2-r) :
        net k L X ≤ 2*log u-L-r/M := by
      have c := chargeBound _ _ _ up up 2 r charge
      rw [g] at c
      linarith only [c,congrArg (· * log u) law]
    obtain ⟨j,special⟩ := bad
    rcases lt_or_ge d 32 with e|e
    · have q := raw 0 (save _ 2 0 j all (by simpa only [sub_zero] using all j))
      rw [zero_div,sub_zero] at q
      exact q.trans ((small d hd e).trans narrow)
    have big : 32 ≤ D := by unfold D;exact_mod_cast e
    have le : log 32 ≤ L := Real.log_le_log (by norm_num) big
    have h : exp (L-log 32)*16 ≤ u := by
      rw [Real.exp_sub,ed,Real.exp_log (by norm_num)]
      unfold u
      linarith only
    have x := shift _ (hx j) (log 32) u u 16 16 le up up (by norm_num) (by norm_num)
      h (by rw [g,mul_one];exact h)
    have f := ((screened j).2.1 tag1).resolve_left special
    have step : bill L u u (X j) ≤ 2-2/5 := by
      refine x.trans ?_
      unfold bill at f ⊢
      linarith only [f]
    have z := raw (2/5) (save _ 2 _ j all step)
    rw [div_div] at z
    exact z.trans rounded
  have last (tag5 : k=5) (bad : ∃ i, ¬Pure k (X i)) : net k L X ≤ bestSquareExcess D m := by
    have g : grade k = 2 := by rw [tag5];norm_num [grade,singles,doubles];linarith only [law]
    let v := (D^2+1)/2
    let δ : ℝ := if D=2 then 1 else 2
    have vp : 0 < v := by unfold v; positivity
    have ed : exp L = D := Real.exp_log pd
    have miss (i) (h : ¬ Pure k (X i)) : bill L D v (X i) ≤ 2-δ/10 := by
      obtain ⟨a,b⟩ := ((screened i).2.2.1 tag5).resolve_left h
      by_cases e : D=2
      · unfold v δ L
        rw [e]
        norm_num
        exact a
      have e0 : (3:ℝ) ≤ D := by
        have p : 3 ≤ d := by
          have k : d ≠ 2 := fun r => e (by unfold D;rw [r];norm_num)
          omega
        unfold D
        exact_mod_cast p
      have l := shift _ (hx i) (log 3) D v 3 (9/2)
        (Real.log_le_log (by norm_num) e0) pd vp (by norm_num) (by norm_num)
        (by rw [Real.exp_sub,ed,Real.exp_log (by norm_num)]; exact le_of_eq (by ring))
        (by
          rw [g,mul_two,Real.exp_add,Real.exp_sub,ed,Real.exp_log (by norm_num)]
          unfold v
          linarith only)
      unfold δ
      rw [ite_eq_right e]
      exact l.trans (b.trans_eq (by norm_num))
    have all (i) : bill L D v (X i) ≤ 2 := by
      by_cases h : Pure k (X i)
      · obtain ⟨a,p,r,q⟩ := h
        have ok : corners.all (fun z => decide (tag z=5 →
            z=(1,1,1,1,0,2) ∨ z=(1,1,1,1,2,0))) = true := by decide
        have c : a=(1,1,1,1,0,2) ∨ a=(1,1,1,1,2,0) :=
          of_decide_eq_true (List.all_eq_true.mp ok _ p) (r.trans tag5)
        let y := fun j => exp (L*X i j)
        have eq : siteSum y = 4*D ∧ bands y = D^2+1 := by
          have ec : exp (L*2) = D^2 := by rw [mul_two,Real.exp_add,ed,pow_two]
          rcases c with rfl|rfl <;> constructor <;> simp [siteSum,bands,y,q,point,num,ed,ec] <;> ring
        change s*siteSum y/D+t*bands y/v ≤ 2
        rw [eq.1,eq.2]
        have one : s*(4*D)/D=4*s := by field_simp
        have two : t*(D^2+1)/v=2*t := by unfold v;field_simp
        rw [one,two]
        linarith only [law]
      exact (miss i h).trans (sub_le_self _ (by unfold δ;split <;> norm_num))
    obtain ⟨i,off⟩ := bad
    have cap := chargeBound L D v pd vp 2 (δ/10) (save _ 2 _ i all (miss i off))
    rw [g,div_div] at cap
    change t*(2*log v-log (D^2))-δ/(10*M) ≤ _ at balanced
    rw [Real.log_pow] at balanced
    norm_num only [Nat.cast_ofNat] at balanced
    have eq : L = log D := rfl
    rw [eq] at cap ⊢
    linarith only [cap,balanced,congrArg (· * log D) law]
  by_cases mk : Middle k
  · exact .inl (mid mk)
  by_cases pure : ∀ i, Pure k (X i)
  · exact .inr ⟨by unfold Middle at mk;omega,pure⟩
  push Not at pure
  have f : k ≠ 0 ∧ k ≠ 6 := by
    obtain ⟨i,p⟩ := pure
    exact ⟨fun e => p ((screened i).1 (.inl e)),fun e => p ((screened i).1 (.inr e))⟩
  rcases show k=1 ∨ k=5 by unfold Middle at mk;omega with h|h
  · exact .inl (first h pure)
  exact .inl (last h pure)

/-! ## Comparison of all admissible profiles -/

def Counts {m : ℕ} (Y : Fin 4 → CutProfile) (X : Fin m → CutProfile) (a b c e : ℕ) :=
  ∀ f : CutProfile → ℝ, ∑ j, f (X j) = a*f (Y 0)+b*f (Y 1)+c*f (Y 2)+e*f (Y 3)

def Families : Prop :=
  ∀ d : ℝ, 1 ≤ d → ∀ m : ℕ, 3 ≤ m →
    (score (AB d) = log d ∧ score (BC d) = log d ∧ score (CD d) = log d ∧
      score (DA d) = log d ∧ score (P d) = 2*log d ∧ score (Q d) = 2*log d) ∧
    (∀ a b c e : ℕ, a+b+c+e = m →
      sides d a b c e = s*(J_m d m (a+e) + J_m d m (a+b)) + t*J_m d m (b+e)) ∧
    (∀ a b : ℕ, a+b = m → matchingGap d a b = t * J_m (d^2) m a) ∧
    IsGreatest {z | ∃ a b c e : ℕ, a+b+c+e = m ∧ z = sides d a b c e} (sideOptimum d m) ∧
    IsGreatest {z | ∃ a b : ℕ, a+b = m ∧ z = matchingGap d a b} (t * J_m (d^2) m (m/2)) ∧
    (256 ≤ d → t * J_m (d^2) m (m/2) < sideOptimum d m)

def Principle : Prop :=
  ∀ wts : CutProfile, (∀ i, 0 ≤ wts i) → ∀ M : ℝ, 0 < M →
  ∀ L : ℝ, 0 < L → ∀ m : ℕ, ∀ [NeZero m],
    (∀ x w : CutProfile, Admissible L x → ∃ v, Corner L v ∧ dot w x ≤ dot w v) ∧
    (Menu wts L m).Finite ∧
    (∀ Y ∈ Menu wts L m, ∀ i, Admissible L (Y i)) ∧
    (∀ X : Fin m → CutProfile, (∀ i, Admissible L (X i)) →
      ∃ Y ∈ Menu wts L m, directSumGap wts X ≤ directSumGap wts Y) ∧
    (∀ Y ∈ Spine wts L m, ∀ i, Admissible L (Y i)) ∧
    (∀ X : Fin m → CutProfile, (∀ i, Admissible L (X i)) →
      ∃ Y ∈ Spine wts L m, weightedSpectralDefect wts M X ≤ weightedSpectralDefect wts M Y)

def Normalization : Prop :=
  ∀ L : ℝ, 0 < L →
    ∀ (m : ℕ) (X : Fin m → CutProfile), X ∈ Menu squareWeights L m →
      ∃ k : ℕ, k < 7 ∧ ∃ Y : Fin m → CutProfile, (∀ j, Section k (Y j)) ∧ X = fun j => scale L (Y j)

def Secondary : Prop :=
  ∀ (d m k : ℕ) [NeZero m], 2 ≤ d → 3 ≤ m → k < 7 →
    ∀ X : Fin m → CutProfile, (∀ i, Section k (X i)) → (∀ i j, 0 ≤ X i j) →
    net k (log d) X ≤ bestSquareExcess d m ∨
    (k=0 ∨ k=1 ∨ k=5 ∨ k=6) ∧ ∀ i, Pure k (X i)

theorem global_square_max_of_bounds (prior : Principle) (families : Families)
    (normal : Normalization) (secondary : Secondary)
    (n m : ℕ) [NeZero m] (hn : 2 ≤ n) (hm : 3 ≤ m) :
    (∀ X : Fin m → CutProfile, (∀ j, Admissible (log n) (X j)) →
      directSumGap squareWeights X - 2*log m ≤ bestSquareExcess n m) ∧
    ∃ X : Fin m → CutProfile, (∀ j, Admissible (log n) (X j)) ∧
      (Only (side (log n)) X ∨ Only (pair (log n)) X) ∧
      directSumGap squareWeights X-2*log m = bestSquareExcess n m := by
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t=1 := by unfold s; ring
  have sp : 0 < s := by linarith only [law,tu]
  have tp : 0 < t := by linarith only [tl]
  have counting (Y : Fin 4 → CutProfile) (X : Fin m → CutProfile) (hw : Only Y X) :
      ∃ a b c e : ℕ, a+b+c+e=m ∧ Counts Y X a b c e := by
    have count (U : Finset (Fin m)) : ∃ a b c e : ℕ, a+b+c+e=U.card ∧
        ∀ f : CutProfile → ℝ, ∑ j ∈ U, f (X j) =
          a*f (Y 0)+b*f (Y 1)+c*f (Y 2)+e*f (Y 3) := by
      induction U using Finset.induction_on with
      | empty => exact ⟨0,0,0,0,rfl,by simp⟩
      | @insert i U hi ih =>
        obtain ⟨a,b,c,e,eq,tot⟩ := ih
        obtain ⟨k,r⟩ := hw i
        rw [Finset.card_insert_of_notMem hi]
        fin_cases k
        · refine ⟨a+1,b,c,e,by omega,?_⟩
          intro f
          rw [Finset.sum_insert hi,r,tot]
          norm_num
          ring
        · refine ⟨a,b+1,c,e,by omega,?_⟩
          intro f
          rw [Finset.sum_insert hi,r,tot]
          norm_num
          ring
        · refine ⟨a,b,c+1,e,by omega,?_⟩
          intro f
          rw [Finset.sum_insert hi,r,tot]
          norm_num
          ring
        · refine ⟨a,b,c,e+1,by omega,?_⟩
          intro f
          rw [Finset.sum_insert hi,r,tot]
          norm_num
          ring
    obtain ⟨a,b,c,e,eq,tot⟩ := count Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at eq
    exact ⟨a,b,c,e,eq,tot⟩
  have make (Y : Fin 4 → CutProfile) (a b c e : ℕ) (eq : a+b+c+e=m) :
      ∃ X : Fin m → CutProfile, Only Y X ∧ Counts Y X a b c e := by
    suffices ∃ X : Fin (a+b+c+e) → CutProfile, Only Y X ∧ Counts Y X a b c e by
      rw [← eq]; exact this
    let X := Fin.append (Fin.append (Fin.append (fun _ : Fin a => Y 0)
      (fun _ : Fin b => Y 1)) (fun _ : Fin c => Y 2)) (fun _ : Fin e => Y 3)
    refine ⟨X,?_,?_⟩
    · simp only [Only,X,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
      exact ⟨⟨⟨fun _ => ⟨0,rfl⟩,fun _ => ⟨1,rfl⟩⟩,fun _ => ⟨2,rfl⟩⟩,fun _ => ⟨3,rfl⟩⟩
    intro f
    simp only [X,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  let d := (n:ℝ)
  let L := log d
  have d1 : 1 < d := by unfold d;exact_mod_cast hn
  have hL : 0 < L := Real.log_pos d1
  have ed : exp L = d := Real.exp_log (zero_lt_one.trans d1)
  have eval (x : CutProfile) : cutPrice squareWeights x = s*(x 0+x 1+x 2+x 3)+t*(x 4+x 5) := by
    change s*x 0+s*x 1+s*x 2+s*x 3+t*x 4+t*x 5 = _
    ring
  have siteOk (i : Fin 4) : Admissible L (side L i) ∧ cutPrice squareWeights (side L i) = L := by
    rw [eval]
    fin_cases i <;> simp [Admissible,Sites,Face,side,ab,bc,cd,da,hL.le,abs_of_pos hL] <;>
      linarith only [congrArg (· * L) law]
  have pairOk (i : Fin 4) : Admissible L (pair L i) ∧ cutPrice squareWeights (pair L i) = 2*L := by
    rw [eval]
    fin_cases i <;> simp [Admissible,Sites,Face,pair,horizontalProfile,verticalProfile,hL.le] <;> constructor <;>
      linarith only [hL,congrArg (· * L) law]
  have equal (X : Fin m → CutProfile) (c : ℝ) (p : ∀ j, cutPrice squareWeights (X j) = c) :
      highest squareWeights X = c := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => (p i).le) ?_
    exact (p 0).ge.trans (Finset.le_sup' (fun i => cutPrice squareWeights (X i)) (Finset.mem_univ 0))
  have sideValue (X : Fin m → CutProfile) (hw : Only (side L) X)
      {a b c e : ℕ} (eq : a+b+c+e=m) (cnt : Counts (side L) X a b c e) :
      directSumGap squareWeights X-2*log m = sides d a b c e := by
    have ec (j : Fin m) : cutPrice squareWeights (X j) = L := by
      obtain ⟨k,h⟩ := hw j
      rw [h,(siteOk k).2]
    have ranks (i : Fin 6) : (∑ j, exp (X j i)) =
        a*AB d i+b*BC d i+c*CD d i+e*DA d i := by
      rw [cnt (fun x => exp (x i))]
      fin_cases i <;> simp [side,ab,bc,cd,da,ed,AB,BC,CD,DA]
    rw [directSumGap,equal _ _ ec,eval,sides,eq]
    simp only [score,stack,ranks,L]
  have pairValue (X : Fin m → CutProfile) (hw : Only (pair L) X)
      {a b c e : ℕ} (eq : a+b+c+e=m) (cnt : Counts (pair L) X a b c e) :
      directSumGap squareWeights X-2*log m = matchingGap d (a+b) (c+e) := by
    have ec (j : Fin m) : cutPrice squareWeights (X j) = 2*L := by
      obtain ⟨k,h⟩ := hw j
      rw [h,(pairOk k).2]
    have ranks (i : Fin 6) : (∑ j, exp (X j i)) =
        (a+b:ℕ)*P d i+(c+e:ℕ)*Q d i := by
      rw [cnt (fun x => exp (x i))]
      have e : exp (2*L)=d^2 := by rw [two_mul,Real.exp_add,ed,pow_two]
      fin_cases i <;> simp [pair,horizontalProfile,verticalProfile,ed,e,P,Q] <;> ring
    rw [directSumGap,equal _ _ ec,eval,matchingGap,show a+b+(c+e)=m by omega]
    simp only [score,stack,ranks,L]
  obtain ⟨_,_,form,topSide,topPair,_⟩ := families d d1.le m hm
  have nz : 0 ≤ bestSquareExcess d m := by
    have x : matchingGap d 0 m ≤ t*J_m (d^2) m (m/2) :=
      topPair.2 ⟨0,m,zero_add _,rfl⟩
    rw [form 0 m (zero_add _)] at x
    have h : J_m (d^2) m 0=0 := by simp [J_m]
    rw [h,mul_zero] at x
    exact x.trans (le_max_right _ _)
  have const (Y : Fin m → CutProfile) (h : ∀ i, Y i=Y 0) :
      directSumGap squareWeights Y-2*log m ≤ bestSquareExcess d m := by
    have price (j : Fin m) : cutPrice squareWeights (Y j) = cutPrice squareWeights (Y 0) := congrArg _ (h j)
    have closed (i : Fin 6) : stack Y i = log m+Y 0 i := by
      have same (j : Fin m) : exp (Y j i)=exp (Y 0 i) := by rw [h j]
      simp only [stack,same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Real.log_mul (Nat.cast_pos.mpr (NeZero.pos m)).ne' (Real.exp_pos _).ne',Real.log_exp]
    rw [directSumGap,equal _ _ price,eval,eval]
    simp only [closed]
    linarith only [congrArg (· * log (m:ℝ)) law,nz]
  have lowHigh (k : ℕ) (hk : k=0 ∨ k=6) (Y : Fin m → CutProfile) (pure : ∀ j, Pure k (Y j)) :
      directSumGap squareWeights (scaledRows L Y)-2*log m ≤ bestSquareExcess d m := by
    have code (z : Code) (h : z ∈ corners) (e : tag z=k) :
        z = if k=0 then (0,0,0,0,0,0) else (1,1,1,1,2,2) := by
      have r : corners.all (fun a => decide ((tag a=0 ∨ tag a=6) →
          a = if tag a=0 then (0,0,0,0,0,0) else (1,1,1,1,2,2))) = true := by decide
      rw [← e] at hk ⊢
      exact of_decide_eq_true (List.all_eq_true.mp r _ h) hk
    apply const
    intro i
    obtain ⟨a,p,h,v⟩ := pure i
    obtain ⟨b,q,g,u⟩ := pure 0
    unfold scaledRows
    rw [v,u,code a p h,code b q g]
  have sideFull (Y : Fin m → CutProfile) (pure : ∀ i, Pure 1 (Y i)) :
      directSumGap squareWeights (scaledRows L Y)-2*log m ≤ bestSquareExcess d m := by
    have ok : Only (side L) (scaledRows L Y) := by
      intro i
      obtain ⟨a,p,g,u⟩ := pure i
      have test : corners.all (fun x => decide (tag x=1 →
          x ∈ [(1,1,0,0,0,1),(0,1,1,0,1,0),(0,0,1,1,0,1),(1,0,0,1,1,0)])) = true := by decide
      have h := of_decide_eq_true (List.all_eq_true.mp test _ p) g
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      unfold scaledRows
      rw [u]
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨0,by funext j; fin_cases j <;> simp [scale,side,ab,bc,cd,da,point,num]⟩
      · exact ⟨1,by funext j; fin_cases j <;> simp [scale,side,ab,bc,cd,da,point,num]⟩
      · exact ⟨2,by funext j; fin_cases j <;> simp [scale,side,ab,bc,cd,da,point,num]⟩
      exact ⟨3,by funext j; fin_cases j <;> simp [scale,side,ab,bc,cd,da,point,num]⟩
    obtain ⟨a,b,c,e,h,ct⟩ := counting _ _ ok
    rw [sideValue _ ok h ct]
    exact (show sides d a b c e ≤ sideOptimum d m from topSide.2 ⟨a,b,c,e,h,rfl⟩).trans (le_max_left _ _)
  have pairFull (Y : Fin m → CutProfile) (pure : ∀ i, Pure 5 (Y i)) :
      directSumGap squareWeights (scaledRows L Y)-2*log m ≤ bestSquareExcess d m := by
    have ok : Only (pair L) (scaledRows L Y) := by
      intro i
      obtain ⟨a,p,g,u⟩ := pure i
      have test : corners.all (fun x => decide (tag x=5 →
          x=(1,1,1,1,2,0) ∨ x=(1,1,1,1,0,2))) = true := by decide
      have h := of_decide_eq_true (List.all_eq_true.mp test _ p) g
      unfold scaledRows
      rw [u]
      rcases h with rfl|rfl
      · refine ⟨0,?_⟩
        funext j
        fin_cases j <;> simp [scale,pair,horizontalProfile,verticalProfile,point,num,mul_comm]
      refine ⟨2,?_⟩
      funext j
      fin_cases j <;> simp [scale,pair,horizontalProfile,verticalProfile,point,num,mul_comm]
    obtain ⟨a,b,c,e,h,ct⟩ := counting _ _ ok
    rw [pairValue _ ok h ct]
    exact (show matchingGap d (a+b) (c+e) ≤ t*J_m (d^2) m (m/2) from
      topPair.2 ⟨_,_,by omega,rfl⟩).trans (le_max_right _ _)
  have prices (i : Fin 6) : 0 ≤ squareWeights i := by fin_cases i <;> first | exact sp.le | exact tp.le
  obtain ⟨_,_,legal,dominates,_⟩ := prior squareWeights prices 2 (by norm_num) L hL m
  have upper (Y : Fin m → CutProfile) (inMenu : Y ∈ Menu squareWeights L m) :
      directSumGap squareWeights Y-2*log m ≤ bestSquareExcess d m := by
    have interior := legal Y inMenu
    obtain ⟨k,km,Z,hz,rfl⟩ := normal L hL m Y inMenu
    have nonneg (i j) : 0 ≤ Z i j := by
      obtain ⟨⟨a,b,c,e⟩,u,_,v,_⟩ := interior i
      have p : 0 ≤ scale L (Z i) j := by
        fin_cases j
        · exact a.1
        · exact b.1
        · exact c.1
        · exact e.1
        · exact (abs_nonneg _).trans u.1
        exact (abs_nonneg _).trans v.1
      exact nonneg_of_mul_nonneg_right p hL
    change directSumGap squareWeights (scaledRows L Z)-2*log m ≤ _
    rcases secondary n m k hn hm km Z hz nonneg with f|⟨g,pure⟩
    · have eq (j : Fin m) : cutPrice squareWeights (scaledRows L Z j) = grade k*L := by
        rw [← (hz j).1]
        unfold cutPrice dot scaledRows scale
        ring
      rw [directSumGap,equal _ _ eq]
      change net k L Z ≤ bestSquareExcess d m at f
      unfold net at f
      linarith only [f]
    rcases g with p|p|p|p
    · exact lowHigh k (.inl p) _ pure
    · exact sideFull _ (p ▸ pure)
    · exact pairFull _ (p ▸ pure)
    exact lowHigh k (.inr p) _ pure
  constructor
  · intro X ok
    obtain ⟨Y,g,e⟩ := dominates X ok
    exact le_trans (sub_le_sub_right e _) (upper Y g)
  rcases le_total (t*J_m (d^2) m (m/2)) (sideOptimum d m) with h|h
  · obtain ⟨a,b,c,e,eq,top⟩ := topSide.1
    obtain ⟨Y,mem,ct⟩ := make (side L) a b c e eq
    refine ⟨Y,?_,.inl mem,?_⟩
    · intro j
      obtain ⟨i,q⟩ := mem j
      rw [q]
      exact (siteOk _).1
    change directSumGap squareWeights Y-2*log m = bestSquareExcess d m
    rw [sideValue Y mem eq ct,bestSquareExcess,max_eq_left h,top]
  obtain ⟨a,b,eq,top⟩ := topPair.1
  have c : a+0+b+0=m := by omega
  obtain ⟨Y,mem,ct⟩ := make (pair L) a 0 b 0 c
  refine ⟨Y,?_,.inr mem,?_⟩
  · intro j
    obtain ⟨i,q⟩ := mem j
    rw [q]
    exact (pairOk _).1
  change directSumGap squareWeights Y-2*log m = bestSquareExcess d m
  rw [pairValue Y mem c ct,add_zero,add_zero,bestSquareExcess,max_eq_right h,top]

end Internal

end Comparison

end SquareCutRank
