import SquareCutRank.CroftonAndDirectSum
import SquareCutRank.WireRealization
import SquareCutRank.SixCutCone
import SquareCutRank.SpectralSupport

/-!
# Theorem B
Joint spectral growth, the strict spectral ceiling for finite sums of arrays,
and approximation of that ceiling by explicit wires.
-/

namespace SquareCutRank

open Real Set Filter Topology

/-- A uniform additive estimate and its limit along sequences of dimensions. -/
theorem theoremB_joint_spectral_growth :
    (∀ d m : ℕ, 2 ≤ d → 3 ≤ m →
      (∀ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i)) → spectralDefect X ≤ growthTarget d m) ∧
      ∃ X : Fin m → CutProfile, (∀ i, Admissible (log d) (X i) ∧ GrowthWire d (X i)) ∧
        growthTarget d m-2*log 10 ≤ spectralDefect X) ∧
    (∀ (D M : ℕ → ℕ) (α : ℝ), Tendsto D atTop atTop → (∀ᶠ n in atTop, 3 ≤ M n) →
      Tendsto (fun n => log (M n)/log (D n)) atTop (𝓝 α) →
      Tendsto (fun n => optimalSpectral (D n) (M n)/log (D n)) atTop (𝓝 (1+2*t*min α (1/2)))) := joint_spectral_growth

open Support

theorem array_support_data {K : Type} [Field K] {d : ℕ} (T : Array4 K) (h : ValidArray d T) :
    BoundedCone (log d) (logProfile T) ∧ ∀ i, exp (logProfile T i) = (flatteningRanks T i : ℝ) := by
  obtain ⟨⟨⟨a,b,c,e⟩,_⟩, recover⟩ := valid_array_profile d T h
  have realized : Realized K (flatteningRanks T) := by
    obtain ⟨A,B,C,D,i,j,k,l,U⟩ := T
    exact ⟨A,B,C,D,i,j,k,l,U,rfl⟩
  have pos (i : Fin 6) : 0 < flatteningRanks T i :=
    Nat.cast_pos.mp ((Real.exp_pos _).trans_eq (recover i))
  exact ⟨⟨(exact_six_cut_cone K).1 _ realized pos, a.2, b.2, c.2, e.2⟩, recover⟩

theorem array_spectral_score {K : Type} [Field K] {d m : ℕ} [NeZero m]
    (T : Fin m → Array4 K) (h : ∀ j, ValidArray d (T j)) :
    arraySpectralDefect T = spectralDefect (fun j => logProfile (T j)) := by
  unfold arraySpectralDefect spectralDefect
  rw [(directSum_score d m T h).1]

/-- Every finite sum is strictly below the least upper bound. Wires give
the stated approximation, and the two-sided estimate gives the limit. -/
theorem theoremB_unattained_array_supremum (K : Type) [Field K] :
    (∀ d : ℕ, 6 ≤ d →
      (∀ (m : ℕ) [NeZero m] (T : Fin m → Array4 K), (∀ j, ValidArray d (T j)) → arraySpectralDefect T < supremumCeiling d) ∧
      IsLUB (arraySpectralValues K d) (supremumCeiling d) ∧
      (∀ (m : ℕ) [NeZero m], 6*√(d:ℝ) ≤ m →
        ∃ T : Fin m → Array4 K, (∀ j, ValidArray d (T j) ∧ WireArray d (T j)) ∧
          supremumCeiling d - 36*(d:ℝ)/(m:ℝ)^2 ≤ arraySpectralDefect T)) ∧
    Tendsto (fun d : ℕ => supremumCeiling d - √(2:ℝ)*log d) atTop (𝓝 (4*s*log s+2*t*log (t/2))) := by
  classical
  have liftWires {d m : ℕ} [NeZero m] (p : 0 < d) (w : Fin m → CutProfile)
      (hw : ∀ j, FullWire (log d) (w j)) :
      ∃ T : Fin m → Array4 K, (∀ j, ValidArray d (T j) ∧ WireArray d (T j)) ∧ arraySpectralDefect T = spectralDefect w := by
    choose T good eq using fun j => realize_full_wire K d p (w j) (hw j)
    exact ⟨T, good, (array_spectral_score T (fun j => (good j).1)).trans (congrArg spectralDefect (funext eq))⟩
  have size (d : ℕ) (hd : 6 ≤ d) : exp (log d) = d ∧ 6 ≤ exp (log d) := by
    rw [Real.exp_log (by exact_mod_cast (show 0 < d by omega))]
    exact ⟨rfl, by exact_mod_cast hd⟩
  constructor
  · intro d hd
    obtain ⟨integer,large⟩ := size d hd
    obtain ⟨_,strict,approx,lub,_⟩ := unattained_spectral_supremum _ d integer large
    have p : 0 < d := by omega
    have upper (m : ℕ) [NeZero m] (T : Fin m → Array4 K) (h : ∀ j, ValidArray d (T j)) :
        arraySpectralDefect T < supremumCeiling d := by
      rw [array_spectral_score T h]
      apply strict m (NeZero.pos m)
      intro j
      obtain ⟨ok,integral⟩ := array_support_data _ (h j)
      exact ⟨fun i => ⟨_,integral i⟩,normalized_rank_support _ large _ ok⟩
    refine ⟨upper,⟨?_,?_⟩,?_⟩
    · rintro _ ⟨m,inst,T,h,rfl⟩
      exact (upper m T h).le
    · intro u hu
      apply lub.2
      rintro _ ⟨m,hm,w,hw,rfl⟩
      let _ : NeZero m := ⟨by omega⟩
      obtain ⟨T,ok,eq⟩ := liftWires p w hw
      exact hu ⟨m,inferInstance,T,fun j => (ok j).1,eq⟩
    intro m inst hm
    have root : z (log d) = √(d:ℝ) := by
      have zz : z (log d)^2 = (d:ℝ) := by rw [z,pow_two,← Real.exp_add,add_halves,integer]
      exact (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg d) (Real.exp_pos _).le).mpr zz.symm |>.symm
    obtain ⟨w,hw,near⟩ := approx m (by rw [root]; exact hm)
    obtain ⟨T,ok,eq⟩ := liftWires p w hw
    rw [integer] at near
    exact ⟨T,ok,eq.symm ▸ near⟩
  -- The two error bounds for integral dimensions give the actual limit.
  let c := 4*s*log s+2*t*log (t/2)
  have lg : Tendsto (fun d : ℕ => log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow : Tendsto (fun d : ℕ => z (log d)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (lg.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have small : Tendsto (fun d : ℕ => 6/z (log d)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have lim := (tendsto_const_nhds (x := c)).add small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := c))
    (by simpa only [add_zero] using lim) ?_ ?_
  · filter_upwards [eventually_ge_atTop 6] with d hd
    obtain ⟨i,h⟩ := size d hd
    unfold c supremumCeiling
    linarith only [(unattained_spectral_supremum _ d i h).2.2.2.2.1]
  filter_upwards [eventually_ge_atTop 6] with d hd
  obtain ⟨i,h⟩ := size d hd
  unfold c supremumCeiling
  linarith only [(unattained_spectral_supremum _ d i h).2.2.2.2.2]

end SquareCutRank
