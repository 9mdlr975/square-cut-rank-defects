import SquareCutRank.CroftonAndDirectSum
import SquareCutRank.WireRealization
import SquareCutRank.MaxComparison

/-!
# Theorem A
Exact maxima for the real relaxation and for finite arrays, followed by
the comparison of the two attaining families.
-/

namespace SquareCutRank

open Real Set

open Comparison
open Comparison.Internal in
/-- The real maximum is attained by a family of sides or a family of matchings. -/
theorem theoremA_global_square_max :
    ∀ (n m : ℕ) [NeZero m], 2 ≤ n → 3 ≤ m →
      IsGreatest {u : ℝ | ∃ X : Fin m → CutProfile, (∀ j, Admissible (log n) (X j)) ∧
        u = directSumGap squareWeights X} (2*log m + bestSquareExcess n m) ∧
      ∃ X : Fin m → CutProfile, (∀ j, Admissible (log n) (X j)) ∧
        (Only (side (log n)) X ∨ Only (pair (log n)) X) ∧
        directSumGap squareWeights X = 2*log m + bestSquareExcess n m := by
  intro n m inst hn hm
  obtain ⟨upper, X, good, pure, eq⟩ :=
    global_square_max_of_bounds finite_max_principle side_wire_phase square_price_sections
      (bound_all_mixed_layers anchor_budgets support_and_rounding stack_scaling)
      n m hn hm
  have point : directSumGap squareWeights X = 2*log m + bestSquareExcess n m := by linarith only [eq]
  refine ⟨⟨⟨X, good, point.symm⟩, ?_⟩, X, good, pure, point⟩
  rintro _ ⟨Y, valid, rfl⟩
  linarith only [upper Y valid]

/-- Block sums add all six ranks. Their maximum is attained over every field. -/
theorem theoremA_array_max (K : Type) [Field K] :
    (∀ (m : ℕ) [NeZero m] (X : Fin m → Array4 K) (i : Fin 6),
      flatteningRanks (directSum X) i = ∑ j, flatteningRanks (X j) i) ∧
    (∀ (n m : ℕ) [NeZero m] (X : Fin m → Array4 K), (∀ j, ValidArray n (X j)) →
      logProfile (directSum X) = stack (fun j => logProfile (X j)) ∧
      arrayGap X = directSumGap squareWeights (fun j => logProfile (X j))) ∧
    ∀ (n m : ℕ) [NeZero m], 2 ≤ n → 3 ≤ m →
      IsGreatest {u : ℝ | ∃ X : Fin m → Array4 K, (∀ j, ValidArray n (X j)) ∧ u = arrayGap X}
        (2*log m + bestSquareExcess n m) := by
  classical
  refine ⟨ranks_directSum, directSum_score, ?_⟩
  intro n m inst hn hm
  obtain ⟨greatest, Y, _, choice, point⟩ := theoremA_global_square_max n m hn hm
  have obtainOne (j : Fin m) : ∃ X : Array4 K, ValidArray n X ∧ logProfile X = Y j := by
    rcases choice with h | h
    · obtain ⟨i, eq⟩ := h j
      rw [eq]
      exact (realize_pure_profile K n (by omega) i).1
    obtain ⟨i, eq⟩ := h j
    rw [eq]
    exact (realize_pure_profile K n (by omega) i).2
  choose X good eq using obtainOne
  constructor
  · refine ⟨X, good, ?_⟩
    rw [(directSum_score n m X good).2, show (fun j => logProfile (X j)) = Y from funext eq, point]
  rintro _ ⟨Z, hz, rfl⟩
  rw [(directSum_score n m Z hz).2]
  exact greatest.2 ⟨_, fun j => (valid_array_profile n _ (hz j)).1, rfl⟩

/-- The two prices cross once in the dimension variable. At three summands
the adjacent integers on opposite sides of the crossing are 154 and 155. -/
theorem theoremA_crossover_154_155 :
    (∀ m : ℕ, 3 ≤ m →
      ∃ δ ∈ Ioo (1:ℝ) 256, sideOptimum δ m = t * J_m (δ^2) m (m/2) ∧
        (∀ d ∈ Ioo 1 δ, sideOptimum d m < t * J_m (d^2) m (m/2)) ∧
        (∀ d > δ, t * J_m (d^2) m (m/2) < sideOptimum d m)) ∧
    (∀ n : ℕ, 1 < n →
      (sideOptimum n 3 < t * J_m ((n:ℝ)^2) 3 1 ↔ n ≤ 154) ∧
      (t * J_m ((n:ℝ)^2) 3 1 < sideOptimum n 3 ↔ 155 ≤ n)) ∧
    (∀ (d : ℝ) (m : ℕ), 256 ≤ d → 3 ≤ m →
      t * J_m (d^2) m (m/2) < sideOptimum d m) := by
  obtain ⟨crossing, integers⟩ := unique_family_transition
  have large (d : ℝ) (m : ℕ) (hd : 256 ≤ d) (hm : 3 ≤ m) :=
    (side_wire_phase d (by linarith) m hm).2.2.2.2.2 hd
  refine ⟨?_, integers, large⟩
  intro m hm
  obtain ⟨price, z, hz, zero, low, high⟩ := crossing m hm
  have inc (x y : ℝ) (hx : 1 < x) (hxy : x < y) : stretch x < stretch y := by
    have px := zero_lt_one.trans hx
    have py := px.trans hxy
    have prod : 1 < x*y := hx.trans (lt_mul_of_one_lt_right px (hx.trans hxy))
    unfold stretch
    field_simp
    linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr prod)]
  have endSign : 0 < contrast m (stretch 256) :=
    (sub_pos.mpr (large 256 m le_rfl hm)).trans_eq (price 256 (by norm_num))
  have top : z < stretch 256 := by
    rcases lt_trichotomy z (stretch 256) with h|h|h
    · exact h
    · rw [← h, zero] at endSign
      exact False.elim (lt_irrefl _ endSign)
    exact False.elim ((low _ ⟨by norm_num [stretch], h⟩).not_ge endSign.le)
  have cont : ContinuousOn stretch (Icc 1 256) := by
    unfold stretch
    exact ((continuous_id.sub continuous_const).pow 2).continuousOn.div continuousOn_id
      (fun _ h => (zero_lt_one.trans_le h.1).ne')
  have start : stretch 1 < z := by simpa [stretch] using zero_lt_one.trans hz.1
  obtain ⟨δ, hδ, eq⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 256) cont ⟨start, top⟩
  refine ⟨δ, hδ, sub_eq_zero.mp (by rw [price δ hδ.1, eq, zero]), ?_, ?_⟩
  · intro d hd
    have lt := (inc d δ hd.1 hd.2).trans_eq eq
    have p : 0 < stretch d := div_pos (sq_pos_of_pos (sub_pos.mpr hd.1)) (zero_lt_one.trans hd.1)
    exact sub_neg.mp ((price d hd.1).trans_lt (low _ ⟨p, lt⟩))
  intro d hd
  exact sub_pos.mp ((high _ (eq.symm.trans_lt (inc δ d hδ.1 hd))).trans_eq
    (price d (hδ.1.trans hd)).symm)

end SquareCutRank
