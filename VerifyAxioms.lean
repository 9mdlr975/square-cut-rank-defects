import SquareCutRank

/-! Axiom dependencies of every named theorem in the library. -/

-- TheoremA
#print axioms SquareCutRank.theoremA_global_square_max
#print axioms SquareCutRank.theoremA_array_max
#print axioms SquareCutRank.theoremA_crossover_154_155

-- TheoremB
#print axioms SquareCutRank.theoremB_joint_spectral_growth
#print axioms SquareCutRank.array_support_data
#print axioms SquareCutRank.array_spectral_score
#print axioms SquareCutRank.theoremB_unattained_array_supremum

-- BinaryCatalogue
#print axioms SquareCutRank.Binary.binary_four_party_rank_profiles

-- CroftonAndDirectSum
#print axioms SquareCutRank.pin
#print axioms SquareCutRank.logmul
#print axioms SquareCutRank.logTriangle
#print axioms SquareCutRank.logFace
#print axioms SquareCutRank.admissible_rawProfile
#print axioms SquareCutRank.matching_profiles
#print axioms SquareCutRank.sharp_square_trace_defect
#print axioms SquareCutRank.square_logsum_stability
#print axioms SquareCutRank.rectangle_weights
#print axioms SquareCutRank.valid_input_profile
#print axioms SquareCutRank.square_crofton_and_direct_sum
#print axioms SquareCutRank.ranks_combine
#print axioms SquareCutRank.ranks_directSum
#print axioms SquareCutRank.valid_array_profile
#print axioms SquareCutRank.directSum_score

-- Defs
#print axioms SquareCutRank.squarePrice_eq
#print axioms SquareCutRank.face_iff_triangle

-- MaxComparison
#print axioms SquareCutRank.Comparison.finite_max_principle
#print axioms SquareCutRank.Comparison.side_wire_phase
#print axioms SquareCutRank.Comparison.unique_family_transition
#print axioms SquareCutRank.Comparison.Internal.square_price_sections
#print axioms SquareCutRank.Comparison.Internal.anchor_budgets
#print axioms SquareCutRank.Comparison.Internal.support_and_rounding
#print axioms SquareCutRank.Comparison.Internal.stack_scaling
#print axioms SquareCutRank.Comparison.Internal.bound_all_mixed_layers
#print axioms SquareCutRank.Comparison.Internal.global_square_max_of_bounds

-- RankLemmas
#print axioms SquareCutRank.Rank.factor
#print axioms SquareCutRank.Rank.measure
#print axioms SquareCutRank.Rank.tensorRank
#print axioms SquareCutRank.Rank.project
#print axioms SquareCutRank.Rank.positive
#print axioms SquareCutRank.Rank.rankThree
#print axioms SquareCutRank.Rank.tri
#print axioms SquareCutRank.Rank.face
#print axioms SquareCutRank.Rank.opposite
#print axioms SquareCutRank.Rank.retain
#print axioms SquareCutRank.Rank.trim
#print axioms SquareCutRank.Rank.blocks
#print axioms SquareCutRank.Rank.rotated
#print axioms SquareCutRank.Rank.singles
#print axioms SquareCutRank.Rank.pairs
#print axioms SquareCutRank.Rank.addCuts
#print axioms SquareCutRank.Rank.ordinary

-- SixCutCone
#print axioms SquareCutRank.exact_six_cut_cone

-- SmallDimensions
#print axioms SquareCutRank.Small.small_dimensions_even_optimum
#print axioms SquareCutRank.Small.even_spectral_transition
#print axioms SquareCutRank.Small.Odd.binary_odd_optimum
#print axioms SquareCutRank.Small.Finite.small_spectral_screen
#print axioms SquareCutRank.Small.Finite.finite_scan
#print axioms SquareCutRank.Small.Finite.small_spectral_winners
#print axioms SquareCutRank.Small.Finite.small_spectral_maximum

-- SpectralSupport
#print axioms SquareCutRank.Support.support_patterns
#print axioms SquareCutRank.Support.normalized_rank_support
#print axioms SquareCutRank.Support.strict_on_supported
#print axioms SquareCutRank.Support.unattained_spectral_supremum
#print axioms SquareCutRank.joint_spectral_growth

-- WireRealization
#print axioms SquareCutRank.wire_realization_and_three_input_separation
#print axioms SquareCutRank.valid_wire
#print axioms SquareCutRank.realize_full_wire
#print axioms SquareCutRank.realize_pure_profile
