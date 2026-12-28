module

public import P11.CliqueMass
public import P11.Cobip
public import P11.CoronaComparisonAssembly
public import P11.CutTheta
public import P11.CutWinner
public import P11.GraphAudit
public import P11.HouseAudit
public import P11.ThresholdBreakpoint
public import P11.ThresholdCount
public import P11C.Attain
public import P11C.Contraction
public import P11Z.FourRay

/- Statements of the selected declarations, followed by their axiom reports. -/
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true
#check P11.Arc.across
#check P11.Arc.aligned
#check P11.Arc.four_chain
#check P11.Arc.hull
#check P11.Arc.integral_of_covers
#check P11.Arc.threshold
#check P11.Arc.triple
#check P11.BoxInteger.exact_box
#check P11.CaptureUpper.real
#check P11.Chain.Core.large_clique
#check P11.Chain.Core.perfect
#check P11.Chain.binary_path
#check P11.Chain.cut
#check P11.Chain.fan_minimal
#check P11.Chain.fan_weakly_chordal
#check P11.Chain.fan_width
#check P11.Chain.induced_box
#check P11.Chain.lifted
#check P11.Chain.long_values
#check P11.Chain.lower
#check P11.Chain.no_finite_both
#check P11.Chain.no_finite_boxes
#check P11.Chain.no_finite_joint_rank_two
#check P11.Chain.no_finite_one
#check P11.Chain.no_finite_ordinary
#check P11.Chain.no_finite_rank_two
#check P11.Chain.perfect_order
#check P11.Chain.placements
#check P11.Chain.prescribed_dots
#check P11.Chain.projector
#check P11.Chain.proper_box
#check P11.Chain.proper_exact
#check P11.Chain.proper_integral
#check P11.Chain.short_lower
#check P11.Chain.width_lower
#check P11.Chain.winner_bi
#check P11.Chain.winner_size
#check P11.Chain.witness
#check P11.CliqueMass.weighted_top_set
#check P11.Clusters.anchored
#check P11.Cobip.clique_integral
#check P11.Cobip.exact_hull
#check P11.Cobip.joint_integral
#check P11.Cobip.star_exact
#check P11.CoronaComparisonKernel.block_contraction
#check P11.CoronaComparisonKernel.capped_of_tip_inequalities
#check P11.CoronaComparisonKernel.capped_uniform
#check P11.CoronaComparisonKernel.capped_upper
#check P11.CoronaComparisonKernel.corona_finite_cauchy
#check P11.CoronaComparisonKernel.nm_coefficients
#check P11.CoronaComparisonKernel.nm_contraction
#check P11.CoronaComparisonKernel.nm_contraction_of_cauchy
#check P11.CoronaComparisonKernel.nm_ones_objective
#check P11.CoronaComparisonKernel.strict_gaps
#check P11.Cotree.perfect
#check P11.Cut.Model.both
#check P11.Cut.Model.cut
#check P11.Cut.Model.five
#check P11.Cut.Model.perimeter
#check P11.Cut.chsh
#check P11.Cut.frame_model
#check P11.Cut.raw_five
#check P11.Cut.transfer
#check P11.Decorated.attained
#check P11.Decorated.box_upper
#check P11.Decorated.geom_upper
#check P11.Decorated.packed
#check P11.Decorated.perfect
#check P11.Decorated.size
#check P11.Decorated.total
#check P11.Decorated.witness
#check P11.Determinantal.compl
#check P11.Determinantal.pair
#check P11.Determinantal.restrict
#check P11.Determinantal.single
#check P11.Eliminate.rounds
#check P11.Eliminate.sparse_factor
#check P11.Eliminate.strong
#check P11.Factors.rounded
#check P11.FirstFit.proper
#check P11.Four.all_halves
#check P11.Four.attain_total
#check P11.Four.attain_tv
#check P11.Four.cograph
#check P11.Four.color_law
#check P11.Four.color_sharp
#check P11.Four.deterministic
#check P11.Four.every_rank
#check P11.Four.higher_obstruction
#check P11.Four.no_strong
#check P11.Four.ordinary
#check P11.Four.perfect
#check P11.Four.real_handle
#check P11.Four.real_rays
#check P11.Four.target_dpp
#check P11.Four.tv_max_lower
#check P11.Four.tv_sum_lower
#check P11.Four.unique_dpp
#check P11.FramePair.strong_iff
#check P11.Gap.alt_both
#check P11.Gap.alt_gap
#check P11.Gap.captured
#check P11.Gap.clique_cover
#check P11.Gap.clique_number
#check P11.Gap.edge_count
#check P11.Gap.induced_box
#check P11.Gap.lifted
#check P11.Gap.minimal
#check P11.Gap.perfectGraph
#check P11.Gap.placements
#check P11.Gap.proper_integral
#check P11.Gap.saturated
#check P11.Gap.separated_both
#check P11.Gap.verified
#check P11.Gap.zero_pattern
#check P11.GapWitness.ambient
#check P11.GapWitness.exact_frames
#check P11.GapWitness.no_law
#check P11.GapWitness.no_rounds
#check P11.GapWitness.not_ranked
#check P11.GapWitness.raise
#check P11.GapWitness.uniformize
#check P11.GapWitness.vertex
#check P11.Growth.equality
#check P11.Growth.rounds
#check P11.Growth.strong
#check P11.Handle.upper
#check P11.House.anchor_slice
#check P11.House.clique_bound
#check P11.House.complement_nonconvex
#check P11.House.convexHull_omissions
#check P11.House.energy_young
#check P11.House.five_vertex_house
#check P11.House.frame_projection
#check P11.House.joined_house
#check P11.House.lowerHull_omissions
#check P11.House.midpoint_budget
#check P11.House.midpoint_gap
#check P11.House.nonconvex
#check P11.House.obstruction
#check P11.House.open_chord_missing
#check P11.House.perfect
#check P11.House.perfect_binary
#check P11.House.sole_hull
#check P11.House.sole_hull_iff
#check P11.House.sole_lower_hull
#check P11.House.some_tip_zero
#check P11.House.squared_overlap
#check P11.House.star_hull
#check P11.House.star_lower_hull
#check P11.House.tilted_projective
#check P11.House.trace_budget
#check P11.House.two_ray_budget
#check P11.IndependentRows.rounded
#check P11.Integral.EqualMass.decompose
#check P11.Integral.perfect_matching
#check P11.Law.old_bound
#check P11.Law.plus
#check P11.Law.rank_one
#check P11.Law.saturated
#check P11.Mark.attach
#check P11.Mark.inclusion
#check P11.Perfect.graft
#check P11.Perfect.integer_round
#check P11.Perfect.multicolor
#check P11.Perfect.rank_one
#check P11.Perfect.rank_or_corank
#check P11.Perfect.replicate
#check P11.Perfect.stable_iff
#check P11.Phase.autocorrelation
#check P11.Phase.bound_by_support
#check P11.Phase.history_witness
#check P11.Phase.ordered_support
#check P11.Phase.slack
#check P11.Phase.supported_bound
#check P11.Poset.comparable_box
#check P11.Poset.comparable_rounds
#check P11.Poset.pack_iff
#check P11.Poset.rounds
#check P11.Rays.bessel
#check P11.Rays.box
#check P11.Rays.full_clique
#check P11.RespectsStar.strong_ambient
#check P11.Rounds.common_max
#check P11.Rounds.iff_real
#check P11.SDD.factor
#check P11.SDD.rounded
#check P11.Slice.IntegralBoxes.between
#check P11.Slice.ambient_transfer
#check P11.Slice.one_budget_exact
#check P11.Slice.paint_two_sided
#check P11.Slice.raw_both_box
#check P11.Slice.truncation
#check P11.Slice.two_sided
#check P11.Strong.obeys
#check P11.Strong.rounding
#check P11.Ten.Small.cut
#check P11.Ten.all_middle_ranks
#check P11.Ten.any_ambient
#check P11.Ten.captured
#check P11.Ten.clique_number
#check P11.Ten.edge_count
#check P11.Ten.equal_gap
#check P11.Ten.every_rank
#check P11.Ten.improved_family
#check P11.Ten.minimal
#check P11.Ten.perfectGraph
#check P11.Ten.projector
#check P11.Ten.raised
#check P11.Ten.relabel_edges
#check P11.Ten.verified
#check P11.Ten.zero_pattern
#check P11.ThresholdBreakpoint.cut_unit_partition
#check P11.ThresholdBreakpoint.sum_step_partition
#check P11.ThresholdBreakpoint.unit_step_partition
#check P11.ThresholdCount.availability_average
#check P11.ThresholdCount.pinned_count_bracket
#check P11.ThresholdRounding.floor_common_offset
#check P11.ThresholdRounding.floor_sub_le_int_bound
#check P11.ThresholdRounding.pinnedFloor_preserves
#check P11.Transport.DS.convex_test
#check P11.Transport.hypersimplex
#check P11.Transport.matching_round
#check P11.Wedge.BiPaint.realize
#check P11.Wedge.Envelope.occupancy
#check P11.Wedge.Envelope.raw_upper
#check P11.Wedge.Ranked.budget_iff
#check P11.Wedge.Ranked.contraction_law
#check P11.Wedge.Ranked.envelope
#check P11.Wedge.Ranked.exact_between
#check P11.Wedge.Ranked.exact_hulls
#check P11.Wedge.Ranked.exact_iff
#check P11.Wedge.Ranked.inco
#check P11.Wedge.Ranked.law_iff
#check P11.Wedge.Ranked.paint_iff
#check P11.Wedge.Ranked.projector_law
#check P11.Wedge.Ranked.vertex_between
#check P11.Wedge.Ranked.vertex_hulls
#check P11.Wedge.anti_sq
#check P11.Wedge.anti_state
#check P11.Wedge.chart
#check P11.Wedge.coordinate
#check P11.Wedge.diagonalize
#check P11.Wedge.gate_add
#check P11.Wedge.gate_adj
#check P11.Wedge.gate_compound
#check P11.Wedge.gate_lift
#check P11.Wedge.gate_orth
#check P11.Wedge.gate_sq
#check P11.Wedge.gate_sub
#check P11.Wedge.hull_iff_weighted
#check P11.Wedge.hull_law
#check P11.Wedge.inco_contraction
#check P11.Wedge.inco_hulls
#check P11.Wedge.inco_hulls_iff
#check P11.Wedge.inco_law
#check P11.Wedge.inco_ranked
#check P11.Wedge.inco_vertex
#check P11.Wedge.lift_iso
#check P11.Wedge.lift_mul
#check P11.Wedge.projective_iff_frame
#check P11.Wedge.ranked_pairwise
#check P11.Wedge.raw_occupancy
#check P11.Wedge.ray_marginal
#check P11.Wedge.reflect_sq
#check P11.Wedge.state_dot
#check P11.Wedge.state_energy
#check P11.Wedge.word_capacity
#check P11.Wedge.word_zero
#check P11.actual_chordal
#check P11.align_one
#check P11.binet
#check P11.bipartite_cert
#check P11.chordal_support
#check P11.coloring_witness
#check P11.coloring_witness_real
#check P11.complete_frame
#check P11.complex_dual
#check P11.compound_mul
#check P11.couple
#check P11.couple_cliques
#check P11.couple_frames
#check P11.couple_samples
#check P11.det_one_sub
#check P11.enlarged_exists
#check P11.factor_clusters
#check P11.first_fit_exists
#check P11.independent_columns
#check P11.intervals_round
#check P11.isometry_of_equal_gram
#check P11.ordinary_dual
#check P11.perfect_by_height
#check P11.perfect_from_prefix
#check P11.real_dual
#check P11.rounded_compact
#check P11.sample_dpp
#check P11.sample_injective
#check P11.sample_marginal
#check P11.sample_one
#check P11.support_perm
#check P11.two_cliques
#check P11C.Edge.B_eq
#check P11C.Edge.minus_eq
#check P11C.Edge.minus_nonneg
#check P11C.Edge.overlap
#check P11C.Edge.plus_eq
#check P11C.Edge.plus_nonneg
#check P11C.Edge.root_eq
#check P11C.Edge.shift_le
#check P11C.Edge.shift_nonneg
#check P11C.Edge.split
#check P11C.Site.dot_lift
#check P11C.Site.r_nonneg
#check P11C.Site.r_sq
#check P11C.Split.loss
#check P11C.Split.shift
#check P11C.Split.sq_other
#check P11C.attained
#check P11C.cauchy_gap
#check P11C.contraction_cycle
#check P11C.cos_angle
#check P11C.decompose
#check P11C.defect_bound
#check P11C.dir_norm
#check P11C.dot_unit
#check P11C.energy
#check P11C.even_path
#check P11C.factor
#check P11C.flat_cycle
#check P11C.four_ip
#check P11C.four_norm
#check P11C.frame_close
#check P11C.frame_edge
#check P11C.frame_last
#check P11C.frame_path
#check P11C.frame_unit
#check P11C.frame_value
#check P11C.ip_factor
#check P11C.occ_half
#check P11C.occ_ip
#check P11C.occ_ray
#check P11C.occupied_idem
#check P11C.occupied_sym
#check P11C.path_sum
#check P11C.perp_bound
#check P11C.projection_cycle
#check P11C.ray_cos
#check P11C.ray_hi
#check P11C.ray_lo
#check P11C.ray_orth
#check P11C.ray_path
#check P11C.ray_probability
#check P11C.ray_squared
#check P11C.ray_sym
#check P11C.ray_triangle
#check P11C.ray_unit
#check P11C.residual_angle
#check P11C.scaled_tangent
#check P11C.sharp_bound
#check P11C.shrink
#check P11C.signed
#check P11C.sum_tangent
#check P11C.tangent_half
#check P11C.telescope_edges
#check P11C.total
#check P11C.transverse_ip
#check P11C.transverse_norm
#check P11C.triangle
#check P11C.two_angles
#check P11C.unitDir_mul
#check P11C.unitDir_norm
#check P11C.vector_bound
#check P11Z.Ray.bounded
#check P11Z.expand
#check P11Z.margin
#check P11Z.raw_margin
#check P11Z.scalar
#check P11Z.vector

#print axioms P11.Arc.across
#print axioms P11.Arc.aligned
#print axioms P11.Arc.four_chain
#print axioms P11.Arc.hull
#print axioms P11.Arc.integral_of_covers
#print axioms P11.Arc.threshold
#print axioms P11.Arc.triple
#print axioms P11.BoxInteger.exact_box
#print axioms P11.CaptureUpper.real
#print axioms P11.Chain.Core.large_clique
#print axioms P11.Chain.Core.perfect
#print axioms P11.Chain.binary_path
#print axioms P11.Chain.cut
#print axioms P11.Chain.fan_minimal
#print axioms P11.Chain.fan_weakly_chordal
#print axioms P11.Chain.fan_width
#print axioms P11.Chain.induced_box
#print axioms P11.Chain.lifted
#print axioms P11.Chain.long_values
#print axioms P11.Chain.lower
#print axioms P11.Chain.no_finite_both
#print axioms P11.Chain.no_finite_boxes
#print axioms P11.Chain.no_finite_joint_rank_two
#print axioms P11.Chain.no_finite_one
#print axioms P11.Chain.no_finite_ordinary
#print axioms P11.Chain.no_finite_rank_two
#print axioms P11.Chain.perfect_order
#print axioms P11.Chain.placements
#print axioms P11.Chain.prescribed_dots
#print axioms P11.Chain.projector
#print axioms P11.Chain.proper_box
#print axioms P11.Chain.proper_exact
#print axioms P11.Chain.proper_integral
#print axioms P11.Chain.short_lower
#print axioms P11.Chain.width_lower
#print axioms P11.Chain.winner_bi
#print axioms P11.Chain.winner_size
#print axioms P11.Chain.witness
#print axioms P11.CliqueMass.weighted_top_set
#print axioms P11.Clusters.anchored
#print axioms P11.Cobip.clique_integral
#print axioms P11.Cobip.exact_hull
#print axioms P11.Cobip.joint_integral
#print axioms P11.Cobip.star_exact
#print axioms P11.CoronaComparisonKernel.block_contraction
#print axioms P11.CoronaComparisonKernel.capped_of_tip_inequalities
#print axioms P11.CoronaComparisonKernel.capped_uniform
#print axioms P11.CoronaComparisonKernel.capped_upper
#print axioms P11.CoronaComparisonKernel.corona_finite_cauchy
#print axioms P11.CoronaComparisonKernel.nm_coefficients
#print axioms P11.CoronaComparisonKernel.nm_contraction
#print axioms P11.CoronaComparisonKernel.nm_contraction_of_cauchy
#print axioms P11.CoronaComparisonKernel.nm_ones_objective
#print axioms P11.CoronaComparisonKernel.strict_gaps
#print axioms P11.Cotree.perfect
#print axioms P11.Cut.Model.both
#print axioms P11.Cut.Model.cut
#print axioms P11.Cut.Model.five
#print axioms P11.Cut.Model.perimeter
#print axioms P11.Cut.chsh
#print axioms P11.Cut.frame_model
#print axioms P11.Cut.raw_five
#print axioms P11.Cut.transfer
#print axioms P11.Decorated.attained
#print axioms P11.Decorated.box_upper
#print axioms P11.Decorated.geom_upper
#print axioms P11.Decorated.packed
#print axioms P11.Decorated.perfect
#print axioms P11.Decorated.size
#print axioms P11.Decorated.total
#print axioms P11.Decorated.witness
#print axioms P11.Determinantal.compl
#print axioms P11.Determinantal.pair
#print axioms P11.Determinantal.restrict
#print axioms P11.Determinantal.single
#print axioms P11.Eliminate.rounds
#print axioms P11.Eliminate.sparse_factor
#print axioms P11.Eliminate.strong
#print axioms P11.Factors.rounded
#print axioms P11.FirstFit.proper
#print axioms P11.Four.all_halves
#print axioms P11.Four.attain_total
#print axioms P11.Four.attain_tv
#print axioms P11.Four.cograph
#print axioms P11.Four.color_law
#print axioms P11.Four.color_sharp
#print axioms P11.Four.deterministic
#print axioms P11.Four.every_rank
#print axioms P11.Four.higher_obstruction
#print axioms P11.Four.no_strong
#print axioms P11.Four.ordinary
#print axioms P11.Four.perfect
#print axioms P11.Four.real_handle
#print axioms P11.Four.real_rays
#print axioms P11.Four.target_dpp
#print axioms P11.Four.tv_max_lower
#print axioms P11.Four.tv_sum_lower
#print axioms P11.Four.unique_dpp
#print axioms P11.FramePair.strong_iff
#print axioms P11.Gap.alt_both
#print axioms P11.Gap.alt_gap
#print axioms P11.Gap.captured
#print axioms P11.Gap.clique_cover
#print axioms P11.Gap.clique_number
#print axioms P11.Gap.edge_count
#print axioms P11.Gap.induced_box
#print axioms P11.Gap.lifted
#print axioms P11.Gap.minimal
#print axioms P11.Gap.perfectGraph
#print axioms P11.Gap.placements
#print axioms P11.Gap.proper_integral
#print axioms P11.Gap.saturated
#print axioms P11.Gap.separated_both
#print axioms P11.Gap.verified
#print axioms P11.Gap.zero_pattern
#print axioms P11.GapWitness.ambient
#print axioms P11.GapWitness.exact_frames
#print axioms P11.GapWitness.no_law
#print axioms P11.GapWitness.no_rounds
#print axioms P11.GapWitness.not_ranked
#print axioms P11.GapWitness.raise
#print axioms P11.GapWitness.uniformize
#print axioms P11.GapWitness.vertex
#print axioms P11.Growth.equality
#print axioms P11.Growth.rounds
#print axioms P11.Growth.strong
#print axioms P11.Handle.upper
#print axioms P11.House.anchor_slice
#print axioms P11.House.clique_bound
#print axioms P11.House.complement_nonconvex
#print axioms P11.House.convexHull_omissions
#print axioms P11.House.energy_young
#print axioms P11.House.five_vertex_house
#print axioms P11.House.frame_projection
#print axioms P11.House.joined_house
#print axioms P11.House.lowerHull_omissions
#print axioms P11.House.midpoint_budget
#print axioms P11.House.midpoint_gap
#print axioms P11.House.nonconvex
#print axioms P11.House.obstruction
#print axioms P11.House.open_chord_missing
#print axioms P11.House.perfect
#print axioms P11.House.perfect_binary
#print axioms P11.House.sole_hull
#print axioms P11.House.sole_hull_iff
#print axioms P11.House.sole_lower_hull
#print axioms P11.House.some_tip_zero
#print axioms P11.House.squared_overlap
#print axioms P11.House.star_hull
#print axioms P11.House.star_lower_hull
#print axioms P11.House.tilted_projective
#print axioms P11.House.trace_budget
#print axioms P11.House.two_ray_budget
#print axioms P11.IndependentRows.rounded
#print axioms P11.Integral.EqualMass.decompose
#print axioms P11.Integral.perfect_matching
#print axioms P11.Law.old_bound
#print axioms P11.Law.plus
#print axioms P11.Law.rank_one
#print axioms P11.Law.saturated
#print axioms P11.Mark.attach
#print axioms P11.Mark.inclusion
#print axioms P11.Perfect.graft
#print axioms P11.Perfect.integer_round
#print axioms P11.Perfect.multicolor
#print axioms P11.Perfect.rank_one
#print axioms P11.Perfect.rank_or_corank
#print axioms P11.Perfect.replicate
#print axioms P11.Perfect.stable_iff
#print axioms P11.Phase.autocorrelation
#print axioms P11.Phase.bound_by_support
#print axioms P11.Phase.history_witness
#print axioms P11.Phase.ordered_support
#print axioms P11.Phase.slack
#print axioms P11.Phase.supported_bound
#print axioms P11.Poset.comparable_box
#print axioms P11.Poset.comparable_rounds
#print axioms P11.Poset.pack_iff
#print axioms P11.Poset.rounds
#print axioms P11.Rays.bessel
#print axioms P11.Rays.box
#print axioms P11.Rays.full_clique
#print axioms P11.RespectsStar.strong_ambient
#print axioms P11.Rounds.common_max
#print axioms P11.Rounds.iff_real
#print axioms P11.SDD.factor
#print axioms P11.SDD.rounded
#print axioms P11.Slice.IntegralBoxes.between
#print axioms P11.Slice.ambient_transfer
#print axioms P11.Slice.one_budget_exact
#print axioms P11.Slice.paint_two_sided
#print axioms P11.Slice.raw_both_box
#print axioms P11.Slice.truncation
#print axioms P11.Slice.two_sided
#print axioms P11.Strong.obeys
#print axioms P11.Strong.rounding
#print axioms P11.Ten.Small.cut
#print axioms P11.Ten.all_middle_ranks
#print axioms P11.Ten.any_ambient
#print axioms P11.Ten.captured
#print axioms P11.Ten.clique_number
#print axioms P11.Ten.edge_count
#print axioms P11.Ten.equal_gap
#print axioms P11.Ten.every_rank
#print axioms P11.Ten.improved_family
#print axioms P11.Ten.minimal
#print axioms P11.Ten.perfectGraph
#print axioms P11.Ten.projector
#print axioms P11.Ten.raised
#print axioms P11.Ten.relabel_edges
#print axioms P11.Ten.verified
#print axioms P11.Ten.zero_pattern
#print axioms P11.ThresholdBreakpoint.cut_unit_partition
#print axioms P11.ThresholdBreakpoint.sum_step_partition
#print axioms P11.ThresholdBreakpoint.unit_step_partition
#print axioms P11.ThresholdCount.availability_average
#print axioms P11.ThresholdCount.pinned_count_bracket
#print axioms P11.ThresholdRounding.floor_common_offset
#print axioms P11.ThresholdRounding.floor_sub_le_int_bound
#print axioms P11.ThresholdRounding.pinnedFloor_preserves
#print axioms P11.Transport.DS.convex_test
#print axioms P11.Transport.hypersimplex
#print axioms P11.Transport.matching_round
#print axioms P11.Wedge.BiPaint.realize
#print axioms P11.Wedge.Envelope.occupancy
#print axioms P11.Wedge.Envelope.raw_upper
#print axioms P11.Wedge.Ranked.budget_iff
#print axioms P11.Wedge.Ranked.contraction_law
#print axioms P11.Wedge.Ranked.envelope
#print axioms P11.Wedge.Ranked.exact_between
#print axioms P11.Wedge.Ranked.exact_hulls
#print axioms P11.Wedge.Ranked.exact_iff
#print axioms P11.Wedge.Ranked.inco
#print axioms P11.Wedge.Ranked.law_iff
#print axioms P11.Wedge.Ranked.paint_iff
#print axioms P11.Wedge.Ranked.projector_law
#print axioms P11.Wedge.Ranked.vertex_between
#print axioms P11.Wedge.Ranked.vertex_hulls
#print axioms P11.Wedge.anti_sq
#print axioms P11.Wedge.anti_state
#print axioms P11.Wedge.chart
#print axioms P11.Wedge.coordinate
#print axioms P11.Wedge.diagonalize
#print axioms P11.Wedge.gate_add
#print axioms P11.Wedge.gate_adj
#print axioms P11.Wedge.gate_compound
#print axioms P11.Wedge.gate_lift
#print axioms P11.Wedge.gate_orth
#print axioms P11.Wedge.gate_sq
#print axioms P11.Wedge.gate_sub
#print axioms P11.Wedge.hull_iff_weighted
#print axioms P11.Wedge.hull_law
#print axioms P11.Wedge.inco_contraction
#print axioms P11.Wedge.inco_hulls
#print axioms P11.Wedge.inco_hulls_iff
#print axioms P11.Wedge.inco_law
#print axioms P11.Wedge.inco_ranked
#print axioms P11.Wedge.inco_vertex
#print axioms P11.Wedge.lift_iso
#print axioms P11.Wedge.lift_mul
#print axioms P11.Wedge.projective_iff_frame
#print axioms P11.Wedge.ranked_pairwise
#print axioms P11.Wedge.raw_occupancy
#print axioms P11.Wedge.ray_marginal
#print axioms P11.Wedge.reflect_sq
#print axioms P11.Wedge.state_dot
#print axioms P11.Wedge.state_energy
#print axioms P11.Wedge.word_capacity
#print axioms P11.Wedge.word_zero
#print axioms P11.actual_chordal
#print axioms P11.align_one
#print axioms P11.binet
#print axioms P11.bipartite_cert
#print axioms P11.chordal_support
#print axioms P11.coloring_witness
#print axioms P11.coloring_witness_real
#print axioms P11.complete_frame
#print axioms P11.complex_dual
#print axioms P11.compound_mul
#print axioms P11.couple
#print axioms P11.couple_cliques
#print axioms P11.couple_frames
#print axioms P11.couple_samples
#print axioms P11.det_one_sub
#print axioms P11.enlarged_exists
#print axioms P11.factor_clusters
#print axioms P11.first_fit_exists
#print axioms P11.independent_columns
#print axioms P11.intervals_round
#print axioms P11.isometry_of_equal_gram
#print axioms P11.ordinary_dual
#print axioms P11.perfect_by_height
#print axioms P11.perfect_from_prefix
#print axioms P11.real_dual
#print axioms P11.rounded_compact
#print axioms P11.sample_dpp
#print axioms P11.sample_injective
#print axioms P11.sample_marginal
#print axioms P11.sample_one
#print axioms P11.support_perm
#print axioms P11.two_cliques
#print axioms P11C.Edge.B_eq
#print axioms P11C.Edge.minus_eq
#print axioms P11C.Edge.minus_nonneg
#print axioms P11C.Edge.overlap
#print axioms P11C.Edge.plus_eq
#print axioms P11C.Edge.plus_nonneg
#print axioms P11C.Edge.root_eq
#print axioms P11C.Edge.shift_le
#print axioms P11C.Edge.shift_nonneg
#print axioms P11C.Edge.split
#print axioms P11C.Site.dot_lift
#print axioms P11C.Site.r_nonneg
#print axioms P11C.Site.r_sq
#print axioms P11C.Split.loss
#print axioms P11C.Split.shift
#print axioms P11C.Split.sq_other
#print axioms P11C.attained
#print axioms P11C.cauchy_gap
#print axioms P11C.contraction_cycle
#print axioms P11C.cos_angle
#print axioms P11C.decompose
#print axioms P11C.defect_bound
#print axioms P11C.dir_norm
#print axioms P11C.dot_unit
#print axioms P11C.energy
#print axioms P11C.even_path
#print axioms P11C.factor
#print axioms P11C.flat_cycle
#print axioms P11C.four_ip
#print axioms P11C.four_norm
#print axioms P11C.frame_close
#print axioms P11C.frame_edge
#print axioms P11C.frame_last
#print axioms P11C.frame_path
#print axioms P11C.frame_unit
#print axioms P11C.frame_value
#print axioms P11C.ip_factor
#print axioms P11C.occ_half
#print axioms P11C.occ_ip
#print axioms P11C.occ_ray
#print axioms P11C.occupied_idem
#print axioms P11C.occupied_sym
#print axioms P11C.path_sum
#print axioms P11C.perp_bound
#print axioms P11C.projection_cycle
#print axioms P11C.ray_cos
#print axioms P11C.ray_hi
#print axioms P11C.ray_lo
#print axioms P11C.ray_orth
#print axioms P11C.ray_path
#print axioms P11C.ray_probability
#print axioms P11C.ray_squared
#print axioms P11C.ray_sym
#print axioms P11C.ray_triangle
#print axioms P11C.ray_unit
#print axioms P11C.residual_angle
#print axioms P11C.scaled_tangent
#print axioms P11C.sharp_bound
#print axioms P11C.shrink
#print axioms P11C.signed
#print axioms P11C.sum_tangent
#print axioms P11C.tangent_half
#print axioms P11C.telescope_edges
#print axioms P11C.total
#print axioms P11C.transverse_ip
#print axioms P11C.transverse_norm
#print axioms P11C.triangle
#print axioms P11C.two_angles
#print axioms P11C.unitDir_mul
#print axioms P11C.unitDir_norm
#print axioms P11C.vector_bound
#print axioms P11Z.Ray.bounded
#print axioms P11Z.expand
#print axioms P11Z.margin
#print axioms P11Z.raw_margin
#print axioms P11Z.scalar
#print axioms P11Z.vector
