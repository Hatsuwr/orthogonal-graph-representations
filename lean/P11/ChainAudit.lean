module

public import P11.ChainForbidden
public import P11.ChainCycles
public import P11.ChainWidth
public import P11.ChainTen

@[expose] public section

/-! Axiom audit of the alternating fan and its proper induced subgraphs. -/
open P11
#print axioms bipartite_cert
#print axioms perfect_by_height
#print axioms Chain.Core.perfect
#print axioms Chain.Core.large_clique
#print axioms Chain.binary_path
#print axioms Chain.cut
#print axioms Chain.winner_bi
#print axioms Chain.winner_size
#print axioms Chain.prescribed_dots
#print axioms Chain.projector
#print axioms Chain.short_lower
#print axioms Chain.long_values
#print axioms Chain.lower
#print axioms Chain.witness
#print axioms Chain.lifted
#print axioms Arc.threshold
#print axioms Arc.hull
#print axioms Arc.aligned
#print axioms Arc.across
#print axioms Chain.placements
#print axioms Slice.raw_both_box
#print axioms Slice.one_budget_exact
#print axioms Chain.induced_box
#print axioms Chain.proper_box
#print axioms Slice.IntegralBoxes.between
#print axioms Chain.proper_integral
#print axioms Chain.proper_exact
#print axioms Chain.fan_minimal
#print axioms Chain.no_finite_one
#print axioms Chain.no_finite_both
#print axioms Chain.no_finite_boxes
#print axioms Chain.no_finite_rank_two
#print axioms Chain.no_finite_joint_rank_two
#print axioms Chain.no_finite_ordinary
#print axioms first_fit_exists
#print axioms FirstFit.proper
#print axioms Chain.perfect_order
#print axioms Chain.fan_weakly_chordal
#print axioms Chain.fan_width
#print axioms Chain.width_lower
#print axioms Ten.relabel_edges
#print axioms Ten.minimal
