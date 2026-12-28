module

public import P11.Audit
public import P11.GapAudit
public import P11.ChainAudit
public import P11.ArcLayout
public import P11.Dominant

@[expose] public section

/-! Graph verification entry point. See the three imported endpoint audits for
the exterior, fixed-ambient, obstruction, and alternating fan statements. -/
open P11

#print axioms Factors.rounded
#print axioms Eliminate.sparse_factor
#print axioms chordal_support
#print axioms actual_chordal
#print axioms SDD.factor
#print axioms SDD.rounded
#print axioms Arc.triple
#print axioms Arc.four_chain
#print axioms Arc.integral_of_covers
#print axioms Gap.clique_cover
#print axioms Gap.placements
#print axioms Gap.induced_box
#print axioms Gap.proper_integral
#print axioms Gap.minimal