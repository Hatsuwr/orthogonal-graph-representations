module

public import P11.WedgeAmbient

@[expose] public section

/-!
# Fractional occupancies of a fixed orthogonal coordinate system

Every fractional coordinate occupancy with integer total is a mixture
of coordinate projectors. For a given family of rays, the capture map is
linear in these occupancies.
-/
open Finset Matrix Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] {E : V → V → Prop}
  {U : Matrix I V ℂ} {q : I → ℝ}

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma coordinate_apply (U : Matrix I V ℂ) (e : C → I) (v : V) (c : C) :
    (Uᴴ * atoms e) v c = conj (U (e c) v) := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (e c) (mem_univ _)]
  · simp [atoms]
  · intro i _ hi
    simp [atoms,hi]

omit [Fintype V] [DecidableEq V] in
theorem coordinate_occupancy (U : Matrix I V ℂ) {T : Finset I}
    (ht : T.card = Fintype.card C) :
    ∃ P : Matrix I C ℂ, Pᴴ * P = 1 ∧ captured (Uᴴ * P) = occupancy U (House.binary T) := by
  let e : C ≃ T := Fintype.equivOfCardEq (by simpa using ht.symm)
  let f (c : C) := (e c).val
  have hi : Injective f := Subtype.val_injective.comp e.injective
  refine ⟨atoms f,?_,?_⟩
  · ext i j
    simp [Matrix.one_apply,atoms_dot,hi.eq_iff]
  · ext v
    rw [occupancy_binary,←sum_coe_sort T (fun i => Complex.normSq (U i v))]
    unfold captured
    apply Fintype.sum_equiv e
    intro c
    simp [coordinate_apply,f]

theorem Envelope.occupancy (h : Envelope E I C) (hU : Rays E U)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ht : ∑ i, q i = Fintype.card C) :
    Wedge.occupancy U q ∈ Slice.hull (Budget E (Fintype.card I) (Fintype.card C)) := by
  let A := Slice.hull (Budget E (Fintype.card I) (Fintype.card C))
  have hc : Convex ℝ A := convex_convexHull ℝ _
  let D := {p | Wedge.occupancy U p ∈ A}
  have hd : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    change Wedge.occupancy U (a • p + b • q) ∈ A
    rw [occupancy_mix]
    exact hc hp hq ha hb hab
  apply Transport.hypersimplex hq ht D hd
  intro T hT
  obtain ⟨P,hP,he⟩ := coordinate_occupancy U hT
  change Wedge.occupancy U (House.binary T) ∈ A
  rw [←he]
  exact weighted_iff.mp (h U P hU hP)

end Wedge
end P11