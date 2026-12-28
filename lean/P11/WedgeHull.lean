module

public import P11.WedgeSpectral

@[expose] public section

/-!
# Exact fixed-ambient hulls from a signed projector bound

The upper transfer diagonalizes arbitrary trace-constrained contractions
over their original field. The lower transfer uses coordinate projectors in
the original ambient dimension. Neither direction adds ambient axes.
-/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace P11
namespace Wedge

variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] {E : V → V → Prop} {r : V → ℕ}
  {𝕜 : Type} [RCLike 𝕜]

theorem Envelope.full_budget (h : Envelope E I C) (hr : Ranked E r)
    {D : Set (V → ℝ)} (hL : projective I 𝕜 E (Fintype.card C) ⊆ D)
    (hU : D ⊆ raw I 𝕜 E (Fintype.card C)) :
    convexHull ℝ D = Slice.hull (Budget E (Fintype.card I) (Fintype.card C)) := by
  apply Set.Subset.antisymm
  · exact convexHull_min (hU.trans (h.raw_upper 𝕜)) (convex_convexHull ℝ _)
  · apply convexHull_min _ (convex_convexHull ℝ D)
    rintro p ⟨S,hS,rfl⟩
    obtain ⟨hk,hp⟩ := hr.budget_iff.mp hS
    exact subset_convexHull ℝ D (hL (hp.realize hk))

theorem Envelope.full (h : Envelope E I C) (hr : Ranked E r)
    (hk : Fintype.card C ≤ Fintype.card I)
    {D : Set (V → ℝ)} (hL : projective I 𝕜 E (Fintype.card C) ⊆ D)
    (hU : D ⊆ raw I 𝕜 E (Fintype.card C)) :
    convexHull ℝ D = Slice.hull (BiPaint E (Fintype.card I) (Fintype.card C)) := by
  have he : Budget E (Fintype.card I) (Fintype.card C) =
      BiPaint E (Fintype.card I) (Fintype.card C) := funext fun _ =>
    propext (hr.budget_iff.trans (and_iff_right hk))
  rw [h.full_budget hr hL hU,he]

theorem Envelope.both (h : Envelope E I C) (hr : Ranked E r)
    (hk : Fintype.card C ≤ Fintype.card I) (𝕜 : Type) [RCLike 𝕜] :
    convexHull ℝ (projective I 𝕜 E (Fintype.card C)) =
      Slice.hull (BiPaint E (Fintype.card I) (Fintype.card C)) ∧
    convexHull ℝ (raw I 𝕜 E (Fintype.card C)) =
      Slice.hull (BiPaint E (Fintype.card I) (Fintype.card C)) :=
  ⟨h.full hr hk (Set.Subset.refl _) projective_sub,
    h.full hr hk projective_sub (Set.Subset.refl _)⟩

theorem Envelope.membership (h : Envelope E I C) (hr : Ranked E r)
    (hk : Fintype.card C ≤ Fintype.card I) (𝕜 : Type) [RCLike 𝕜] (p : V → ℝ) :
    (p ∈ convexHull ℝ (projective I 𝕜 E (Fintype.card C)) ↔
      p ∈ Slice.hull (BiPaint E (Fintype.card I) (Fintype.card C))) ∧
    (p ∈ convexHull ℝ (raw I 𝕜 E (Fintype.card C)) ↔
      p ∈ Slice.hull (BiPaint E (Fintype.card I) (Fintype.card C))) := by
  rw [(h.both hr hk 𝕜).1,(h.both hr hk 𝕜).2]
  simp

theorem Envelope.intersection (h : Envelope E I C) (hr : Ranked E r)
    (hk : Fintype.card C ≤ Fintype.card I) (hd : Fintype.card V ≤ Fintype.card I)
    {D : Set (V → ℝ)} (hL : projective I 𝕜 E (Fintype.card C) ⊆ D)
    (hU : D ⊆ raw I 𝕜 E (Fintype.card C)) :
    convexHull ℝ D = {p | p ∈ Slice.hull (Slice.Paint E (Fintype.card C)) ∧
      1 - p ∈ Slice.hull (Slice.Paint E (Fintype.card I - Fintype.card C))} := by
  rw [h.full hr hk hL hU]
  exact Slice.paint_two_sided hr.loopless (by omega)

theorem Envelope.vertex (h : Envelope E V C) (hr : Ranked E r)
    (hk : Fintype.card C ≤ Fintype.card V) (𝕜 : Type) [RCLike 𝕜] :
    convexHull ℝ (House.projective 𝕜 E (Fintype.card C)) =
      Slice.hull (BiPaint E (Fintype.card V) (Fintype.card C)) ∧
    convexHull ℝ (House.raw 𝕜 E (Fintype.card C)) =
      Slice.hull (BiPaint E (Fintype.card V) (Fintype.card C)) := h.both hr hk 𝕜

theorem Envelope.vertex_between (h : Envelope E V C) (hr : Ranked E r)
    (hk : Fintype.card C ≤ Fintype.card V) {D : Set (V → ℝ)}
    (hL : House.projective 𝕜 E (Fintype.card C) ⊆ D)
    (hU : D ⊆ House.raw 𝕜 E (Fintype.card C)) :
    convexHull ℝ D = {p | p ∈ Slice.hull (Slice.Paint E (Fintype.card C)) ∧
      1 - p ∈ Slice.hull (Slice.Paint E (Fintype.card V - Fintype.card C))} :=
  h.intersection hr hk le_rfl hL hU

end Wedge
end P11