module

public import P11.GapWitness
public import P11.WedgeLaw

@[expose] public section

/-! Hull consequences of strict separation for actual orthogonal profiles. -/
open Finset Function
noncomputable section
namespace P11
open Wedge

variable {V J 𝕜 : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {E : V → V → Prop} {k b : ℕ} {p : V → ℝ} {w : V → ℕ} {g : ℝ}

namespace GapWitness
variable (h : GapWitness E k p w b g)
include h

theorem strict_hull (hd : k+2 ≤ Fintype.card J)
    {D : Set (V → ℝ)} (hD : projective J 𝕜 E k ⊆ D) :
    Slice.hull (BiPaint E (Fintype.card J) k) ⊂ convexHull ℝ D := by
  constructor
  · apply convexHull_mono
    rintro _ ⟨S,hS,rfl⟩
    exact hD (hS.realize (by omega))
  · intro hs
    exact h.outside.2.1 _ (hs (subset_convexHull ℝ D (hD (h.actual _ _ hd))))

theorem ambient (J 𝕜 : Type) [Fintype J] [DecidableEq J] [RCLike 𝕜]
    (hd : k+2 ≤ Fintype.card J) :
    p ∈ projective J 𝕜 E k ∧ p ∈ raw J 𝕜 E k ∧
    p ∉ Slice.hull (Slice.Paint E k) ∧
    p ∉ Slice.hull (BiPaint E (Fintype.card J) k) ∧
    p ∉ Slice.hull (Budget E (Fintype.card J) k) ∧
    Slice.hull (BiPaint E (Fintype.card J) k) ⊂ convexHull ℝ (projective J 𝕜 E k) ∧
    Slice.hull (BiPaint E (Fintype.card J) k) ⊂ convexHull ℝ (raw J 𝕜 E k) := by
  have hp := h.actual J 𝕜 hd
  exact ⟨hp,projective_sub hp,h.outside.1,h.outside.2.1 _,h.outside.2.2 _,
    h.strict_hull (𝕜:=𝕜) hd (Set.Subset.refl _),
    h.strict_hull (𝕜:=𝕜) hd projective_sub⟩

theorem vertex (𝕜 : Type) [RCLike 𝕜] (hd : k+2 ≤ Fintype.card V) :
    p ∈ House.projective 𝕜 E k ∧ p ∈ House.raw 𝕜 E k ∧
    p ∉ Slice.hull (Slice.Paint E k) ∧
    p ∉ Slice.hull (BiPaint E (Fintype.card V) k) ∧
    p ∉ Slice.hull (Budget E (Fintype.card V) k) ∧
    Slice.hull (BiPaint E (Fintype.card V) k) ⊂ convexHull ℝ (House.projective 𝕜 E k) ∧
    Slice.hull (BiPaint E (Fintype.card V) k) ⊂ convexHull ℝ (House.raw 𝕜 E k) :=
  h.ambient V 𝕜 hd

theorem no_law : ¬ SubsetLaw (Slice.Paint E k) p ∧
    (∀ d, ¬ SubsetLaw (BiPaint E d k) p) ∧ (∀ d, ¬ Weighted E d k p) :=
  ⟨fun hp => h.outside.1 ((hull_law _).mpr hp),
    fun d hp => h.outside.2.1 d ((hull_law _).mpr hp),
    fun d hp => h.outside.2.2 d (weighted_iff.mp hp)⟩

end GapWitness
end P11
