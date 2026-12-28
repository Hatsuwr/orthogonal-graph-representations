module

public import P11.ChainRestriction

@[expose] public section

/-!
# Consequences for the two ordinary formulations

Both clique boxes describe only marginals. Every two-sided coloring
has a coordinate realization in the stated dimension, so the integral
box case gives the exact hull of both projectors and positive contractions.
-/
open Finset Function
noncomputable section
namespace P11.Slice
open Wedge

variable {V J 𝕜 : Type} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] [RCLike 𝕜]
    {G : V → V → Prop} {k l : ℕ}

/-- Integrality for every pair of color budgets. -/
def IntegralBoxes (G : V → V → Prop) :=
  ∀ k l, hull (jointPaint G k l) = bothBox G k l

/-- Universal one-sided membership for contractions. -/
def OneExact (𝕜 : Type) [RCLike 𝕜] (G : V → V → Prop) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (k : ℕ),
    Wedge.raw I 𝕜 G k ⊆ hull (Paint G k)

/-- Exact simultaneous hull in every fixed dimension and rank. -/
def BothExact (𝕜 : Type) [RCLike 𝕜] (G : V → V → Prop) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (k : ℕ), k ≤ Fintype.card I →
    convexHull ℝ (Wedge.projective I 𝕜 G k) = hull (BiPaint G (Fintype.card I) k) ∧
    convexHull ℝ (Wedge.raw I 𝕜 G k) = hull (BiPaint G (Fintype.card I) k)

lemma integral_one (h : IntegralBoxes G) (k : ℕ) :
    hull (Paint G k) = cliqueBox G k := by
  refine Set.Subset.antisymm paint_subset_box ?_
  intro p hp
  apply joint_subset (l:=Fintype.card V)
  rw [h _ _]
  refine ⟨hp,?_,?_⟩
  · intro i
    have hi := hp.1 i
    simp only [Pi.sub_apply,Pi.one_apply]
    constructor <;> linarith
  · intro T _
    calc
      _ ≤ ∑ _ ∈ T, (1:ℝ) := sum_le_sum (fun i _ => sub_le_self 1 (hp.1 i).1)
      _ = (T.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_univ T

theorem IntegralBoxes.one (h : IntegralBoxes G) (𝕜 : Type) [RCLike 𝕜] : OneExact 𝕜 G := by
  intro I _ _ k p hp
  rw [integral_one h]
  exact raw_in_box hp

theorem IntegralBoxes.between (h : IntegralBoxes G) (hk : k ≤ Fintype.card J)
    {D : Set (V → ℝ)} (hL : Wedge.projective J 𝕜 G k ⊆ D)
    (hU : D ⊆ Wedge.raw J 𝕜 G k) :
    convexHull ℝ D = hull (BiPaint G (Fintype.card J) k) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro p hp
    change p ∈ hull (jointPaint G k (Fintype.card J-k))
    rw [h _ _]
    exact raw_both_box (hU hp)
  · apply convexHull_mono
    rintro _ ⟨S,hS,rfl⟩
    exact hL (hS.realize hk)

theorem IntegralBoxes.both (h : IntegralBoxes G) (𝕜 : Type) [RCLike 𝕜] : BothExact 𝕜 G := by
  intro I _ _ k hk
  exact ⟨h.between hk (Set.Subset.refl _) projective_sub,
    h.between hk projective_sub (Set.Subset.refl _)⟩

theorem IntegralBoxes.ordinary (h : IntegralBoxes G) (𝕜 : Type) [RCLike 𝕜]
    (hk : k ≤ Fintype.card V) :
    convexHull ℝ (House.raw 𝕜 G k) = hull (BiPaint G (Fintype.card V) k) :=
  (h.both 𝕜 V k hk).2

end P11.Slice
