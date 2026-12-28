module

public import P11.ChainExact
public import P11.ChainGap

@[expose] public section

/-!
# Induced minimality

Every proper induced graph has the stronger property of two-sided
clique-box integrality, for all budgets. The whole graph already fails
ordinary membership in dimension four at rank two.
-/
open Finset Function
noncomputable section
namespace P11.Chain
open Slice Wedge

variable {L : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem proper_integral (G : Core L) (A : Finset (X L)) (ha : A ≠ univ) :
    IntegralBoxes (fun i j : A => G.adj i.val j.val) :=
  proper_box G A ha

theorem proper_exact (G : Core L) (A : Finset (X L)) (ha : A ≠ univ)
    (𝕜 : Type) [RCLike 𝕜] :
    let H := fun i j : A => G.adj i.val j.val
    OneExact 𝕜 H ∧ BothExact 𝕜 H ∧
      (∀ k l, hull (jointPaint H k l) = bothBox H k l) ∧
      (∀ k, hull (Paint H k) = cliqueBox H k) := by
  have h := proper_integral G A ha
  exact ⟨h.one 𝕜,h.both 𝕜,h,integral_one h⟩

theorem fails (G : Core L) (hl : 5 ≤ L) (𝕜 : Type) [RCLike 𝕜] :
    ¬ OneExact 𝕜 G.adj ∧ ¬ BothExact 𝕜 G.adj ∧ ¬ IntegralBoxes G.adj := by
  have hw := witness G hl
  have hd : 2 + 2 ≤ Fintype.card (Fin 4) := by simp
  have hp := hw.actual _ 𝕜 hd
  have h1 : ¬ OneExact 𝕜 G.adj := fun h =>
    hw.outside.1 (h (Fin 4) 2 (projective_sub hp))
  refine ⟨h1,?_,fun h => h1 (h.one _)⟩
  intro h
  have hh := (h (Fin 4) 2 (by simp)).1
  exact hw.outside.2.1 _ (hh ▸ subset_convexHull ℝ _ hp)

theorem fan_minimal (L : ℕ) (ho : L%2=1) (hl : 5 ≤ L)
    (𝕜 : Type) [RCLike 𝕜] :
    let G := (fan L ho).adj
    Fintype.card (X L) = 2*L+4 ∧ Perfect G ∧ (∀ i j, G i j ↔ G j i) ∧
    ¬ OneExact 𝕜 G ∧ ¬ BothExact 𝕜 G ∧ ¬ IntegralBoxes G ∧
    (∀ A : Finset (X L), A ≠ univ →
      let H := fun i j : A => G i.val j.val
      IntegralBoxes H ∧ OneExact 𝕜 H ∧ BothExact 𝕜 H) := by
  obtain ⟨h1,h2,h3⟩ := fails (fan L ho) hl 𝕜
  refine ⟨size _,(fan L ho).perfect,(fan L ho).symmetric,h1,h2,h3,?_⟩
  intro A ha
  have hp := proper_integral (fan L ho) A ha
  exact ⟨hp,hp.one 𝕜,hp.both 𝕜⟩

/-- A relabelled smaller graph need only be given by an induced embedding. -/
theorem smaller (G : Core L) {H : W → W → Prop}
    (hs : Fintype.card W < Fintype.card (X L)) {f : W → X L}
    (hf : Injective f) (he : ∀ i j, H i j ↔ G.adj (f i) (f j)) :
    IntegralBoxes H ∧ Perfect H ∧ (∀ i j, H i j ↔ H j i) := by
  have hG : H = twins G.adj f := funext fun i => funext fun j => propext (he i j)
  have hn : ¬ Surjective f := fun hh => hs.not_ge (Fintype.card_le_of_surjective _ hh)
  rw [hG]
  exact ⟨induced_box G hf hn,G.perfect.twins f,fun i j => G.symmetric _ _⟩

end P11.Chain
