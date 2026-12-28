module

public import P11.ChainMinimal
public import P11.GapTheorem

@[expose] public section

/-! Relabelling the four-cycle fan proves induced minimality for the ten-vertex graph. -/
open Finset Function
noncomputable section
namespace P11.Ten
open Chain Slice

def core3 := fan 3 (by decide)

instance : DecidableRel core3.adj := by
  rintro (i|i|i) (j|j|j) <;> simp only [Core.adj,core3,fan,attached] <;> infer_instance

/-- The alternating short path is A₁, B₀, A₀, B₁. -/
def relabel : V → X 3 :=
  ![node 2,node 0,node 1,node 3,tip 1,tip 2,tip 0,c 3,e 3,d 3]

def label : X 3 → V :=
  Sum.elim ![1,2,0,3] (Sum.elim ![6,4,5] ![7,9,8])

theorem inverse_left : LeftInverse label relabel := by
  unfold LeftInverse
  decide +kernel

theorem inverse_right : RightInverse label relabel := by
  unfold RightInverse LeftInverse
  decide +kernel

theorem relabel_edges : ∀ i j, E i j ↔ core3.adj (relabel i) (relabel j) := by
  decide +kernel

theorem proper_integral (A : Finset V) (ha : A ≠ univ) :
    IntegralBoxes (fun i j : A => E i.val j.val) := by
  let f : A → X 3 := fun i => relabel i
  have hi : Injective f := inverse_left.injective.comp Subtype.val_injective
  have hn : Fintype.card A < Fintype.card (X 3) := by
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ha⟩)
    simpa [V,size] using h
  exact (smaller core3 hn hi (fun i j => relabel_edges i j)).1

theorem minimal (𝕜 : Type) [RCLike 𝕜] :
    ¬ OneExact 𝕜 E ∧ ¬ BothExact 𝕜 E ∧ ¬ IntegralBoxes E ∧
    (∀ A : Finset V, A ≠ univ →
      let G := fun i j : A => E i.val j.val
      IntegralBoxes G ∧ OneExact 𝕜 G ∧ BothExact 𝕜 G) := by
  have hp := projector 𝕜
  have h1 : ¬ OneExact 𝕜 E := fun h =>
    verified.outside.1 (h (Fin 4) 2 (Wedge.projective_sub hp))
  refine ⟨h1,?_,fun h => h1 (h.one _),?_⟩
  · intro h
    have hh := (h (Fin 4) 2 (by simp)).1
    exact verified.outside.2.1 _ (hh ▸ subset_convexHull ℝ _ hp)
  · intro A ha
    have hg := proper_integral A ha
    exact ⟨hg,hg.one 𝕜,hg.both 𝕜⟩

end P11.Ten
