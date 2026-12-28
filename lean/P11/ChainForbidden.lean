module

public import P11.ChainMinimal

@[expose] public section

/-!
# No finite list of forbidden induced subgraphs

This theorem remains true when the host graph is required to be perfect.
It does not require a heredity assumption about the two-sided property.
-/
open Finset Function
noncomputable section
namespace P11.Chain
open Slice Wedge

structure Pattern where
  X : Type
  finite : Fintype X
  dec : DecidableEq X
  adj : X → X → Prop

attribute [instance] Pattern.finite Pattern.dec

def Occurs {V : Type} (H : Pattern) (G : V → V → Prop) :=
  ∃ f : H.X → V, Injective f ∧ ∀ i j, H.adj i j ↔ G (f i) (f j)

abbrev GraphProperty := ∀ (V : Type) [Fintype V] [DecidableEq V], (V → V → Prop) → Prop

def Characterizes {I : Type} (A : I → Pattern) (P : GraphProperty) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : V → V → Prop),
    Perfect G → (∀ i j, G i j ↔ G j i) →
      (P V G ↔ ∀ i, ¬ Occurs (A i) G)

variable {I : Type} [Fintype I]

theorem no_finite (P : GraphProperty)
    (good : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : V → V → Prop),
      IntegralBoxes G → P V G)
    (bad : ∀ (L : ℕ) (ho : L%2=1), 5 ≤ L → ¬ P (X L) (fan L ho).adj)
    (A : I → Pattern) : ¬ Characterizes A P := by
  intro hc
  let N := ∑ i, Fintype.card (A i).X
  let L := 2*N + 5
  have ho : L%2 = 1 := by unfold L; omega
  let G := fan L ho
  apply bad L ho (by unfold L; omega)
  apply (hc _ G.adj G.perfect G.symmetric).mpr
  rintro i ⟨f,hf,he⟩
  have hs : Fintype.card (A i).X ≤ N :=
    single_le_sum (f:=fun j => Fintype.card (A j).X)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hlt : Fintype.card (A i).X < Fintype.card (X L) := by
    rw [size]
    unfold L
    omega
  obtain ⟨hint,hp,hsym⟩ := smaller G hlt hf he
  have hgood := good _ _ hint
  exact (hc _ _ hp hsym).mp hgood i ⟨id,injective_id,fun _ _ => Iff.rfl⟩

theorem no_finite_one (𝕜 : Type) [RCLike 𝕜] (A : I → Pattern) :
    ¬ Characterizes A (fun _ _ _ G => OneExact 𝕜 G) :=
  no_finite _ (fun _ _ _ _ h => h.one 𝕜)
    (fun L ho hl => (fails (fan L ho) hl 𝕜).1) A

theorem no_finite_both (𝕜 : Type) [RCLike 𝕜] (A : I → Pattern) :
    ¬ Characterizes A (fun _ _ _ G => BothExact 𝕜 G) :=
  no_finite _ (fun _ _ _ _ h => h.both 𝕜)
    (fun L ho hl => (fails (fan L ho) hl 𝕜).2.1) A

theorem no_finite_boxes (A : I → Pattern) :
    ¬ Characterizes A (fun _ _ _ G => IntegralBoxes G) :=
  no_finite _ (fun _ _ _ _ h => h)
    (fun L ho hl => (fails (fan L ho) hl ℝ).2.2) A

/-- Already a fixed field, dimension and rank suffice. -/
theorem no_finite_rank_two (J 𝕜 : Type) [Fintype J] [DecidableEq J] [RCLike 𝕜]
    (hd : 4 ≤ Fintype.card J) (A : I → Pattern) :
    ¬ Characterizes A (fun _ _ _ G => projective J 𝕜 G 2 ⊆ hull (Paint G 2)) := by
  apply no_finite
  · intro V _ _ G hg _ hp
    exact hg.one 𝕜 J 2 (projective_sub hp)
  · intro L ho hl h
    have hw := fan_witness L ho hl
    exact hw.outside.1 (h (hw.actual J 𝕜 hd))

theorem no_finite_joint_rank_two (J 𝕜 : Type) [Fintype J] [DecidableEq J] [RCLike 𝕜]
    (hd : 4 ≤ Fintype.card J) (A : I → Pattern) :
    ¬ Characterizes A (fun _ _ _ G =>
      convexHull ℝ (raw J 𝕜 G 2) = hull (BiPaint G (Fintype.card J) 2)) := by
  apply no_finite
  · intro V _ _ G hg
    exact (hg.both 𝕜 J 2 (by omega)).2
  · intro L ho hl h
    have hw := fan_witness L ho hl
    have hp := projective_sub (hw.actual J 𝕜 hd)
    apply hw.outside.2.1 (Fintype.card J)
    rw [←h]
    exact subset_convexHull ℝ _ hp

theorem no_finite_ordinary (𝕜 : Type) [RCLike 𝕜] (A : I → Pattern) :
    ¬ Characterizes A (fun _ _ _ G => House.raw 𝕜 G 2 ⊆ hull (Paint G 2)) := by
  apply no_finite
  · intro V _ _ G hg
    exact hg.one 𝕜 V 2
  · intro L ho hl h
    have hw := fan_witness L ho hl
    exact hw.outside.1 (h (projective_sub (hw.actual (X L) 𝕜 (by rw [size];omega))))

end P11.Chain
