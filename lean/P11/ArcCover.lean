module

public import P11.ArcWalk
public import P11.GapCut
public import P11.ChainExact

@[expose] public section

/-!
# A sufficient certificate for two-sided clique-box integrality

Each surviving clique with at least three vertices needs to lie in
some clique whose indicator-count error is strictly less than one.
Different maximal cliques may use different arc orientations.
-/
open Finset Function
noncomputable section
namespace P11.Arc
open Slice

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {E : V → V → Prop} {G : W → W → Prop} {A : Finset V}
  {S : Finset W} {p : W → ℝ} {q : V → ℝ} {z : V → Location} {k l : ℕ}

/- Integer cardinalities and an upper discrepancy smaller than one
propagate all upper clique budgets. -/
omit [Fintype W] in
lemma paint (hg : Perfect G) (hk : 2 ≤ k) (hp : p ∈ cliqueBox G k)
    (hb : ∀ Y, House.Clique G Y → 3 ≤ Y.card →
      ∃ T, Y ⊆ T ∧ House.Clique G T ∧ (∑ i ∈ T, (House.binary S i - p i)) < 1) :
    Paint G k S := by
  apply hg.paint_iff.mpr
  intro Y hy
  by_contra! h
  have hsize : 3 ≤ Y.card := by
    have hle : (S ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    omega
  obtain ⟨T,ht,hc,hs⟩ := hb Y hy hsize
  rw [sum_sub_distrib,binary_sum] at hs
  have hcard : k+1 ≤ (T ∩ S).card := by
    rw [inter_comm]
    exact h.trans_le (card_le_card (fun _ hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,ht (mem_inter.mp hi).2⟩))
  have hh : (k : ℝ) + 1 ≤ (T ∩ S).card := by exact_mod_cast hcard
  linarith only [hs,hh,hp.2 _ hc]

lemma joint (hg : Perfect G) (hk : 2 ≤ k) (hl : 2 ≤ l) (hp : p ∈ bothBox G k l)
    (hb : ∀ Y, House.Clique G Y → 3 ≤ Y.card →
      ∃ T, Y ⊆ T ∧ House.Clique G T ∧ Balanced (∑ i ∈ T, (House.binary S i - p i))) :
    jointPaint G k l S := by
  constructor
  · refine paint hg hk hp.1 ?_
    intro Y hy h
    obtain ⟨T,ht,hc,hb⟩ := hb Y hy h
    exact ⟨T,ht,hc,hb.2⟩
  · refine paint hg hl hp.2 ?_
    intro Y hy h
    obtain ⟨T,ht,hc,hb⟩ := hb Y hy h
    refine ⟨T,ht,hc,?_⟩
    have he (i : W) : House.binary Sᶜ i - (1-p) i = -(House.binary S i - p i) := by
      by_cases hi : i ∈ S <;> simp [House.binary,hi]
    simp only [he,sum_neg_distrib]
    linarith only [hb.1]

def Covers (E : V → V → Prop) (A : Finset V) (q : V → ℝ) (z : V → Location) :=
  (∀ i, (z i).1 ∈ UnitInterval) ∧
  ∀ Y ⊆ A, House.Clique E Y → 3 ≤ Y.card →
    ∃ T, Y ⊆ T ∧ House.Clique E T ∧
      ∀ t ∈ Time, Balanced (∑ i ∈ T, charge (z i) (q i) t)

variable {f : W → V}

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma image_clique {Y : Finset W} (hc : House.Clique (twins E f) Y) :
    House.Clique E (Y.image f) := by
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact hc _ hi _ hj (fun h => ne (congrArg f h))

omit [Fintype V] in
theorem Covers.chosen (hc : Covers E (univ.image f) q z)
    (he : Perfect E) (hf : Injective f) (hz : ∀ i, i ∉ univ.image f → q i = 0)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hp : q ∘ f ∈ bothBox (twins E f) k l)
    {t : ℝ} (ht : t ∈ Time) :
    jointPaint (twins E f) k l (Arc.chosen (z ∘ f) (q ∘ f) t) := by
  refine joint (he.twins f) hk hl hp ?_
  intro Y hy hn
  have hh := hc.2 (Y.image f) (image_subset_image (subset_univ Y)) (image_clique hy)
    (by rwa [card_image_of_injective _ hf])
  obtain ⟨T,hs,htc,hb⟩ := hh
  let B := univ.filter (fun i => f i ∈ T)
  have hsub : B.image f ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  refine ⟨B,fun i hi => mem_filter.mpr ⟨mem_univ _,hs (mem_image_of_mem f hi)⟩,?_,?_⟩
  · intro i hi j hj ne
    exact htc _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (hf.ne ne)
  · have ho (i) (hi : i ∈ T) (ho : i ∉ B.image f) : charge (z i) (q i) t = 0 := by
      have hv : i ∉ univ.image f := by
        intro hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        exact ho (mem_image_of_mem f (mem_filter.mpr ⟨hj,hi⟩))
      rw [hz i hv]
      exact zero_charge (hc.1 i) ht
    have heq := sum_subset hsub ho
    rw [sum_image hf.injOn] at heq
    have hh := hb _ ht
    rw [←heq] at hh
    simpa [House.binary,Arc.chosen,charge] using hh

omit [Fintype V] in
theorem integral_of_covers (he : Perfect E) (hf : Injective f)
    (h : ∀ q : V → ℝ, (∀ i, q i ∈ UnitInterval) →
      (∀ i, i ∉ univ.image f → q i = 0) →
      ∃ z, Covers E (univ.image f) q z) : IntegralBoxes (twins E f) := by
  classical
  intro k l
  by_cases hend : k ≤ 1 ∨ l ≤ 1
  · exact one_budget_exact (he.twins f) hend
  refine Set.Subset.antisymm joint_box ?_
  intro p hp
  let q := Function.extend f p 0
  have hq : ∀ i, q i ∈ UnitInterval := by
    intro i
    unfold q Function.extend
    split
    · exact hp.1.1 _
    · exact ⟨le_rfl,zero_le_one⟩
  have hz : ∀ i, i ∉ univ.image f → q i = 0 := by
    intro i hi
    unfold q Function.extend
    split
    · rename_i hx
      obtain ⟨j,hj⟩ := hx
      exact (hi (mem_image.mpr ⟨j,mem_univ _,hj⟩)).elim
    · rfl
  obtain ⟨z,hc⟩ := h q hq hz
  have hp' : q ∘ f = p := Function.extend_comp hf _ _
  rw [←hp'] at hp ⊢
  refine hull (z ∘ f) (fun _ => hq _) (fun _ => hc.1 _) ?_
  exact fun _ ht => hc.chosen he hf hz (by omega) (by omega) hp ht

end P11.Arc
