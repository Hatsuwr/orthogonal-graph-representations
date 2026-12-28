module

public import P11.Slice
public import P11.HouseComplement

@[expose] public section

/-!
Two disjoint pools of coordinate colors in ambient dimension |V|. For any
loopless graph the two-sided color hull equals the intersection of the one-sided
hull and the reflection of the complementary one-sided hull.
-/
noncomputable section
open Finset
namespace P11.Slice
open House
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k : ℕ}

/-- Color precisely the vertices of S. There is a unique empty-domain function
when S and the color pool are both empty. -/
def Paint (G : V → V → Prop) (k : ℕ) (S : Finset V) :=
  ∃ c : S → Fin k, ∀ i j : S, G i j → c i ≠ c j

omit [Fintype V] [DecidableEq V] in
theorem Paint.small (hl : ∀ v, ¬ G v v) (S : Finset V) (hs : S.card ≤ k) :
    Paint G k S := by
  obtain ⟨c⟩ : Nonempty (S ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using hs)
  refine ⟨c,fun i j hij e => ?_⟩
  have he := c.injective e
  subst j
  exact hl i hij

omit [Fintype V] in
theorem Paint.bound {S T : Finset V} (h : Paint G k S) (hc : Clique G T) :
    (S ∩ T).card ≤ k := by
  obtain ⟨c,hc'⟩ := h
  let H := S ∩ T
  let f := fun i : H => c ⟨i.val,(mem_inter.mp i.property).1⟩
  have hi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact hc' _ _ (hc _ (mem_inter.mp i.property).2 _ (mem_inter.mp j.property).2 hn) he
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem Paint.project (𝕜 : Type) [RCLike 𝕜] {S : Finset V} (h : Paint G k S)
    (hk : k ≤ Fintype.card V) (hc : Paint G (Fintype.card V - k) Sᶜ) :
    binary S ∈ projective 𝕜 G k := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,hb⟩ := h
  let A := Fin k
  let B := Fin (Fintype.card V - k)
  let e : (A ⊕ B) ≃ V := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
  let f : V → V := fun v => if h : v ∈ S then e (.inl (b ⟨v,h⟩))
    else e (.inr (c ⟨v,mem_compl.mpr h⟩))
  let T := (univ : Finset A).image (fun i => e (.inl i))
  apply color_projective 𝕜 S T f
  · intro i j hij he
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · exact hb ⟨i,hi⟩ ⟨j,hj⟩ hij (by simpa [f,hi,hj] using he)
    · simp [f,hi,hj] at he
    · simp [f,hi,hj] at he
    · exact hc ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩ hij (by simpa [f,hi,hj] using he)
  · unfold T
    have hι : Function.Injective (fun i : A => e (.inl i)) := e.injective.comp Sum.inl_injective
    rw [card_image_of_injective _ hι,card_univ,Fintype.card_fin]
  · intro v
    by_cases hv : v ∈ S <;> simp [f,T,hv]

theorem paint_two_sided (hl : ∀ v, ¬ G v v) {l : ℕ} (hd : Fintype.card V ≤ k + l) :
    hull (fun S => Paint G k S ∧ Paint G l Sᶜ) =
      {p | p ∈ hull (Paint G k) ∧ 1 - p ∈ hull (Paint G l)} :=
  two_sided hd (Paint.small hl) (Paint.small hl)

def cliqueBox (G : V → V → Prop) (k : ℕ) : Set (V → ℝ) :=
  {p | p ∈ cube V ∧ ∀ T, Clique G T → ∑ i ∈ T, p i ≤ (k:ℝ)}

omit [Fintype V] [DecidableEq V] in
theorem cliqueBox_convex : Convex ℝ (cliqueBox G k) := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ a b ha hb hab
  refine ⟨cube_convex hp hq ha hb hab,?_⟩
  intro T hT
  exact ((House.cut_convex k T) (show p ∈ cut k T from ⟨hp,hp' T hT⟩)
    (show q ∈ cut k T from ⟨hq,hq' T hT⟩) ha hb hab).2

omit [Fintype V] in
theorem paint_subset_box : hull (Paint G k) ⊆ cliqueBox G k := by
  apply convexHull_min _ cliqueBox_convex
  rintro p ⟨S,hS,rfl⟩
  refine ⟨binary_mem_cube _,?_⟩
  intro T hT
  simpa [binary,Finset.inter_comm] using
    (show ((S ∩ T).card:ℝ) ≤ k from Nat.cast_le.mpr (hS.bound hT))

theorem raw_subset_box (𝕜 : Type) [RCLike 𝕜] : raw 𝕜 G k ⊆ cliqueBox G k :=
  fun _ hp => ⟨raw_box hp,fun _ hT => clique_bound hp hT⟩

theorem ambient_transfer (𝕜 : Type) [RCLike 𝕜] (hl : ∀ v, ¬ G v v)
    (hk : k ≤ Fintype.card V) (B : Set (V → ℝ)) (hL : projective 𝕜 G k ⊆ B)
    (hU : B ⊆ raw 𝕜 G k)
    (hA : raw 𝕜 G k ⊆ hull (Paint G k))
    (hC : raw 𝕜 G (Fintype.card V - k) ⊆ hull (Paint G (Fintype.card V - k))) :
    convexHull ℝ B = {p | p ∈ hull (Paint G k) ∧ 1 - p ∈ hull (Paint G (Fintype.card V-k))} := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter (compl_convex (convex_convexHull ℝ _)))
    intro p hp
    exact ⟨hA (hU hp),hC (complement_raw hk (hU hp))⟩
  · rw [← paint_two_sided hl (by omega : Fintype.card V ≤ k+(Fintype.card V-k))]
    apply convexHull_min _ (convex_convexHull ℝ B)
    rintro p ⟨S,⟨hS,hS'⟩,rfl⟩
    exact subset_convexHull ℝ B (hL (hS.project 𝕜 hk hS'))

#print axioms paint_two_sided
#print axioms ambient_transfer
end P11.Slice
