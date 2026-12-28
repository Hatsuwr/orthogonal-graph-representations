module

public import P11.ChainLayout
public import P11.ChainEnds

@[expose] public section

/-!
# Joint clique-box integrality after a proper induced deletion

The assignment on the whole fan only has to protect surviving triangles.
The embedding formulation also applies to smaller graphs with arbitrary
vertex types, without any relabelling assumption.
-/
open Finset Function
noncomputable section
namespace P11.Chain
open Arc Slice

variable {L : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {G : Core L} {f : W → X L} {k l : ℕ} {S : Finset W}
    {p : W → ℝ} {q : X L → ℝ} {z : X L → Location}

omit [Fintype W] [DecidableEq W] in
lemma large_image (hf : Injective f) {Y : Finset W}
    (hc : House.Clique (twins G.adj f) Y) (hy : 3 ≤ Y.card) :
    ∃ v x y, Bag v x y ∧ Y.image f = {v,x,y} := by
  apply G.large_clique
  · intro a ha b hb hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact hc i hi j hj (fun he => hn (congrArg f he))
  · rwa [card_image_of_injective _ hf]

omit [Fintype W] [DecidableEq W] in
lemma at_most_three (hf : Injective f) {Y : Finset W}
    (hc : House.Clique (twins G.adj f) Y) : Y.card ≤ 3 := by
  by_cases hy : 3 ≤ Y.card
  · obtain ⟨v,x,y,_,he⟩ := large_image hf hc hy
    rw [←card_image_of_injective Y hf,he]
    exact card_le_three
  · omega

omit [Fintype W] in
lemma paint_of_safe (hf : Injective f) (hk : 2 ≤ k)
    (hp : p ∈ cliqueBox (twins G.adj f) k)
    (hs : ∀ Y, House.Clique (twins G.adj f) Y → 3 ≤ Y.card → Y ⊆ S → 2 < ∑ i ∈ Y, p i) :
    Paint (twins G.adj f) k S := by
  apply (G.perfect.twins f).paint_iff.mpr
  intro T ht
  have hc : House.Clique (twins G.adj f) (S ∩ T) :=
    fun _ hi _ hj hn => ht _ (mem_inter.mp hi).2 _ (mem_inter.mp hj).2 hn
  have hsize := at_most_three hf hc
  by_contra! h
  have h2 : k = 2 := by omega
  subst k
  have hh := hp.2 _ hc
  have hg := hs _ hc (by omega) inter_subset_left
  norm_num at hh
  exact (not_lt_of_ge hh) hg

lemma good_color (hf : Injective f)
    (hfit : Fits (univ.image f) q z) {t : ℝ} (ht : t ∈ Time)
    {Y : Finset W} (hc : House.Clique (twins G.adj f) Y) (hy : 3 ≤ Y.card) :
    (Y ⊆ chosen (z ∘ f) (q ∘ f) t → 2 < ∑ i ∈ Y, q (f i)) ∧
    (Y ⊆ (chosen (z ∘ f) (q ∘ f) t)ᶜ → (∑ i ∈ Y, q (f i)) < 1) := by
  obtain ⟨v,x,y,h,he⟩ := large_image hf hc hy
  have hs : ({v,x,y} : Finset _) ⊆ univ.image f := by
    rw [←he]
    exact image_subset_image (subset_univ _)
  rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff] at hs
  obtain ⟨hv,hx,hy'⟩ := hs
  obtain ⟨hp,hn⟩ := hfit.2 _ _ _ h hv hx hy' t ht
  have hsum : (∑ i ∈ Y, q (f i)) = q v + (q x + q y) := by
    obtain ⟨h₁,h₂,h₃⟩ := h.distinct G
    rw [←sum_image hf.injOn,he]
    simp [h₁,h₂,h₃]
  rw [hsum,←add_assoc]
  constructor
  · intro hh
    have hg (u) (hu : u ∈ ({v,x,y} : Finset _)) : mark (z u) (q u) t := by
      rw [←he] at hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp (hh hi)).2
    exact hp (hg _ (by simp)) (hg _ (by simp)) (hg _ (by simp))
  · intro hh
    have hg (u) (hu : u ∈ ({v,x,y} : Finset _)) : ¬ mark (z u) (q u) t := by
      rw [←he] at hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact fun h => (mem_compl.mp (hh hi)) (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact hn (hg _ (by simp)) (hg _ (by simp)) (hg _ (by simp))

lemma joint_chosen (hf : Injective f)
    (hfit : Fits (univ.image f) q z) {t : ℝ} (ht : t ∈ Time)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hp : q ∘ f ∈ bothBox (twins G.adj f) k l) :
    jointPaint (twins G.adj f) k l (chosen (z ∘ f) (q ∘ f) t) := by
  refine ⟨paint_of_safe hf hk hp.1 ?_,paint_of_safe hf hl hp.2 ?_⟩
  · intro Y hc hy
    exact (good_color hf hfit ht hc hy).1
  · intro Y hc hy hs
    have hh := (good_color hf hfit ht hc hy).2 hs
    have hcard : (3 : ℝ) ≤ Y.card := by exact_mod_cast hy
    simp only [Pi.sub_apply,Pi.one_apply,Function.comp_apply,sum_sub_distrib,
      sum_const,nsmul_eq_mul,mul_one]
    linarith only [hh,hcard]

theorem induced_box (G : Core L) (hf : Injective f) (ha : ¬ Surjective f) (k l : ℕ) :
    hull (jointPaint (twins G.adj f) k l) = bothBox (twins G.adj f) k l := by
  classical
  by_cases hend : k ≤ 1 ∨ l ≤ 1
  · exact one_budget_exact (G.perfect.twins f) hend
  have hd : univ.image f ≠ univ := by
    intro he
    apply ha
    intro i
    have hi : i ∈ univ.image f := by rw [he];exact mem_univ _
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact ⟨j,hj⟩
  refine Set.Subset.antisymm joint_box ?_
  intro p hp
  let q := Function.extend f p 0
  have he : q ∘ f = p := Function.extend_comp hf _ _
  have hq : ∀ i, q i ∈ UnitInterval := by
    intro i
    unfold q Function.extend
    split
    · exact hp.1.1 _
    · exact anchor_zero
  obtain ⟨z,hz⟩ := placements G hq hd
  rw [←he] at hp ⊢
  refine Arc.hull (z ∘ f) (fun i => hq _) (fun i => hz.1 _) ?_
  intro t ht
  exact joint_chosen hf hz ht (by omega) (by omega) hp

theorem proper_box (G : Core L) (A : Finset (X L)) (ha : A ≠ univ) (k l : ℕ) :
    hull (jointPaint (fun i j : A => G.adj i.val j.val) k l) =
      bothBox (fun i j : A => G.adj i.val j.val) k l := by
  apply induced_box G (f:=@Subtype.val _ (· ∈ A)) Subtype.val_injective _ k l
  intro hs
  apply ha
  apply eq_univ_of_forall
  intro i
  obtain ⟨j,rfl⟩ := hs i
  exact j.property

end P11.Chain