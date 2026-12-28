module

public import P11.Hall

@[expose] public section
/-!
# Integral matching in a bipartite graph

We give the finite Hall lemma in the cut form also used by weighted transport.
-/
open Finset Function
namespace P11
namespace Integral
variable {X : Type} [DecidableEq X] {E : X → X → Prop} {A B S T : Finset X}

def Cuts (E : X → X → Prop) (A B : Finset X) :=
  ∀ s ⊆ A, ∀ t ⊆ B, (∀ i ∈ s, ∀ j ∈ B, E i j → j ∈ t) → s.card ≤ t.card

def Match (E : X → X → Prop) (A B : Finset X) :=
  ∃ f : X → X, Set.InjOn f A ∧ ∀ i ∈ A, f i ∈ B ∧ E i (f i)

lemma Match.combine (h₁ : Match E S T) (h₂ : Match E (A \ S) (B \ T))
    (ht : T ⊆ B) : Match E A B := by
  obtain ⟨f,hf,hm⟩ := h₁
  obtain ⟨g,hg,hn⟩ := h₂
  let k i := if i ∈ S then f i else g i
  have hi (i : X) (ha : i ∈ A) : k i ∈ T ↔ i ∈ S := by
    by_cases h : i ∈ S
    · simp [k,h,(hm _ h).1]
    · simp [k,h,(mem_sdiff.mp (hn _ (mem_sdiff.mpr ⟨ha,h⟩)).1).2]
  refine ⟨k,?_,?_⟩
  · intro i hia j hja he
    have hj : i ∈ S ↔ j ∈ S := by rw [←hi _ hia,←hi _ hja,he]
    by_cases h : i ∈ S
    · exact hf h (hj.mp h) (by simpa [k,h,hj.mp h] using he)
    · have h' := mt hj.mpr h
      exact hg (mem_sdiff.mpr ⟨hia,h⟩) (mem_sdiff.mpr ⟨hja,h'⟩)
        (by simpa [k,h,h'] using he)
  · intro i ha
    by_cases h : i ∈ S
    · rw [show k i = f i from by simp [k,h]]
      exact ⟨ht (hm _ h).1,(hm _ h).2⟩
    · rw [show k i = g i from by simp [k,h]]
      obtain ⟨hx,he⟩ := hn _ (mem_sdiff.mpr ⟨ha,h⟩)
      exact ⟨(mem_sdiff.mp hx).1,he⟩

omit [DecidableEq X] in
lemma Cuts.edge (h : Cuts E A B) {x : X} (hx : x ∈ A) :
    ∃ y ∈ B, E x y := by
  by_contra! hn
  have he := h {x} (singleton_subset_iff.mpr hx) ∅ (empty_subset _) (by
    intro i hi j hj hij
    exact False.elim (hn _ hj (mem_singleton.mp hi ▸ hij)))
  simp at he

lemma Cuts.rem (h : Cuts E A B) (ha : S ⊆ A) (hb : T ⊆ B)
    (hc : ∀ i ∈ S, ∀ j ∈ B, E i j → j ∈ T) (he : S.card = T.card) :
    Cuts E (A \ S) (B \ T) := by
  intro U hu W hw hwc
  have hd₁ : Disjoint U S := disjoint_left.mpr (fun _ hy hs => (mem_sdiff.mp (hu hy)).2 hs)
  have hd₂ : Disjoint W T := disjoint_left.mpr (fun _ hy ht => (mem_sdiff.mp (hw hy)).2 ht)
  have hh := h (U ∪ S) (union_subset (hu.trans sdiff_subset) ha)
    (W ∪ T) (union_subset (hw.trans sdiff_subset) hb) (by
      intro i hi j hj he
      by_cases ht : j ∈ T
      · exact mem_union_right _ ht
      · exact mem_union_left _ (hwc _ ((mem_union.mp hi).resolve_right
          (fun hs => ht (hc _ hs _ hj he))) _ (mem_sdiff.mpr ⟨hj,ht⟩) he))
  rw [card_union_of_disjoint hd₁,card_union_of_disjoint hd₂,he] at hh
  exact Nat.le_of_add_le_add_right hh

theorem Cuts.matching (h : Cuts E A B) : Match E A B := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases tight : ∃ S, S ⊂ A ∧ S.Nonempty ∧ ∃ T ⊆ B,
        (∀ i ∈ S, ∀ j ∈ B, E i j → j ∈ T) ∧ S.card = T.card
    · obtain ⟨S,ha,⟨x,hx⟩,T,hb,hc,he⟩ := tight
      have hsub : Cuts E S T := by
        intro U hu W hw hwc
        apply h U (hu.trans ha.1) W (hw.trans hb)
        intro i hi j hj he
        exact hwc _ hi _ (hc _ (hu hi) _ hj he) he
      have hs : A \ S ⊂ A := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨x,ha.1 hx,fun h => (mem_sdiff.mp h).2 hx⟩
      exact (ih S ha hsub).combine (ih _ hs (h.rem ha.1 hb hc he)) hb
    by_cases hn : A.Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy,he⟩ := h.edge hx
      have hs : A \ {x} ⊂ A := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨x,hx,fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)⟩
      have h1 : Match E {x} {y} := by
        refine ⟨fun _ => y,?_,?_⟩
        · exact fun i hi j hj _ => (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
        · simpa using he
      refine h1.combine (ih _ hs ?_) (singleton_subset_iff.mpr hy)
      intro U hu W hw hwc
      by_cases h0 : U.Nonempty
      · have hu' : U ⊂ A := Finset.ssubset_of_subset_of_ssubset hu hs
        have hy' : y ∉ W := fun h => (mem_sdiff.mp (hw h)).2 (mem_singleton_self _)
        have ht : insert y W ⊆ B := insert_subset hy (hw.trans sdiff_subset)
        have hc : ∀ i ∈ U, ∀ j ∈ B, E i j → j ∈ insert y W := by
          intro i hi j hj he
          by_cases h : j = y
          · subst j; exact mem_insert_self _ _
          · exact mem_insert_of_mem (hwc _ hi _ (mem_sdiff.mpr
              ⟨hj,fun hh => h (mem_singleton.mp hh)⟩) he)
        have hh := (h U hu'.1 _ ht hc).lt_of_ne (fun hq =>
          tight ⟨U,hu',h0,_,ht,hc,hq⟩)
        rw [card_insert_of_notMem hy'] at hh
        omega
      · simp [not_nonempty_iff_eq_empty.mp h0]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨id,injective_id.injOn,by simp⟩

theorem perfect_matching [Fintype X] (h : Cuts E univ univ) :
    ∃ f : Equiv.Perm X, ∀ x, E x (f x) := by
  obtain ⟨f,hi,hf⟩ := h.matching
  have hin : Injective f := fun _ _ he => hi (mem_univ _) (mem_univ _) he
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hin,rfl⟩),
    fun x => (hf x (mem_univ _)).2⟩

end Integral
end P11