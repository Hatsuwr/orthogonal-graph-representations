module

public import P11.ChainGreedy

@[expose] public section

/-!
# Treewidth via an elimination ordering

A width-k certificate consists of a simple supergraph together with an
insertion order in which the earlier neighbors of each vertex form
a clique of size at most k. Reversing the order eliminates vertices.
-/
open Finset Function
open scoped Classical
noncomputable section
namespace P11

variable {V : Type} [Fintype V]

def EliminationWidth (G : V → V → Prop) (k : ℕ) :=
  ∃ (F : V → V → Prop) (r : V → ℕ),
    (∀ i j, G i j → F i j) ∧ (∀ i j, F i j ↔ F j i) ∧ (∀ i, ¬ F i i) ∧
    Injective r ∧ ∀ i, Clique F (earlier F r univ i) ∧ (earlier F r univ i).card ≤ k

lemma width_clique {G : V → V → Prop} {k : ℕ} (h : EliminationWidth G k)
    {A : Finset V} (hc : Clique G A) : A.card ≤ k+1 := by
  classical
  rcases A.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨F,r,hg,_,_,hi,hr⟩ := h
  obtain ⟨v,hv,hm⟩ := A.exists_max_image r hn
  have hs : A.erase v ⊆ earlier F r univ v := by
    intro u hu
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    refine mem_filter.mpr ⟨mem_univ _,hg _ _ (hc _ hv _ hu hne.symm),?_⟩
    exact lt_of_le_of_ne (hm u hu) (hi.ne hne)
  have hh := (card_le_card hs).trans (hr v).2
  rw [card_erase_of_mem hv] at hh
  omega

namespace Chain
variable {L : ℕ}

def fill (G : Core L) (x y : X L) :=
  G.adj x y ∨ (x = a L ∧ height y = 0 ∧ x ≠ y) ∨
    (y = a L ∧ height x = 0 ∧ x ≠ y)

lemma fill_symmetric (G : Core L) (x y : X L) : fill G x y ↔ fill G y x := by
  unfold fill
  rw [G.symmetric x y,ne_comm (a:=x) (b:=y)]
  tauto

lemma fan_core_neighbors (ho : L%2=1) (i : Node L) :
    let G := fan L ho
    ∃ x y, (x ≠ y → fill G x y) ∧ ∀ j, fill G (node i) j →
      index j < index (node i) → j = x ∨ j = y := by
  let q : Node L := ⟨i.val-1,by omega⟩
  refine ⟨a L,node q,fun ne => Or.inr (Or.inl ⟨rfl,rfl,ne⟩),?_⟩
  intro j hj hr
  have h : height j ≤ 0 := index_refines _ _ hr
  obtain ⟨u,rfl⟩ := at_core (Nat.eq_zero_of_le_zero h)
  have hr' : u.val < i.val := hr
  have he : u.val = 0 ∨ u.val = i.val - 1 := by
    simp only [fill,Core.adj,fan,a,node,Sum.inl.injEq,Fin.ext_iff,Fin.val_zero] at hj
    omega
  rcases he with he|he
  · exact Or.inl (congrArg node (Fin.ext he))
  · exact Or.inr (congrArg node (Fin.ext he))

lemma fan_neighbors (ho : L%2=1) (v : X L) :
    let G := fan L ho
    ∃ x y, (x ≠ y → fill G x y) ∧ ∀ j, fill G v j →
      index j < index v → j = x ∨ j = y := by
  by_cases hs : 0 < height v
  · obtain ⟨x,y,hxy,h⟩ := earlier_neighbors (fan L ho) index_refines hs
    refine ⟨x,y,fun _ => Or.inl hxy,?_⟩
    rintro i (he|⟨rfl,_,_⟩|⟨_,hz,_⟩) hi
    · exact h _ he hi
    · exact (lt_irrefl 0 hs).elim
    · omega
  obtain ⟨i,rfl⟩ := at_core (Nat.eq_zero_of_not_pos hs)
  exact fan_core_neighbors ho i

theorem fan_width (L : ℕ) (ho : L%2=1) : EliminationWidth (fan L ho).adj 2 := by
  let G := fan L ho
  refine ⟨fill G,index,fun _ _ h => Or.inl h,fill_symmetric G,?_,index_inj,?_⟩
  · intro i
    simp [fill,G.loopless]
  intro i
  obtain ⟨x,y,hxy,h⟩ := fan_neighbors ho i
  have hs : earlier (fill G) index univ i ⊆ {x,y} := by
    intro j hj
    simp only [mem_insert,mem_singleton]
    obtain ⟨_,he,hr⟩ := mem_filter.mp hj
    exact h j he hr
  constructor
  · intro u hu v hv ne
    have h₁ := hs hu
    have h₂ := hs hv
    simp only [mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact (ne rfl).elim
    · exact hxy ne
    · exact (fill_symmetric _ _ _).mp (hxy ne.symm)
    · exact (ne rfl).elim
  · exact (card_le_card hs).trans card_le_two

theorem width_lower (G : Core L) {k : ℕ} (hk : EliminationWidth G.adj k) : 2 ≤ k := by
  have h := width_clique hk ((Bag.center (L:=L)).clique G)
  obtain ⟨h₁,h₂,h₃⟩ := (Bag.center (L:=L)).distinct G
  simp [h₁,h₂,h₃] at h
  omega

end Chain
end P11