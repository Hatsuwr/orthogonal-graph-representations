module

public import P11.GapPrefix

@[expose] public section

/-! A bipartite induced core followed by successive layers of simplicial vertices. -/
open Finset Function
noncomputable section
namespace P11

variable {X : Type} {G : X → X → Prop} {A : Finset X}

/-- Every induced subgraph that admits two colors has a clique-palette
certificate, including singleton and empty induced graphs. -/
theorem bipartite_cert (hs : ∀ i j, G i j ↔ G j i) (f : X → Bool)
    (h : ∀ i ∈ A, ∀ j ∈ A, G i j → f i ≠ f j) : Cert G A := by
  classical
  by_cases he : ∃ i ∈ A, ∃ j ∈ A, G i j
  · obtain ⟨u,hu,v,hv,e⟩ := he
    have ne : u ≠ v := fun h' => h _ hu _ hv e (congrArg f h')
    refine ⟨{u,v},fun i => if f i then u else v,?_,?_,?_,?_⟩
    · exact insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
    · intro i hi j hj hn
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (hn rfl).elim
      · exact e
      · exact (hs _ _).mp e
      · exact (hn rfl).elim
    · intro i _
      by_cases hi : f i <;> simp [hi]
    · intro i hi j hj e'
      have hij := h i hi j hj e'
      cases a : f i <;> cases b : f j <;> simp [a,b,ne,Ne.symm ne] at hij ⊢
  · rcases A.eq_empty_or_nonempty with ha|⟨v,hv⟩
    · subst A
      exact ⟨∅,id,Subset.rfl,by simp [Clique],by simp [Palette]⟩
    · exact ⟨{v},fun _ => v,singleton_subset_iff.mpr hv,by simp [Clique],
        fun _ _ => mem_singleton_self _,fun i hi j hj e => (he ⟨i,hi,j,hj,e⟩).elim⟩

theorem perfect_by_height (r : X → ℕ)
    (hs : ∀ i j, G i j ↔ G j i) (hl : ∀ i, ¬ G i i)
    (core : ∀ A : Finset X, (∀ i ∈ A, r i = 0) → Cert G A)
    (he : ∀ v, 0 < r v → ∀ i j, r i ≤ r v → r j ≤ r v →
      G v i → G v j → i ≠ j → G i j) : Perfect G := by
  classical
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : ∀ i ∈ S, r i = 0
  · exact core S h
  push Not at h
  obtain ⟨i,hi,ha⟩ := h
  obtain ⟨v,hv,hmax⟩ := S.exists_max_image r ⟨i,hi⟩
  have ha' : 0 < r v := (Nat.pos_of_ne_zero ha).trans_le (hmax i hi)
  let F x y := r x ≤ r v ∧ r y ≤ r v ∧ G x y
  have heq x (hx : x ∈ S) y (hy : y ∈ S) : G x y ↔ F x y :=
    ⟨fun hxy => ⟨hmax x hx,hmax y hy,hxy⟩,fun hxy => hxy.2.2⟩
  have hf x : F x v ↔ F v x := by
    simp only [F,le_refl,true_and,hs x v]
  have hsim : Simplicial F v := by
    refine ⟨fun e => hl _ e.2.2,hf,?_⟩
    intro x y ex ey hn
    have hx := ex.elim id (hf x).mp
    have hy := ey.elim id (hf y).mp
    exact ⟨hx.2.1,hy.2.1,he v ha' x y hx.2.1 hy.2.1 hx.2.2 hy.2.2 hn⟩
  have c : Cert F (S.erase v) :=
    (ih _ (erase_ssubset hv)).congr_on fun x hx y hy =>
      heq x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have g := c.add_simplicial (notMem_erase _ _) hsim
  rw [insert_erase hv] at g
  exact g.congr_on fun x hx y hy => (heq x hx y hy).symm

end P11