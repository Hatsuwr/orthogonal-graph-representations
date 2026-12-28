module

public import P11.Simplicial
public import P11.HouseGraph

@[expose] public section

/-!
# Perfectness by an initial core and later simplicial extensions
-/
open Finset Function
noncomputable section
namespace P11

variable {X : Type} {G H : X → X → Prop} {A : Finset X}

/-- Transfer an induced coloring certificate along equality on its support. -/
lemma Cert.congr_on (c : Cert G A) (he : ∀ i ∈ A, ∀ j ∈ A, G i j ↔ H i j) :
    Cert H A := by
  obtain ⟨T,f,ht,hc,hf⟩ := c
  exact ⟨T,f,ht,fun i hi j hj hn => (he i (ht hi) j (ht hj)).mp (hc i hi j hj hn),
    hf.1,fun i hi j hj h => hf.2 i hi j hj ((he i hi j hj).mpr h)⟩

/-- Adding any sequence of simplicial vertices to an induced perfect graph. -/
theorem perfect_from_prefix [LinearOrder X] (a : X)
    (hs : ∀ i j, G i j ↔ G j i) (hl : ∀ i, ¬ G i i)
    (core : ∀ A : Finset X, (∀ i ∈ A, i < a) → Cert G A)
    (he : ∀ v, a ≤ v → ∀ i j, i ≤ v → j ≤ v → G v i → G v j → i ≠ j → G i j) :
    Perfect G := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : ∀ i ∈ S, i < a
  · exact core S h
  push Not at h
  obtain ⟨i,hi,ha⟩ := h
  let v := S.max' ⟨i,hi⟩
  have hv : v ∈ S := max'_mem _ _
  have ha' : a ≤ v := ha.trans (le_max' _ _ hi)
  let F x y := x ≤ v ∧ y ≤ v ∧ G x y
  have heq x (hx : x ∈ S) y (hy : y ∈ S) : G x y ↔ F x y :=
    ⟨fun hxy => ⟨le_max' _ _ hx,le_max' _ _ hy,hxy⟩,fun hxy => hxy.2.2⟩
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

theorem Perfect.toHouse (h : Perfect G) : House.Perfect G := by
  intro S
  obtain ⟨T,f,ht,hc,hf⟩ := h S
  exact ⟨T,ht,hc,f,hf⟩

end P11