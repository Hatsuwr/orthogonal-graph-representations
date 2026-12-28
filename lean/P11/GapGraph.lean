module

public import P11.GapPrefix
public import P11.WedgeAmbient

@[expose] public section

/-! The eleven-vertex graph of Dot 3, in the prescribed vertex order. -/
open Finset Function
noncomputable section
namespace P11
namespace Gap

abbrev V := Fin 11
abbrev I := Fin 4

def T : Finset V := {1,3,4,5}
def F₀ : Finset V := {0,2,6}
def F₁ : Finset V := {0,3,7}
def F₂ : Finset V := {1,2,8}
def F₃ : Finset V := {1,4,9}
def F₄ : Finset V := {1,5,10}

def E (i j : V) : Prop :=
  i ≠ j ∧ ((i ∈ T ∧ j ∈ T) ∨ (i ∈ F₀ ∧ j ∈ F₀) ∨
    (i ∈ F₁ ∧ j ∈ F₁) ∨ (i ∈ F₂ ∧ j ∈ F₂) ∨
    (i ∈ F₃ ∧ j ∈ F₃) ∨ (i ∈ F₄ ∧ j ∈ F₄))

instance : DecidableRel E := fun _ _ => by unfold E; infer_instance

theorem loopless (i : V) : ¬ E i i := fun e => e.1 rfl
theorem symm : ∀ i j, E i j ↔ E j i := by decide +kernel

theorem cliques :
    Clique E T ∧ Clique E F₀ ∧ Clique E F₁ ∧ Clique E F₂ ∧ Clique E F₃ ∧ Clique E F₄ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro i hi j hj hn <;> refine ⟨hn,?_⟩
  · exact Or.inl ⟨hi,hj⟩
  · exact Or.inr (Or.inl ⟨hi,hj⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hi,hj⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi,hj⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi,hj⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi,hj⟩))))

lemma single (v : V) : Cotree E {v} := by
  apply Cotree.block
  · simp [Clique]
  · exact fun i _ => loopless i

lemma core : Cotree E (({0} ∪ {1}) ∪ ({2} ∪ {3})) := by
  exact Cotree.join
    (Cotree.split (single 0) (single 1) (by decide) (by decide +kernel))
    (Cotree.split (single 2) (single 3) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem perfect : Perfect E := by
  apply perfect_from_prefix 4 symm loopless
  · intro A hA
    apply core.cert
    have h : ∀ i : V, i < 4 → i ∈ (({0} ∪ {1}) ∪ ({2} ∪ {3}) : Finset V) := by decide
    exact fun _ hi => h _ (hA _ hi)
  · decide +kernel

theorem perfectGraph : House.Perfect E := perfect.toHouse

end Gap
end P11