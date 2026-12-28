module

public import P11.ChainBag

@[expose] public section

/-!
# Two explicit vertex orders

The first order inserts the core in path order and then the gadgets.
The second order processes one core part before the other.
-/
open Finset Function
noncomputable section
namespace P11.Chain

variable {L : ℕ}

def index : X L → ℕ
  | .inl i => i.val
  | .inr (.inl j) => L+1+j.val
  | .inr (.inr k) => 2*L+1+k.val

def paintIndex : X L → ℕ
  | .inl i => if part i then i.val else L+1+i.val
  | .inr (.inl j) => 2*L+2+j.val
  | .inr (.inr k) => 3*L+2+k.val

theorem index_inj : Injective (@index L) := by
  rintro (i|i|i) (j|j|j) h
  all_goals simp only [index,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at h ⊢
  all_goals omega

theorem paintIndex_inj : Injective (@paintIndex L) := by
  rintro (i|i|i) (j|j|j) h
  all_goals simp only [paintIndex,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at h ⊢
  all_goals try split_ifs at h
  all_goals omega

def Refines (r : X L → ℕ) := ∀ i j, r i < r j → height i ≤ height j

theorem index_refines : Refines (@index L) := by
  rintro (i|i|i) (j|j|j) h
  all_goals simp only [index,height] at h ⊢
  all_goals try split_ifs
  all_goals omega

theorem paint_refines : Refines (@paintIndex L) := by
  rintro (i|i|i) (j|j|j) h
  all_goals simp only [paintIndex,height] at h ⊢
  all_goals try split_ifs at *
  all_goals omega

theorem at_core {v : X L} (hv : height v = 0) : ∃ i, v = node i := by
  rcases v with i|j|k
  · exact ⟨i,rfl⟩
  · contradiction
  · simp [height] at hv
    split at hv <;> contradiction

theorem earlier_neighbors (G : Core L) {r : X L → ℕ} (hr : Refines r)
    {v : X L} (hv : 0 < height v) :
    ∃ x y, G.adj x y ∧ ∀ i, G.adj v i → r i < r v → i = x ∨ i = y := by
  obtain ⟨x,y,h⟩ := exists_bag v hv
  exact ⟨x,y,(h.edges G).2.2,fun i e hi => h.earlier G _ (hr _ _ hi) e⟩

theorem core_priority {G : Core L} {i j : Node L} (e : G.rel i j)
    (hr : paintIndex (node i) < paintIndex (node j)) :
    part i = true ∧ part j = false := by
  have hn := G.cross i j e
  cases hi : part i <;> cases hj : part j <;>
    simp [paintIndex,hi,hj] at hr hn ⊢
  omega

end P11.Chain