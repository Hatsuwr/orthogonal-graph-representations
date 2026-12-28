module

public import P11.ChainBase
public import P11.GapCombin

@[expose] public section

/-!
# The fan, cycle, and complete bipartite cores

The hypotheses allow arbitrary extra cross-edges on a bipartite core.
The prescribed short path and its closing edge carry the gadgets.
-/
open Finset Function
noncomputable section
namespace P11.Chain

variable {L : ℕ}
abbrev Node (L : ℕ) := Fin (L+1)
abbrev X (L : ℕ) := Node L ⊕ Fin L ⊕ Fin 3
abbrev node (i : Node L) : X L := Sum.inl i
abbrev tip (j : Fin L) : X L := Sum.inr (Sum.inl j)
abbrev aux (j : Fin 3) : X L := Sum.inr (Sum.inr j)
abbrev a (L : ℕ) : X L := node 0
abbrev b (L : ℕ) : X L := node (Fin.last L)
abbrev c (L : ℕ) : X L := aux 0
abbrev d (L : ℕ) : X L := aux 1
abbrev e (L : ℕ) : X L := aux 2

def part (i : Node L) : Bool := decide (i.val % 2 = 0)

/-- The old graph contains the alternating cycle and only cross-edges. -/
structure Core (L : ℕ) where
  rel : Node L → Node L → Prop
  symm : ∀ i j, rel i j ↔ rel j i
  cross : ∀ i j, rel i j → part i ≠ part j
  path : ∀ j : Fin L, rel j.castSucc j.succ
  close : rel 0 (Fin.last L)

def fan (L : ℕ) (ho : L % 2 = 1) : Core L where
  rel i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val % 2 = 1) ∨ (j.val = 0 ∧ i.val % 2 = 1)
  symm i j := by tauto
  cross i j h := by
    simp only [part,ne_eq,decide_eq_decide]
    omega
  path _ := Or.inl rfl
  close := Or.inr (Or.inr (Or.inl ⟨rfl,ho⟩))

def cycle (L : ℕ) (ho : L % 2 = 1) : Core L where
  rel i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val = L) ∨ (j.val = 0 ∧ i.val = L)
  symm i j := by tauto
  cross i j h := by
    simp only [part,ne_eq,decide_eq_decide]
    omega
  path _ := Or.inl rfl
  close := Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))

def dense (L : ℕ) (ho : L % 2 = 1) : Core L where
  rel i j := part i ≠ part j
  symm _ _ := ne_comm
  cross _ _ := id
  path j := (fan L ho).cross _ _ ((fan L ho).path j)
  close := (fan L ho).cross _ _ (fan L ho).close

def height : X L → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr j) => if j = 0 then 1 else 2

/-- Node i meets the center or the private tip corresponding to that endpoint. -/
def attached (i : Node L) (j : Fin 3) :=
  (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = Fin.last L ∧ (j = 0 ∨ j = 2))

namespace Core

variable (G : Core L)

def adj : X L → X L → Prop
  | .inl i,.inl j => G.rel i j
  | .inl i,.inr (.inl j) | .inr (.inl j),.inl i => i = j.castSucc ∨ i = j.succ
  | .inl i,.inr (.inr j) | .inr (.inr j),.inl i => attached i j
  | .inr (.inr i),.inr (.inr j) => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  | _,_ => False

theorem symmetric : ∀ i j, G.adj i j ↔ G.adj j i := by
  rintro (i|i|i) (j|j|j)
  · exact G.symm i j
  all_goals first | rfl | exact or_comm

theorem loopless : ∀ i, ¬ G.adj i i := by
  rintro (i|i|i)
  · exact fun h => G.cross _ _ h rfl
  · exact id
  · simp [adj]

include G
theorem odd : L % 2 = 1 := by
  have h := G.cross _ _ G.close
  simp [part] at h
  omega

theorem positive : 0 < L := by
  have h := G.odd
  omega

theorem core_cert (A : Finset (X L)) (ha : ∀ v ∈ A, height v = 0) : Cert G.adj A := by
  apply bipartite_cert G.symmetric (Sum.elim part (fun _ => false))
  have hs (x) (hx : x ∈ A) : ∃ i, x = node i := by
    have h := ha x hx
    rcases x with i|j|k
    · exact ⟨i,rfl⟩
    · simp [height] at h
    · by_cases hk : k = 0 <;> simp [height,hk] at h
  intro x hx y hy e
  obtain ⟨i,rfl⟩ := hs x hx
  obtain ⟨j,rfl⟩ := hs y hy
  exact G.cross i j e

end Core
end P11.Chain
