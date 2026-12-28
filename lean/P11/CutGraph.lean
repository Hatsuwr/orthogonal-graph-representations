module

public import P11.GapExtras
public import P11.CutRaw

@[expose] public section

/-! A perfect graph on 5k vertices. The core consists of a pentagon
with one chord. Each of its five boundary edges has a private clique
of k−1 new vertices, forming a (k+1)-clique together with the endpoints. -/
noncomputable section
open Finset Function
namespace P11.Decorated
open Cut Wedge

abbrev J := Fin 5
abbrev U := Ten.V
abbrev V (r : ℕ) := U ⊕ (J × Fin r)

def left : J → U := ![1,2,0,3,1]
def right : J → U := ![2,0,3,7,7]
def tip : J → U := ![6,4,5,8,9]
def bag (j : J) : Finset U := {left j,right j,tip j}
def privateTip (i : U) := i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 8 ∨ i = 9

instance : DecidablePred privateTip := fun _ => by unfold privateTip; infer_instance

theorem bag_clique : ∀ j, Clique Ten.E (bag j) := by
  intro j
  have h : ∀ j i i', i ∈ bag j → i' ∈ bag j → i ≠ i' → Ten.E i i' := by decide +kernel
  exact fun i hi i' hi' hn => h j i i' hi hi' hn

theorem distinct : ∀ j, left j ≠ right j ∧ left j ≠ tip j ∧ right j ≠ tip j := by
  decide +kernel

theorem nonadjacent : ∀ i j, privateTip i → privateTip j → ¬ Ten.E i j := by decide +kernel

variable {r : ℕ}

def edge (r : ℕ) : V r → V r → Prop
  | .inl i, .inl j => Ten.E i j
  | .inl i, .inr (j,_) => i ∈ bag j
  | .inr (j,_), .inl i => i ∈ bag j
  | .inr (j,t), .inr (k,u) => j = k ∧ t ≠ u

theorem symm (x y : V r) : edge r x y ↔ edge r y x := by
  rcases x with i|⟨j,t⟩ <;> rcases y with i'|⟨j',t'⟩
  · exact Ten.symm i i'
  · rfl
  · rfl
  · exact and_congr eq_comm ne_comm

theorem simplex (j : J) (t : Fin r) : Simplicial (edge r) (.inr (j,t)) := by
  refine ⟨fun h => h.2 rfl,fun x => symm _ _,?_⟩
  intro x y hx hy hxy
  have f (z : V r) : edge r (.inr (j,t)) z ∨ edge r z (.inr (j,t)) →
      edge r (.inr (j,t)) z := fun e => e.elim id (symm _ _).mp
  replace hx := f _ hx
  replace hy := f _ hy
  rcases x with i|⟨a,u⟩ <;> rcases y with i'|⟨b,v⟩
  · exact bag_clique j i hx i' hy (fun e => hxy (congrArg Sum.inl e))
  · change i ∈ bag b
    rw [← show j = b from hy.1]
    exact hx
  · change i' ∈ bag a
    rw [← show j = a from hx.1]
    exact hy
  · have he : a=b := Eq.trans hx.1.symm hy.1
    exact ⟨he,fun hu => hxy (by rw [he,hu])⟩

theorem perfect (r : ℕ) : Perfect (edge r) := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : ∃ j t, Sum.inr (j,t) ∈ S
  · obtain ⟨j,t,ht⟩ := h
    have hc := (ih _ (erase_ssubset ht)).add_simplicial (notMem_erase _ _) (simplex j t)
    rwa [insert_erase ht] at hc
  have hs : S = S.toLeft.image Sum.inl := by
    ext x
    rcases x with i|⟨j,t⟩
    · simp
    · simp [show Sum.inr (j,t) ∉ S from fun hx => h ⟨j,t,hx⟩]
  rw [hs]
  exact (Ten.perfect S.toLeft).image Sum.inl_injective (fun _ _ => Iff.rfl)

def collapse (r : ℕ) : V r → Ten.Ext r := Sum.map id Prod.snd

lemma preserves (x y : V r) : edge r x y → Ten.graph r (collapse r x) (collapse r y) := by
  rcases x with i|⟨j,t⟩ <;> rcases y with i'|⟨j',t'⟩
  · exact id
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun h => h.2

theorem size (r : ℕ) : Fintype.card (V r) = 5 * (2+r) := by
  simp [V,U,J,Ten.V]
  omega

#print axioms perfect
#print axioms size
end P11.Decorated
