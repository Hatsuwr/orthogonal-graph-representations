module

public import P11.Slots

@[expose] public section

/-! Chain intervals in a finite poset. -/
open Finset Function
noncomputable section
namespace P11
namespace Poset

variable {V C : Type} [PartialOrder V] [Fintype V] [Fintype C]

def co (v w : V) := v < w ∨ w < v

omit [Fintype V] in
lemma chain_insert [DecidableEq V] {T : Finset V} {v : V}
    (hc : Clique co T) (h : ∀ x ∈ T, x < v) : Clique co (insert v T) := by
  intro i hi j hj hn
  rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
  · contradiction
  · exact Or.inr (h _ hj')
  · exact Or.inl (h _ hi')
  · exact hc _ hi' _ hj' hn

theorem weighted_chain (m : V → ℕ) (r : ℕ)
    (hs : ∀ S : Finset V, Clique co S → ∑ v ∈ S, m v ≤ r) :
    ∃ a : V → ℕ, (∀ v, a v + m v ≤ r) ∧ ∀ v w, v < w → a v + m v ≤ a w := by
  classical
  let sets v := univ.filter (fun T : Finset V => Clique co T ∧ ∀ x ∈ T, x < v)
  let cost (T : Finset V) := ∑ x ∈ T, m x
  have hmax (v : V) : ∃ T ∈ sets v, ∀ R ∈ sets v, cost R ≤ cost T :=
    exists_max_image _ cost ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Clique]⟩⟩
  choose T ht hb using hmax
  have hc (v : V) : Clique co (insert v (T v)) :=
    chain_insert (mem_filter.mp (ht v)).2.1 (mem_filter.mp (ht v)).2.2
  have he (v : V) : cost (T v) + m v = cost (insert v (T v)) := by
    have hn : v ∉ T v := fun h => lt_irrefl _ ((mem_filter.mp (ht v)).2.2 v h)
    unfold cost
    rw [add_comm,sum_insert hn]
  refine ⟨fun v => cost (T v),fun v => (he v).trans_le (hs _ (hc v)),?_⟩
  intro v w hvw
  rw [he]
  refine hb w _ (mem_filter.mpr ⟨mem_univ _,hc v,?_⟩)
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hvw
  · exact lt_trans ((mem_filter.mp (ht v)).2.2 _ h) hvw

theorem comparable_box : BoxExact C (co (V:=V)) := by
  apply BoxInteger.exact_box
  intro n m hn hm hs
  obtain ⟨a,ha,hb⟩ := weighted_chain m _ hs
  exact intervals_round hn a ha hm (fun v w h => Or.imp (hb v w) (hb w v) h)

theorem comparable_rounds [DecidableEq C] : Rounds C (co (V:=V)) :=
  comparable_box.rounds

end Poset
end P11