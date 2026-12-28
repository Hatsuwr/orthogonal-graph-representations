module

public import P11.ChainGraph

@[expose] public section

/-! Exactly the designated triangles are the cliques of order at least three. -/
open Finset Function
noncomputable section
namespace P11.Chain

variable {L : ℕ}

/-- First vertex is the last attached vertex in this triangle. -/
inductive Bag : X L → X L → X L → Prop
  | short (i : Fin L) : Bag (tip i) (node i.castSucc) (node i.succ)
  | center : Bag (c L) (a L) (b L)
  | left : Bag (d L) (a L) (c L)
  | right : Bag (e L) (b L) (c L)

lemma exists_bag (v : X L) (hv : 0 < height v) : ∃ x y, Bag v x y := by
  rcases v with i|j|k
  · exact (Nat.not_lt_zero _ hv).elim
  · exact ⟨_,_,.short j⟩
  · fin_cases k
    · exact ⟨_,_,.center⟩
    · exact ⟨_,_,.left⟩
    · exact ⟨_,_,.right⟩

variable (G : Core L) {v x y : X L}

lemma Bag.edges (h : Bag v x y) : G.adj v x ∧ G.adj v y ∧ G.adj x y := by
  cases h with
  | short i => exact ⟨Or.inl rfl,Or.inr rfl,G.path i⟩
  | center => exact ⟨Or.inl ⟨rfl,Or.inl rfl⟩,Or.inr ⟨rfl,Or.inl rfl⟩,G.close⟩
  | left => exact ⟨Or.inl ⟨rfl,Or.inr rfl⟩,Or.inr ⟨rfl,by decide⟩,Or.inl ⟨rfl,Or.inl rfl⟩⟩
  | right => exact ⟨Or.inr ⟨rfl,Or.inr rfl⟩,Or.inr ⟨rfl,by decide⟩,Or.inr ⟨rfl,Or.inl rfl⟩⟩

lemma Bag.earlier (h : Bag v x y) (i : X L) (hi : height i ≤ height v) (he : G.adj v i) :
    i = x ∨ i = y := by
  cases h with
  | short j =>
    rcases i with i|i|i
    · exact he.imp (congrArg Sum.inl) (congrArg Sum.inl)
    · contradiction
    · contradiction
  | center =>
    rcases i with i|i|i
    · exact he.imp (fun a => congrArg Sum.inl a.1) (fun a => congrArg Sum.inl a.1)
    · contradiction
    · fin_cases i <;> simp [height,Core.adj] at hi he
  | left =>
    rcases i with i|i|i
    · left
      simpa [a,node,d,aux,Core.adj,attached] using he
    · contradiction
    · right
      simpa [c,d,aux,Core.adj] using he
  | right =>
    rcases i with i|i|i
    · left
      simpa [b,node,e,aux,Core.adj,attached] using he
    · contradiction
    · right
      simpa [c,e,aux,Core.adj] using he

lemma Bag.clique (h : Bag v x y) : House.Clique G.adj {v,x,y} := by
  obtain ⟨hvx,hvy,hxy⟩ := h.edges G
  have hxv := (G.symmetric _ _).mp hvx
  have hyv := (G.symmetric _ _).mp hvy
  have hyx := (G.symmetric _ _).mp hxy
  intro i hi j hj hn
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | assumption | exact (hn rfl).elim

include G in
lemma Bag.distinct (h : Bag v x y) : v ≠ x ∧ v ≠ y ∧ x ≠ y := by
  obtain ⟨hvx,hvy,hxy⟩ := h.edges G
  exact ⟨fun he => G.loopless _ (he ▸ hvx),fun he => G.loopless _ (he ▸ hvy),
    fun he => G.loopless _ (he ▸ hxy)⟩

namespace Core

theorem perfect : Perfect G.adj := by
  apply perfect_by_height height G.symmetric G.loopless G.core_cert
  intro z hz i j hi hj ei ej hn
  obtain ⟨x,y,h⟩ := exists_bag z hz
  obtain ⟨_,_,hxy⟩ := h.edges G
  rcases h.earlier G i hi ei with rfl|rfl <;>
    rcases h.earlier G j hj ej with he|he
  · exact (hn he.symm).elim
  · exact he.symm ▸ hxy
  · exact he.symm ▸ (G.symmetric _ _).mp hxy
  · exact (hn he.symm).elim

lemma large_clique {A : Finset (X L)} (hc : House.Clique G.adj A) (ha : 3 ≤ A.card) :
    ∃ v x y, Bag v x y ∧ A = {v,x,y} := by
  by_cases hs : ∀ v ∈ A, height v = 0
  · let f : X L → Bool := Sum.elim part (fun _ => false)
    have hn (i) (hi : i ∈ A) : ∃ j, i = node j := by
      have h := hs i hi
      rcases i with i|j|k
      · exact ⟨i,rfl⟩
      · simp [height] at h
      · by_cases hk : k = 0 <;> simp [height,hk] at h
    have hi : Set.InjOn f A := by
      intro i hi j hj hij
      obtain ⟨u,rfl⟩ := hn i hi
      obtain ⟨w,rfl⟩ := hn j hj
      by_contra ne
      exact G.cross u w (hc _ hi _ hj ne) hij
    have hb := card_le_univ (A.image f)
    rw [card_image_of_injOn hi,Fintype.card_bool] at hb
    omega
  push Not at hs
  obtain ⟨u,hu,hn⟩ := hs
  obtain ⟨v,hv,hmax⟩ := A.exists_max_image height ⟨u,hu⟩
  obtain ⟨x,y,h⟩ := exists_bag v ((Nat.pos_of_ne_zero hn).trans_le (hmax u hu))
  refine ⟨v,x,y,h,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    by_cases he : v = i
    · exact mem_insert.mpr (Or.inl he.symm)
    · simpa only [mem_insert,mem_singleton,Ne.symm he,false_or]
        using h.earlier G _ (hmax _ hi) (hc _ hv _ hi he)
  · obtain ⟨h₁,h₂,h₃⟩ := h.distinct G
    simpa [h₁,h₂,h₃] using ha

end Core
end P11.Chain
