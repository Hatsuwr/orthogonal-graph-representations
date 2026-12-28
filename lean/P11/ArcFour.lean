module

public import P11.ArcCover
public import P11.ArcQuad
public import P11.GapSecond

@[expose] public section

/-!
# The six covering cliques of the eleven-vertex witness

An arbitrary large clique is extended using three of its vertices.
The private triangles and the four-clique are the only necessary bags.
-/
open Finset Function
noncomputable section
namespace P11.Gap
open Arc

def piece : Fin 6 → Finset V := ![T,F₀,F₁,F₂,F₃,F₄]

lemma piece_clique (i : Fin 6) : Clique E (piece i) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := cliques
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

lemma private_size : ∀ i : Fin 6, i ≠ 0 → (piece i).card = 3 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma triangle_cover : ∀ i j k : V, E i j → E j k → E i k →
    ∃ r : Fin 6, i ∈ piece r ∧ j ∈ piece r ∧ k ∈ piece r ∧
      ∀ z, E i z → E j z → E k z → z ∈ piece r := by
  decide +kernel

lemma clique_cover {Y : Finset V} (hy : House.Clique E Y) (hn : 3 ≤ Y.card) :
    ∃ i, Y ⊆ piece i := by
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq hn
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have hx := hR (show x ∈ ({x,y,z} : Finset _) by simp)
  have hy' := hR (show y ∈ ({x,y,z} : Finset _) by simp)
  have hz := hR (show z ∈ ({x,y,z} : Finset _) by simp)
  obtain ⟨i,hi,hj,hk,he⟩ := triangle_cover x y z (hy _ hx _ hy' hxy)
    (hy _ hy' _ hz hyz) (hy _ hx _ hz hxz)
  refine ⟨i,?_⟩
  intro u hu
  by_cases h₁ : x = u
  · exact h₁ ▸ hi
  by_cases h₂ : y = u
  · exact h₂ ▸ hj
  by_cases h₃ : z = u
  · exact h₃ ▸ hk
  exact he u (hy _ hx _ hu h₁) (hy _ hy' _ hu h₂) (hy _ hz _ hu h₃)

variable {A : Finset V} {p : V → ℝ} {z : V → Location}

def errorOn (p : V → ℝ) (z : V → Location) (R : Finset V) :=
  ∀ t ∈ Time, Arc.Balanced (∑ i ∈ R, charge (z i) (p i) t)

theorem six (hz : ∀ i, (z i).1 ∈ UnitInterval)
    (ht : errorOn p z T)
    (h₀ : F₀ ⊆ A → errorOn p z F₀) (h₁ : F₁ ⊆ A → errorOn p z F₁)
    (h₂ : F₂ ⊆ A → errorOn p z F₂) (h₃ : F₃ ⊆ A → errorOn p z F₃)
    (h₄ : F₄ ⊆ A → errorOn p z F₄) : Covers E A p z := by
  refine ⟨hz,?_⟩
  intro Y hY hy hn
  obtain ⟨i,hi⟩ := clique_cover hy hn
  refine ⟨piece i,hi,piece_clique i,?_⟩
  by_cases he : i = 0
  · subst i
    exact ht
  have hh : piece i ⊆ A := by
    rw [←eq_of_subset_of_card_le hi ((private_size i he).le.trans hn)]
    exact hY
  fin_cases i
  · exact ht
  · exact h₀ hh
  · exact h₁ hh
  · exact h₂ hh
  · exact h₃ hh
  · exact h₄ hh

end P11.Gap