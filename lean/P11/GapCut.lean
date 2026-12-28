module

public import P11.GapTen

@[expose] public section

/-!
# Pointwise uniform cut

Five triangle exclusions combine with the binary CHSH inequality.
This needs only the clique upper bounds, with no assumptions about the
complement's coloring or the probabilities of individual sets.
-/
open Finset Function
noncomputable section
namespace P11
open House Wedge

lemma bits {W : Type} [DecidableEq W] (S : Finset W) (v : W) :
    binary S v = 0 ∨ binary S v = 1 := by
  by_cases h : v ∈ S <;> simp [binary,h]

lemma bit_le {W : Type} [DecidableEq W] (S : Finset W) (v : W) :
    binary S v ≤ 1 :=
  (bits S v).elim (fun h => le_of_eq_of_le h zero_le_one) le_of_eq

lemma chsh (x y z w : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1) :
    y*w ≤ x*z + x*w + y*z + 1 - x - z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> norm_num

lemma binary_sum {W : Type} [DecidableEq W] (A S : Finset W) :
    ∑ i ∈ A, binary S i = ((A ∩ S).card : ℝ) := by
  simp [House.binary]

namespace Ten
variable {S : Finset V}

def Small (S : Finset V) := ∀ A, House.Clique E A → (A ∩ S).card ≤ 2

lemma triangle (S : Finset V) (i j k : V)
    (h : binary S i + binary S j + binary S k ≤ 2) :
    binary S i * binary S j ≤ 1 - binary S k := by
  rcases bits S i with hi|hi <;> rcases bits S j with hj|hj <;>
    rw [hi,hj] at h ⊢ <;> linarith only [h,bit_le S k]

lemma Small.triangle_at (h : Small S) (i j k : V) (hc : P11.Clique E {i,j,k})
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    binary S i + binary S j + binary S k ≤ 2 := by
  have hb : (({i,j,k} ∩ S).card : ℝ) ≤ 2 := by exact_mod_cast h _ hc
  rw [←binary_sum] at hb
  simpa [hij,hik,hjk,add_assoc] using hb

lemma long_edge (S : Finset V)
    (hd : binary S 3 + binary S 7 + binary S 8 ≤ 2)
    (he : binary S 1 + binary S 7 + binary S 9 ≤ 2) :
    binary S 7 + binary S 8 + binary S 9 - 3 + binary S 1 + binary S 3 ≤
      binary S 1 * binary S 3 := by
  rcases bits S 1 with hi|hi <;> rcases bits S 3 with hj|hj <;>
    rw [hi,hj] <;> rw [hi] at he <;> rw [hj] at hd <;>
    linarith only [he,hd,bit_le S 7,bit_le S 8,bit_le S 9]

theorem Small.cut (h : Small S) : S.card ≤ 7 := by
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄⟩ := cliques
  have hc := chsh _ _ _ _ (bits S 0) (bits S 1) (bits S 2) (bits S 3)
  have ha := triangle S _ _ _ (h.triangle_at 0 2 4 h₀ (by decide) (by decide) (by decide))
  have hb := triangle S _ _ _ (h.triangle_at 0 3 5 h₁ (by decide) (by decide) (by decide))
  have hd := triangle S _ _ _ (h.triangle_at 1 2 6 h₂ (by decide) (by decide) (by decide))
  have he := long_edge S (h.triangle_at 3 7 8 h₃ (by decide) (by decide) (by decide))
    (h.triangle_at 1 7 9 h₄ (by decide) (by decide) (by decide))
  have hs : ∑ i, binary S i ≤ 7 := by
    simp [V,Fin.sum_univ_succ]
    linarith only [ha,hb,hc,hd,he]
  rw [binary_sum,univ_inter] at hs
  exact_mod_cast hs

theorem paint_cut (h : Slice.Paint E 2 S) : S.card ≤ 7 :=
  Small.cut fun _ hc => by rw [inter_comm]; exact h.bound hc

theorem both_cut {d : ℕ} (h : Budget E d 2 S) : S.card ≤ 7 :=
  Small.cut fun _ hc => (h _ hc).1

def winner : Finset V := {0,1,4,5,6,7,8}

theorem winner_size : winner.card = 7 := by decide

def color : V → Fin 2 := ![0,0,0,0,1,1,1,1,0,0]

theorem winner_red : Slice.Paint E 2 winner := by
  have ok : ∀ i j, i ∈ winner → j ∈ winner → E i j → color i ≠ color j := by decide +kernel
  exact ⟨fun i => color i,fun i j => ok i j i.property j.property⟩

theorem winner_blue : ∀ i j, i ∉ winner → j ∉ winner → ¬ E i j := by decide +kernel

theorem winner_bi {d : ℕ} (hd : 3 ≤ d) : BiPaint E d 2 winner := by
  refine ⟨winner_red,fun _ => ⟨0,by omega⟩,?_⟩
  exact fun i j h => False.elim (winner_blue _ _ (mem_compl.mp i.property)
    (mem_compl.mp j.property) h)

end Ten
end P11