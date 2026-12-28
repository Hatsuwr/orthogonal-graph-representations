module

public import P11.ChainTight
public import P11.ChainRows
public import P11.GapBoundary
public import P11.GapLift

@[expose] public section

/-! The exact rational chain gap for every odd L at least five. -/
open Finset Function
noncomputable section
namespace P11.Chain
open Wedge

variable {L : ℕ}

lemma size (L : ℕ) : Fintype.card (X L) = 2*L+4 := by
  simp [X,Node,Fintype.card_sum]
  omega

def gap (L : ℕ) : ℝ := (∑ i, profile L i) - bound L

theorem lower (G : Core L) : 7/34 - 1/(L : ℝ) ≤ gap L := by
  have hl := G.positive
  have hp : 0 < (L : ℝ) := by exact_mod_cast hl
  have hbound : 2*(bound L : ℝ) = 3*L+5 := by
    have ho := G.odd
    exact_mod_cast (show 2*bound L = 3*L+5 by unfold bound; omega)
  have hsum : (L : ℝ) * (1/2 + (1 - 1/(L : ℝ)^2)) ≤
      ∑ i ∈ range L, (atNode (profile L) i + atTip (profile L) i) := by
    have hh (i : ℕ) (hi : i ∈ range L) :
        1/2 + (1 - 1/(L : ℝ)^2) ≤ atNode (profile L) i + atTip (profile L) i := by
      have hi' := mem_range.mp hi
      simp only [atNode,atTip,dite_eq_left hi',dite_eq_left (Nat.lt_succ_of_lt hi'),
        center_value hl]
      exact add_le_add le_rfl (short_lower hl _)
    simpa [mul_add] using sum_le_sum hh
  have hc : (L : ℝ) * (1/(L : ℝ)^2) = 1/(L : ℝ) := by field_simp
  obtain ⟨ha,hd,he⟩ := long_values (L:=L)
  rw [gap,split_sum,ha,hd,he,show profile L (b L) = 1/2 from center_value hl _]
  linarith only [hbound,hsum,hc]

theorem positive (G : Core L) (hL : 5 ≤ L) : 0 < gap L := by
  have h0 : (5 : ℝ) ≤ L := by exact_mod_cast hL
  apply lt_of_lt_of_le _ (lower G)
  rw [sub_pos,div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem witness (G : Core L) (hL : 5 ≤ L) :
    GapWitness G.adj 2 (profile L) (fun _ => 1) (bound L) (gap L) := by
  refine ⟨G.perfect,G.symmetric,?_,?_,?_,?_,positive G hL⟩
  · intro S hs
    simpa using cut hs
  · intro N hn
    exact ⟨winner L,winner_bi G hn,by simp [winner_size G]⟩
  · intro J 𝕜 _ _ _ hd
    exact pad_projective (projector G 𝕜) (by simpa using hd)
  · simp [score,gap]

theorem fan_witness (L : ℕ) (ho : L % 2 = 1) (hl : 5 ≤ L) :
    GapWitness (fan L ho).adj 2 (profile L) (fun _ => 1) (bound L) (gap L) :=
  witness _ hl

theorem lifted (G : Core L) (hl : 5 ≤ L) (r : ℕ) :
    GapWitness (completeJoin G.adj (fun i j : Fin r => i ≠ j)) (2+r)
      (Sum.elim (profile L) (fun _ => 1)) (Sum.elim (fun _ => 1) (fun _ => L/2+2))
      (bound L + r*(L/2+2)) (gap L) := by
  have h := (witness G hl).raise (Fin r) (L/2+2) (by
    simp
    have ho := G.odd
    unfold bound
    omega)
  rw [Fintype.card_fin] at h
  exact h

end P11.Chain