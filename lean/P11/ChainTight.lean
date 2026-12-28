module

public import P11.ChainCut

@[expose] public section

/-! The uniform upper bound is attained with two colors on each side. -/
open Finset Function
noncomputable section
namespace P11.Chain
open House Wedge

variable {L : ℕ}

def keep : X L → Bool
  | .inl i => part i
  | .inr (.inl _) => true
  | .inr (.inr i) => decide (i ≠ 0)

def shade : X L → Fin 2
  | .inl _ => 0
  | .inr _ => 1

def winner (L : ℕ) := (univ : Finset (X L)).filter (fun i => keep i)

theorem same_side (G : Core L) :
    ∀ i j, G.adj i j → keep i = keep j → shade i ≠ shade j := by
  rintro (i|i|i) (j|j|j) he h
  · exact (G.cross _ _ he h).elim
  all_goals try first | exact zero_ne_one | exact one_ne_zero | contradiction
  rcases he with ⟨rfl,hn⟩|⟨rfl,hn⟩ <;> simp [keep,hn] at h

theorem winner_bi (G : Core L) {N : ℕ} (hN : 4 ≤ N) : BiPaint G.adj N 2 (winner L) := by
  constructor
  · refine ⟨fun i => shade i,fun i j he => same_side G _ _ he ?_⟩
    exact ((mem_filter.mp i.property).2).trans ((mem_filter.mp j.property).2).symm
  · have hh : 2 ≤ N-2 := by omega
    have hf (i : ↑((winner L)ᶜ : Finset (X L))) : keep i.val = false := by
      simpa [winner] using i.property
    refine ⟨fun i => Fin.castLE hh (shade i.val),?_⟩
    intro i j he hij
    exact same_side G _ _ he ((hf i).trans (hf j).symm)
      (Fin.ext (congrArg (fun x : Fin (N-2) => x.val) hij))

lemma even_sum (n : ℕ) : (∑ i ∈ range (2*n+1), if i%2=0 then (1:ℝ) else 0) = n+1 := by
  induction n with
  | zero => rw [show 2*0+1 = 1 by omega,sum_range_one]; norm_num
  | succ n ih =>
    rw [show 2*n.succ+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      ite_eq_right (by omega),ite_eq_left (by omega)]
    push_cast
    ring

theorem winner_size (G : Core L) : (winner L).card = bound L := by
  have ho := G.odd
  have hs (i : ℕ) (hi : i ∈ range L) :
      atNode (binary (winner L)) i + atTip (binary (winner L)) i =
        (if i%2=0 then (1:ℝ) else 0) + 1 := by
    have hi' := mem_range.mp hi
    simp [atNode,atTip,hi',Nat.lt_succ_of_lt hi',binary,winner,keep,node,tip,part]
  have hh := split_sum (binary (winner L))
  have he : (∑ i ∈ range L, if i%2=0 then (1:ℝ) else 0) = (L/2 : ℕ) + (1 : ℝ) := by
    have h := even_sum (L/2)
    rw [show 2*(L/2)+1 = L by omega] at h
    exact h
  rw [binary_sum,univ_inter,sum_congr rfl hs,sum_add_distrib,he] at hh
  have hb : bound L = L/2 + L + 3 := by unfold bound; omega
  norm_num [binary,winner,b,c,d,e,aux,node,keep,part,ho] at hh
  change ((winner L).card : ℝ) = (L/2 : ℕ) + 1 + (L : ℝ) + 1 + 1 at hh
  rw [hb]
  exact_mod_cast (show ((winner L).card : ℝ) = (L/2 : ℕ) + (L : ℝ) + 3 by linarith only [hh])

end P11.Chain