module

public import P11.GapFixture
public import P11.GapLift
public import P11.GapOut

@[expose] public section

/-!
# Uniform separation on perfect graphs in every middle rank

The core is Dot 3's ten-vertex construction. Adding a universal clique
and replacing the new vertices by independent triples preserves the
uniform objective. Multiplying all twin counts multiplies the gap.
-/
open Finset Function
noncomputable section
namespace P11.Ten
open Wedge

theorem verified : GapWitness E 2 p (fun _ => 1) 7 (8/195) := by
  refine ⟨perfect,symm,?_,?_,?_,?_,by norm_num⟩
  · intro S h
    simpa using paint_cut h
  · intro d hd
    exact ⟨winner,winner_bi (by omega),by simp [winner_size]⟩
  · intro J 𝕜 _ _ _ hd
    exact pad_projective (projector 𝕜) (by simpa using hd)
  · simpa [score] using total

/-- The original graph in any ambient dimension at least four. -/
theorem any_ambient (J 𝕜 : Type) [Fintype J] [DecidableEq J] [RCLike 𝕜]
    (hd : 4 ≤ Fintype.card J) :
    House.Perfect E ∧
    p ∈ projective J 𝕜 E 2 ∧
    (∑ i, p i) = 7 + 8/195 ∧
    (∀ S, Slice.Paint E 2 S → S.card ≤ 7) ∧
    (∃ S, BiPaint E (Fintype.card J) 2 S ∧ S.card = 7) ∧
    p ∉ Slice.hull (Slice.Paint E 2) ∧
    p ∉ Slice.hull (BiPaint E (Fintype.card J) 2) ∧
    Slice.hull (BiPaint E (Fintype.card J) 2) ⊂ convexHull ℝ (projective J 𝕜 E 2) :=
  ⟨perfectGraph,verified.actual _ _ hd,total,fun _ => paint_cut,
    ⟨winner,winner_bi (by omega),winner_size⟩,verified.outside.1,
    verified.outside.2.1 _,verified.strict_hull (𝕜:=𝕜) hd (Set.Subset.refl _)⟩

abbrev Ext (r : ℕ) := V ⊕ Fin r

def graph (r : ℕ) := completeJoin E (fun i j : Fin r => i ≠ j)

def profile (r : ℕ) : Ext r → ℝ := Sum.elim p (fun _ => 1)
def weights (r : ℕ) : Ext r → ℕ := Sum.elim (fun _ => 1) (fun _ => 3)

theorem raised (r : ℕ) :
    GapWitness (graph r) (2+r) (profile r) (weights r) (7+r*3) (8/195) := by
  have h := verified.raise (Fin r) 3 (by simp [V])
  rw [Fintype.card_fin] at h
  exact h

def count (r m : ℕ) (i : Ext r) := m * weights r i

abbrev Family (r m : ℕ) := Clones (count r m)

def adj (r m : ℕ) := twins (graph r) (Sigma.fst : Family r m → Ext r)

def q (r m : ℕ) : Family r m → ℝ := profile r ∘ Sigma.fst

theorem family_size (r m : ℕ) :
    Fintype.card (Family r m) = m * (10+r*3) := by
  have ha : Fintype.card (Family r m) = ∑ i, count r m i := by
    simp [Family]
  rw [ha]
  simp [count,weights,Ext,Fintype.sum_sum_type,V]
  ring

theorem amplified (r m : ℕ) (hm : 0 < m) :
    GapWitness (adj r m) (2+r) (q r m) (fun _ => 1) (m * (7+r*3)) ((m : ℝ)*(8/195)) :=
  (raised r).uniformize m hm

/-- Prescribe the rank first. No dependence of the graph on the ambient dimension. -/
theorem every_rank {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 0 < m) :
    GapWitness (adj (k-2) m) k (q (k-2) m) (fun _ => 1) (m * (3*k+1))
      ((m : ℝ)*(8/195)) := by
  have h := amplified (k-2) m hm
  rw [show 2 + (k-2) = k by omega,show 7 + (k-2)*3 = 3*k+1 by omega] at h
  exact h

theorem all_middle_ranks {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 0 < m)
    (J 𝕜 : Type) [Fintype J] [DecidableEq J] [RCLike 𝕜]
    (hd : k+2 ≤ Fintype.card J) :
    let G := adj (k-2) m
    let x := q (k-2) m
    Fintype.card (Family (k-2) m) = m * (3*k+4) ∧
    House.Perfect G ∧ (∀ i j, G i j ↔ G j i) ∧ (∀ i, ¬ G i i) ∧
    x ∈ projective J 𝕜 G k ∧
    (∀ S, Slice.Paint G k S → S.card ≤ m * (3*k+1)) ∧
    (∃ S, BiPaint G (Fintype.card J) k S ∧ S.card = m * (3*k+1)) ∧
    (∑ i, x i) = ((m * (3*k+1) : ℕ) : ℝ) + m*(8/195) ∧
    x ∉ Slice.hull (Slice.Paint G k) ∧
    x ∉ Slice.hull (BiPaint G (Fintype.card J) k) ∧
    Slice.hull (BiPaint G (Fintype.card J) k) ⊂ convexHull ℝ (projective J 𝕜 G k) := by
  have h := every_rank hk m hm
  obtain ⟨S,hS,hb⟩ := h.tight (Fintype.card J) (by omega)
  refine ⟨?_,h.perfect.toHouse,h.symm,h.loopless,h.actual J 𝕜 hd,?_,
    ⟨S,hS,by simpa using hb⟩,?_,h.outside.1,h.outside.2.1 _,
    h.strict_hull (𝕜:=𝕜) hd (Set.Subset.refl _)⟩
  · rw [family_size,show 10+(k-2)*3 = 3*k+4 by omega]
  · intro R hR
    simpa using h.upper R hR
  · simpa [score] using h.evaluation

end P11.Ten