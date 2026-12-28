module

public import P11.GapCombin

@[expose] public section

/-!
# Uniformization of a positive integral objective by independent twins

The exact binary optimum is the same with or without the complementary
coloring, whenever at least two complementary colors are available.
-/
open Finset Function
noncomputable section
namespace P11
open Wedge

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop}
    {k d b : ℕ} {p : V → ℝ} {w : V → ℕ} {g : ℝ}

structure GapWitness (E : V → V → Prop) (k : ℕ)
    (p : V → ℝ) (w : V → ℕ) (b : ℕ) (g : ℝ) : Prop where
  perfect : Perfect E
  symm : ∀ i j, E i j ↔ E j i
  upper : ∀ S, Slice.Paint E k S → ∑ v ∈ S, w v ≤ b
  tight : ∀ d, k + 2 ≤ d → ∃ S, BiPaint E d k S ∧ ∑ v ∈ S, w v = b
  actual : ∀ (J 𝕜 : Type) [Fintype J] [DecidableEq J] [RCLike 𝕜], k + 2 ≤ Fintype.card J →
    p ∈ projective J 𝕜 E k
  evaluation : score (fun v => (w v : ℝ)) p = (b : ℝ) + g
  strict : 0 < g

namespace GapWitness

variable (h : GapWitness E k p w b g)
include h

theorem loopless (i : V) : ¬ E i i := h.perfect.no_loop i

theorem separated (S : Finset V) (hS : Slice.Paint E k S) :
    (∑ v ∈ S, (w v : ℝ)) + g ≤ score (fun v => (w v : ℝ)) p := by
  rw [h.evaluation]
  gcongr
  exact_mod_cast h.upper S hS

theorem not_in_hull {F : Finset V → Prop} (hf : ∀ S, F S → Slice.Paint E k S) :
    p ∉ Slice.hull F := by
  intro hp
  obtain ⟨S,hS,hb⟩ := (hull_iff_weighted F).mp hp (fun i => (w i : ℝ))
  linarith only [hb,h.separated S (hf S hS),h.strict]

theorem outside :
    p ∉ Slice.hull (Slice.Paint E k) ∧
    (∀ d, p ∉ Slice.hull (BiPaint E d k)) ∧
    (∀ d, p ∉ Slice.hull (Budget E d k)) :=
  ⟨h.not_in_hull (fun _ hp => hp),
    fun _ => h.not_in_hull (fun _ hp => hp.1),
    fun _ => h.not_in_hull (fun _ hp => (h.perfect.budget_iff.mp hp).2.1)⟩

theorem uniformize (m : ℕ) (hm : 0 < m) :
    GapWitness (twins E (Sigma.fst : Clones (fun v => m * w v) → V))
      k (p ∘ Sigma.fst) (fun _ => 1) (m*b) ((m : ℝ)*g) := by
  refine ⟨h.perfect.twins _,fun i j => h.symm i.1 j.1,?_,?_,?_,?_,
    mul_pos (by exact_mod_cast hm) h.strict⟩
  · intro R hR
    have hs := clones_size R
    rw [←Finset.mul_sum] at hs
    simpa using hs.trans (Nat.mul_le_mul_left m (h.upper _ hR.image_twins))
  · intro d hd
    obtain ⟨S,hS,hs⟩ := h.tight d hd
    refine ⟨_,hS.allTwins (fun v => m * w v),?_⟩
    simp [card_allTwins,←Finset.mul_sum,hs]
  · intro J 𝕜 _ _ _ hd
    exact pull_projective (h.actual J 𝕜 hd) Sigma.fst (fun _ _ e => e)
  · simp only [score,Nat.cast_one,one_mul,Function.comp_apply]
    rw [total_twins]
    simp only [Nat.cast_mul,mul_assoc,←Finset.mul_sum]
    rw [show (∑ v, (w v : ℝ) * p v) = _ from h.evaluation]
    ring

end GapWitness
end P11