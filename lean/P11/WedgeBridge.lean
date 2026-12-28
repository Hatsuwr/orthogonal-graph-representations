module

public import P11.ColorSlice
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-!
# Separation of finite binary profiles by arbitrary real weights

The hull can be empty. The signed support statement uses an actual
attaining set, so it also distinguishes that case without conventions
about suprema of empty sets.
-/
open Finset Function
noncomputable section
namespace P11
namespace Wedge

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop}
  {d k : ℕ} {p : V → ℝ}

def Budget (E : V → V → Prop) (d k : ℕ) (S : Finset V) :=
  ∀ T : Finset V, House.Clique E T →
    (T ∩ S).card ≤ k ∧ k + (T \ S).card ≤ d

def BiPaint (E : V → V → Prop) (d k : ℕ) (S : Finset V) :=
  Slice.Paint E k S ∧ Slice.Paint E (d-k) Sᶜ

/-- Signed weight domination for a single profile. -/
def Weighted (E : V → V → Prop) (d k : ℕ) (p : V → ℝ) :=
  ∀ w : V → ℝ, ∃ S : Finset V, Budget E d k S ∧ ∑ v, w v * p v ≤ ∑ v ∈ S, w v

def score (w p : V → ℝ) := ∑ v, w v * p v

omit [DecidableEq V] in
lemma score_mix (w p q : V → ℝ) (a b : ℝ) :
    score w (a • p + b • q) = a * score w p + b * score w q := by
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  · exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma score_binary (w : V → ℝ) (S : Finset V) :
    score w (House.binary S) = ∑ v ∈ S, w v := by
  simp [score,House.binary]

lemma dual_score (L : StrongDual ℝ (V → ℝ)) :
    ∃ w, ∀ q : V → ℝ, L q = score w q := by
  let f (i : V) : V → ℝ := Pi.single i 1
  refine ⟨fun i => L (f i),?_⟩
  intro q
  have h : q = ∑ i, q i • f i := by
    ext j
    simp [f,Pi.single_apply]
  calc
    L q = L (∑ i, q i • f i) := congrArg L h
    _ = _ := by simp [score,map_sum,map_smul,mul_comm]

theorem hull_iff_weighted (F : Finset V → Prop) :
    p ∈ Slice.hull F ↔
      ∀ w : V → ℝ, ∃ S : Finset V, F S ∧ score w p ≤ ∑ v ∈ S, w v := by
  constructor
  · intro hp w
    by_contra! hn
    let D : Set (V → ℝ) := {q | score w q < score w p}
    have hc : Convex ℝ D := by
      intro x hx y hy a b ha hb hab
      change score w x < score w p at hx
      change score w y < score w p at hy
      change score w (a • x + b • y) < score w p
      rw [score_mix]
      rcases ha.eq_or_lt with ha|ha
      · rw [←ha] at hab ⊢
        simp at hab
        simpa [hab] using hy
      · calc
          _ < a * score w p + b * score w p :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy.le hb)
          _ = _ := by rw [←add_mul,hab,one_mul]
    have sub : Slice.hull F ⊆ D := by
      apply convexHull_min _ hc
      rintro q ⟨S,hS,rfl⟩
      exact (score_binary w S).trans_lt (hn S hS)
    exact lt_irrefl (score w p) (sub hp)
  · intro h
    have hf : {q | ∃ S, F S ∧ House.binary S = q}.Finite :=
      (Set.finite_range (House.binary (W:=V))).subset (by
        rintro q ⟨S,_,rfl⟩;exact ⟨S,rfl⟩)
    by_contra hn
    obtain ⟨L,u,hl,hu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (hf.isClosed_convexHull ℝ) hn
    obtain ⟨w,hw⟩ := dual_score L
    obtain ⟨S,hS,hs⟩ := h w
    have he := hl _ (Slice.binary_mem hS)
    rw [hw,score_binary] at he
    rw [hw] at hu
    exact hs.not_gt (he.trans hu)

theorem weighted_iff : Weighted E d k p ↔ p ∈ Slice.hull (Budget E d k) :=
  (hull_iff_weighted _).symm

end Wedge
end P11