/- Argument by Dot 1. Review and integration by Codex. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
namespace P11.ThresholdBreakpoint

theorem sum_step_partition (x : ℕ → ℝ) (k n : ℕ) (a : ℝ) :
    (∑ i ∈ Finset.range n,
      (x (i + 1) - x i) * (if k ≤ i then a + 1 else a)) =
      a * (x n - x 0) + (x n - x (min k n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k ≤ n
    · have hk' : k ≤ n + 1 := by omega
      simp only [ite_eq_left hk, min_eq_left hk, min_eq_left hk']
      ring
    · have h₀ : n ≤ k := by omega
      have h₁ : n + 1 ≤ k := by omega
      simp only [ite_eq_right hk, min_eq_right h₀, min_eq_right h₁]
      ring

theorem unit_step_partition (x : ℕ → ℝ) (k n : ℕ) (a : ℝ)
    (hk : k ≤ n) (h₀ : x 0 = 0) (h₁ : x n = 1) :
    (∑ i ∈ Finset.range n,
      (x (i + 1) - x i) * (if k ≤ i then a + 1 else a)) =
      a + (1 - x k) := by
  rw [sum_step_partition, min_eq_left hk, h₀, h₁]
  ring

theorem cut_unit_partition (x : ℕ → ℝ) (k n : ℕ) (a b : ℝ)
    (hx : Monotone x) (hk : k ≤ n) (h₀ : x 0 = 0) (h₁ : x n = 1)
    (hb : x k = b) :
    (∑ i ∈ Finset.range n,
      (x (i + 1) - x i) * (if b ≤ x i then a + 1 else a)) =
      a + (1 - b) := by
  have hterm (i : ℕ) :
      (x (i + 1) - x i) * (if b ≤ x i then a + 1 else a) =
      (x (i + 1) - x i) * (if k ≤ i then a + 1 else a) := by
    by_cases hki : k ≤ i
    · have hbi : b ≤ x i := by rw [← hb]; exact hx hki
      rw [ite_eq_left hki, ite_eq_left hbi]
    · by_cases hz : x (i + 1) - x i = 0
      · simp [hz]
      · have hs : x i ≤ x (i + 1) := hx (by omega)
        have ht : x (i + 1) ≤ x k := hx (by omega)
        have hbi : ¬ b ≤ x i := by
          intro hbad
          apply hz
          linarith
        rw [ite_eq_right hki, ite_eq_right hbi]
  calc
    _ = ∑ i ∈ Finset.range n,
        (x (i + 1) - x i) * (if k ≤ i then a + 1 else a) := by
      apply Finset.sum_congr rfl
      exact fun i _ => hterm i
    _ = a + (1 - b) := by
      rw [unit_step_partition x k n a hk h₀ h₁, hb]

end P11.ThresholdBreakpoint

#print axioms P11.ThresholdBreakpoint.sum_step_partition
#print axioms P11.ThresholdBreakpoint.unit_step_partition
#print axioms P11.ThresholdBreakpoint.cut_unit_partition
