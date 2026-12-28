/- Argument by Dot 1. Review and integration by Codex. -/
module

public import P11.ThresholdRounding
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace P11.ThresholdCount

theorem pinned_count_bracket {ι : Type*} (root : ι) (x : ι → ℝ)
    (u : ℝ) (i j : ι) :
    ⌊x i - x j⌋ ≤ ThresholdRounding.pinnedFloor root x u i -
      ThresholdRounding.pinnedFloor root x u j ∧
    ThresholdRounding.pinnedFloor root x u i -
      ThresholdRounding.pinnedFloor root x u j ≤ ⌈x i - x j⌉ := by
  constructor
  · have hf := Int.floor_le (x i - x j)
    have hr : x j - x i ≤ ((-⌊x i - x j⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    have h := ThresholdRounding.pinnedFloor_preserves root x u j i
        (-⌊x i - x j⌋) hr
    omega
  · exact ThresholdRounding.pinnedFloor_preserves root x u i j
      ⌈x i - x j⌉ (Int.le_ceil (x i - x j))

theorem availability_average (r m : ℤ) (w₀ w₁ s : ℝ)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hsum : w₀ + w₁ = 1)
    (hmean : s = w₀ * (m : ℝ) + w₁ * ((m : ℝ) + 1)) :
    w₀ * min 1 ((r : ℝ) - (m : ℝ)) +
      w₁ * min 1 ((r : ℝ) - ((m : ℝ) + 1)) = min 1 ((r : ℝ) - s) := by
  have hmw : s = (m : ℝ) + w₁ := calc
    s = w₀ * (m : ℝ) + w₁ * ((m : ℝ) + 1) := hmean
    _ = (w₀ + w₁) * (m : ℝ) + w₁ := by ring
    _ = (m : ℝ) + w₁ := by rw [hsum, one_mul]
  have hlo : (m : ℝ) ≤ s := by linarith
  have hhi : s ≤ (m : ℝ) + 1 := by linarith
  by_cases hr : r ≤ m + 1
  · have hr' : (r : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hr
    have h₀ : (r : ℝ) - (m : ℝ) ≤ 1 := by linarith
    have h₁ : (r : ℝ) - ((m : ℝ) + 1) ≤ 1 := by linarith
    have h₂ : (r : ℝ) - s ≤ 1 := by linarith
    rw [min_eq_right h₀, min_eq_right h₁, min_eq_right h₂]
    calc
      _ = (w₀ + w₁) * (r : ℝ) -
          (w₀ * (m : ℝ) + w₁ * ((m : ℝ) + 1)) := by ring
      _ = _ := by rw [hsum, one_mul, ← hmean]
  · have hi : m + 2 ≤ r := by omega
    have hr' : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hi
    have h₀ : 1 ≤ (r : ℝ) - (m : ℝ) := by linarith
    have h₁ : 1 ≤ (r : ℝ) - ((m : ℝ) + 1) := by linarith
    have h₂ : 1 ≤ (r : ℝ) - s := by linarith
    simpa only [min_eq_left h₀, min_eq_left h₁, min_eq_left h₂, mul_one]
      using hsum

end P11.ThresholdCount

#print axioms P11.ThresholdCount.pinned_count_bracket
#print axioms P11.ThresholdCount.availability_average
