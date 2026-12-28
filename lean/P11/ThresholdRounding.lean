module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace P11.ThresholdRounding

/-- Common-offset flooring preserves every integer difference bound. -/
theorem floor_sub_le_int_bound (x y : ℝ) (b : ℤ)
    (h : x - y ≤ (b : ℝ)) : ⌊x⌋ - ⌊y⌋ ≤ b := by
  by_contra hn
  have hz : ⌊y⌋ + b + 1 ≤ ⌊x⌋ := by omega
  have hz' : (⌊y⌋ : ℝ) + (b : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by
    exact_mod_cast hz
  have hx := Int.floor_le x
  have hy := Int.lt_floor_add_one y
  linarith

noncomputable def pinnedFloor {ι : Type*} (root : ι) (x : ι → ℝ) (u : ℝ) (i : ι) : ℤ :=
  ⌊x i + u⌋ - ⌊x root + u⌋

@[simp] theorem pinnedFloor_root {ι : Type*} (root : ι) (x : ι → ℝ) (u : ℝ) :
    pinnedFloor root x u root = 0 := by simp [pinnedFloor]

theorem pinnedFloor_preserves {ι : Type*} (root : ι) (x : ι → ℝ)
    (u : ℝ) (i j : ι) (b : ℤ) (h : x i - x j ≤ (b : ℝ)) :
    pinnedFloor root x u i - pinnedFloor root x u j ≤ b := by
  have h' : (x i + u) - (x j + u) ≤ (b : ℝ) := by linarith
  have hw := floor_sub_le_int_bound (x i + u) (x j + u) b h'
  dsimp [pinnedFloor]
  omega

theorem floor_from_half_open (x : ℝ) (z : ℤ)
    (hl : (z : ℝ) ≤ x) (hu : x < (z : ℝ) + 1) : ⌊x⌋ = z := by
  have hfloor := Int.floor_le x
  have hnext := Int.lt_floor_add_one x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi : ⌊x⌋ + 1 ≤ z := by omega
    have hr : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hi
    linarith
  · have hi : z + 1 ≤ ⌊x⌋ := by omega
    have hr : (z : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hi
    linarith

theorem floor_common_offset (x u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    ⌊x + u⌋ = if x - (⌊x⌋ : ℝ) + u < 1 then ⌊x⌋ else ⌊x⌋ + 1 := by
  have hl := Int.floor_le x
  have hh := Int.lt_floor_add_one x
  by_cases h : x - (⌊x⌋ : ℝ) + u < 1
  · rw [ite_eq_left h]
    apply floor_from_half_open
    · linarith
    · linarith
  · rw [ite_eq_right h]
    apply floor_from_half_open
    · push_cast
      linarith
    · push_cast
      linarith

end P11.ThresholdRounding

#print axioms P11.ThresholdRounding.floor_sub_le_int_bound
#print axioms P11.ThresholdRounding.pinnedFloor_preserves
#print axioms P11.ThresholdRounding.floor_common_offset
