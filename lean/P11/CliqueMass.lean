module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open scoped BigOperators
namespace P11.CliqueMass

theorem weighted_top_set {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (d p : ι → ℝ) (c : ℝ)
    (ht : t ⊆ s) (hc : 0 ≤ c)
    (hp₀ : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∀ i ∈ s, p i ≤ 1)
    (hm : ∑ i ∈ s, p i ≤ (t.card : ℝ))
    (htop : ∀ i ∈ t, c ≤ d i)
    (hrest : ∀ i ∈ s, i ∉ t → d i ≤ c) :
    ∑ i ∈ s, d i * p i ≤ ∑ i ∈ t, d i := by
  have hleft : (∑ i ∈ t, (d i - c) * p i) ≤ ∑ i ∈ t, (d i - c) := by
    apply Finset.sum_le_sum
    intro i hi
    calc
      (d i - c) * p i ≤ (d i - c) * 1 :=
        mul_le_mul_of_nonneg_left (hp₁ i (ht hi)) (sub_nonneg.mpr (htop i hi))
      _ = d i - c := mul_one _
  have hright : (∑ i ∈ s \ t, (d i - c) * p i) ≤ 0 := by
    calc
      (∑ i ∈ s \ t, (d i - c) * p i) ≤ ∑ _i ∈ s \ t, (0 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_sdiff.mp hi
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hrest i hi'.1 hi'.2)) (hp₀ i hi'.1)
      _ = 0 := by simp
  have hexcess : (∑ i ∈ s, (d i - c) * p i) ≤ ∑ i ∈ t, (d i - c) := by
    rw [← Finset.sum_sdiff ht]
    linarith
  have hbase := mul_le_mul_of_nonneg_left hm hc
  have hs : (∑ i ∈ s, d i * p i) =
      (∑ i ∈ s, (d i - c) * p i) + c * (∑ i ∈ s, p i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsumc : (∑ _i ∈ t, c) = c * (t.card : ℝ) := by simp [mul_comm]
  have htr : (∑ i ∈ t, d i) =
      (∑ i ∈ t, (d i - c)) + c * (t.card : ℝ) := by
    rw [← hsumc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, htr]
  linarith

end P11.CliqueMass

#print axioms P11.CliqueMass.weighted_top_set
