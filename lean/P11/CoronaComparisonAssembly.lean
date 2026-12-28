/- Argument by Dot 1. Review and integration by Codex. -/
module

public import P11.CoronaComparisonKernel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace P11.CoronaComparisonKernel
noncomputable section

def nmForm {ι : Type*} [Fintype ι] (b d : ℝ) (x y : ι → ℝ) : ℝ :=
  (∑ i, nmQuad (b - d) (x i) (y i)) + d * (∑ i, y i)^2

theorem nm_contraction_of_cauchy {ι : Type*} [Fintype ι] {b d : ℝ}
    (x y : ι → ℝ) (hd : 0 ≤ d) (hb₀ : 1/6 ≤ b - d) (hb₁ : b - d ≤ 2/3)
    (hrow : b + ((Fintype.card ι : ℝ) - 1) * d = 2/3)
    (hCS : (∑ i, y i)^2 ≤ (Fintype.card ι : ℝ) * (∑ i, (y i)^2)) :
    0 ≤ nmForm b d x y ∧ nmForm b d x y ≤ ∑ i, ((x i)^2 + (y i)^2) := by
  let n : ℝ := Fintype.card ι
  have hrow' : b + (n - 1) * d = 2/3 := hrow
  have hcoef : (2/3 : ℝ) = (b - d) + n*d := by nlinarith only [hrow']
  have hsum : (∑ i, nmQuad (2/3) (x i) (y i)) =
      (∑ i, nmQuad (b-d) (x i) (y i)) + (n*d) * (∑ i, (y i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold nmQuad
    rw [hcoef]
    ring
  have hnorm : (∑ i, nmQuad (2/3) (x i) (y i)) ≤ ∑ i, ((x i)^2 + (y i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    exact (block_contraction (b := 2/3) (by linarith) le_rfl (x i) (y i)).2
  have hpen : 0 ≤ d * (n * (∑ i, (y i)^2) - (∑ i, y i)^2) :=
    mul_nonneg hd (sub_nonneg.mpr hCS)
  constructor
  · unfold nmForm
    apply add_nonneg _ (mul_nonneg hd (sq_nonneg _))
    apply Finset.sum_nonneg
    intro i _
    exact (block_contraction hb₀ hb₁ (x i) (y i)).1
  · calc
      nmForm b d x y = (∑ i, nmQuad (2/3) (x i) (y i)) -
          d * (n * (∑ i, (y i)^2) - (∑ i, y i)^2) := by
        rw [hsum]
        unfold nmForm
        ring
      _ ≤ ∑ i, nmQuad (2/3) (x i) (y i) := sub_le_self _ hpen
      _ ≤ ∑ i, ((x i)^2 + (y i)^2) := hnorm

theorem corona_finite_cauchy {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hn : (0 : ℝ) < Fintype.card ι) :
    (∑ i, y i)^2 ≤ (Fintype.card ι : ℝ) * (∑ i, (y i)^2) := by
  let n : ℝ := Fintype.card ι
  let a : ℝ := ∑ i, y i
  have hn' : 0 < n := hn
  change a^2 ≤ n * (∑ i, (y i)^2)
  have hsum : (∑ i, (n*y i-a)^2) = n*(n*(∑ i, (y i)^2)-a^2) := by
    calc
      (∑ i, (n*y i-a)^2) = (∑ i, (n^2*(y i)^2 + (-(2*n*a))*y i + a^2)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = n^2 * (∑ i, (y i)^2) + (-(2*n*a))*a + n*a^2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, n, a]
      _ = n*(n*(∑ i, (y i)^2)-a^2) := by ring
  have hs : 0 ≤ n*(n*(∑ i, (y i)^2)-a^2) := by
    rw [← hsum]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (n*y i-a))
  by_contra h
  have h' : n * (∑ i, (y i)^2) < a^2 := lt_of_not_ge h
  exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg hn' (sub_neg.mpr h'))

theorem nm_contraction {ι : Type*} [Fintype ι] {b d : ℝ}
    (x y : ι → ℝ) (hn : (0 : ℝ) < Fintype.card ι)
    (hd : 0 ≤ d) (hb₀ : 1/6 ≤ b - d) (hb₁ : b - d ≤ 2/3)
    (hrow : b + ((Fintype.card ι : ℝ) - 1) * d = 2/3) :
    0 ≤ nmForm b d x y ∧ nmForm b d x y ≤ ∑ i, ((x i)^2 + (y i)^2) :=
  nm_contraction_of_cauchy x y hd hb₀ hb₁ hrow (corona_finite_cauchy y hn)


theorem nm_ones_objective {ι : Type*} [Fintype ι] {b d : ℝ}
    (hrow : b + ((Fintype.card ι : ℝ) - 1) * d = 2/3) :
    nmForm b d (fun _ : ι => 1) (fun _ : ι => 1) = 2 * (Fintype.card ι : ℝ) := by
  let n : ℝ := Fintype.card ι
  have hrow' : b + (n - 1) * d = 2/3 := hrow
  have hpoint : nmQuad (b-d) 1 1 = 2 - n*d := by
    unfold nmQuad
    nlinarith only [hrow']
  unfold nmForm
  simp only [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change n*(2-n*d) + d*n^2 = 2*n
  ring

theorem capped_of_tip_inequalities {ι : Type*} [Fintype ι] {r u : ℝ}
    (x y : ι → ℝ) (hr : 1 ≤ r) (hu : r*u = 1)
    (hcard : (Fintype.card ι : ℝ) = r+1) (hy : ∀ i, y i ≤ 1)
    (hclique : ∀ i, y i + (∑ j, x j) - x i ≤ r) :
    (∑ i, x i) + (∑ i, y i) ≤ 2*r+1-u := by
  let s : ℝ := ∑ i, x i
  let t : ℝ := ∑ i, y i
  have htip : t ≤ r + 1 := by
    calc
      t ≤ ∑ _ : ι, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun i _ => hy i)
      _ = r+1 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  have hsum : (∑ i, (y i + s - x i)) ≤ ∑ _ : ι, r :=
    Finset.sum_le_sum (fun i _ => hclique i)
  have hsum' : t + (r+1)*s - s ≤ (r+1)*r := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, s, t] using hsum
  have hagg : r*s+t ≤ r*(r+1) := by nlinarith only [hsum']
  exact capped_upper hr hu htip hagg

#print axioms nm_ones_objective
#print axioms capped_of_tip_inequalities

#print axioms nm_contraction_of_cauchy
#print axioms corona_finite_cauchy
#print axioms nm_contraction

end
end P11.CoronaComparisonKernel
