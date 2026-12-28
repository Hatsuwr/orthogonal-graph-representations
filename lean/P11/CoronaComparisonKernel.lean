module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace P11.CoronaComparisonKernel

theorem capped_upper {r u s t : ℝ} (hr : 1 ≤ r) (hu : r * u = 1)
    (ht : t ≤ r + 1) (hs : r * s + t ≤ r * (r + 1)) :
    s + t ≤ 2 * r + 1 - u := by
  have hw : 0 ≤ (r - 1) * (r + 1 - t) :=
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)
  have hd : 0 ≤ r * (2 * r + 1 - u - (s + t)) := by
    nlinarith only [hw, hs, hu]
  by_contra hn
  have hn' : 2 * r + 1 - u < s + t := lt_of_not_ge hn
  have hr' : 0 < r := by linarith
  exact (not_lt_of_ge hd) (mul_neg_of_pos_of_neg hr' (sub_neg.mpr hn'))

theorem capped_uniform {r u : ℝ} (hu : r * u = 1) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    let z := 1 - u
    0 ≤ z ∧ z ≤ 1 ∧ (r + 1) * z ≤ r ∧
    r * z + 1 = r ∧ (r + 1) * z + (r + 1) = 2 * r + 1 - u := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hu, h0, h1]

noncomputable def nmQuad (b x y : ℝ) : ℝ := (2/3) * x^2 + (2/3) * x*y + b * y^2

theorem block_contraction {b : ℝ} (hb₀ : 1/6 ≤ b) (hb₁ : b ≤ 2/3)
    (x y : ℝ) : 0 ≤ nmQuad b x y ∧ nmQuad b x y ≤ x^2 + y^2 := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hb₀) (sq_nonneg y)
  have h₁ := mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg y)
  unfold nmQuad
  constructor
  · nlinarith only [h₀, sq_nonneg (x + y/2)]
  · nlinarith only [h₁, sq_nonneg (x - y)]

theorem nm_coefficients {r p q : ℝ} (hr : 8 ≤ r) (hp : 0 ≤ p)
    (hrp : r*p = 1) (hrq : (r+1)*q = 1) :
    let b := 1/3 - q
    let d := (q + 1/3)*p
    (r+1)*((2/3 : ℝ)+b) = r ∧ b + r*d = 2/3 ∧
    b - d = (1 - 4*p)/3 ∧ 1/6 ≤ b - d ∧ b - d ≤ 2/3 := by
  have hr' : 0 < r := by linarith
  have hz : r*(p-q-p*q) = 0 := by
    calc
      r*(p-q-p*q) = (r*p-1)*(1-q) - ((r+1)*q-1) := by ring
      _ = 0 := by rw [hrp, hrq]; ring
  have he := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hr')
  have hp8 := mul_nonneg (sub_nonneg.mpr hr) hp
  have hrow : r*((q+1/3)*p) = q+1/3 := by
    calc
      r*((q+1/3)*p) = (q+1/3)*(r*p) := by ring
      _ = q+1/3 := by rw [hrp, mul_one]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hrq, hrp, hp, hp8, he, hrow]

theorem strict_gaps {r u : ℝ} (hr : 1 < r) (hu : r*u = 1)
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    2*r < 2*r + 1-u ∧ 2*r + 1-u < 2*r+2 := by
  have hne : u ≠ 1 := by
    intro h
    rw [h, mul_one] at hu
    exact (ne_of_gt hr) hu
  have hu' : u < 1 := lt_of_le_of_ne h₁ hne
  constructor <;> linarith

#print axioms capped_upper
#print axioms capped_uniform
#print axioms block_contraction
#print axioms nm_coefficients
#print axioms strict_gaps

end P11.CoronaComparisonKernel
