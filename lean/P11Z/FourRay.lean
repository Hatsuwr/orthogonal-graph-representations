module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Scalar part of an alternative four-ray bound, after compression and the
two-plane coordinate choice. These reductions remain written arguments. -/
noncomputable section
namespace P11Z
open Real

structure Ray where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2 + y^2 + z^2 = 1

def dot (a b : Ray) := a.x*b.x + a.y*b.y + a.z*b.z

theorem Ray.bounded (a : Ray) : -1 ≤ a.z ∧ a.z ≤ 1 := by
  constructor <;> nlinarith [a.unit, sq_nonneg a.x, sq_nonneg a.y]

theorem scalar (a b c d : Ray) :
    a.z*b.z + c.z*b.z + c.z*d.z - a.z*d.z ≤ 2 := by
  obtain ⟨a₁,a₂⟩ := a.bounded
  obtain ⟨b₁,b₂⟩ := b.bounded
  obtain ⟨c₁,c₂⟩ := c.bounded
  obtain ⟨d₁,d₂⟩ := d.bounded
  rcases le_total 0 (b.z-d.z) with h|h <;>
    rcases le_total 0 (b.z+d.z) with i|i
  · nlinarith [mul_le_mul_of_nonneg_right a₂ h, mul_le_mul_of_nonneg_right c₂ i]
  · nlinarith [mul_le_mul_of_nonneg_right a₂ h, mul_le_mul_of_nonpos_right c₁ i]
  · nlinarith [mul_le_mul_of_nonpos_right a₁ h, mul_le_mul_of_nonneg_right c₂ i]
  · nlinarith [mul_le_mul_of_nonpos_right a₁ h, mul_le_mul_of_nonpos_right c₁ i]

theorem vector (a b c d : Ray) :
    dot a b + dot c b + dot c d - dot a d ≤ 2 * √2 := by
  have h : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (0:ℝ) < √2 := by positivity
  apply le_of_mul_le_mul_left _ ht
  unfold dot
  have part (x y z w : ℝ) :
      √2 * (x*y + z*y + z*w - x*w) ≤ x^2 + y^2 + z^2 + w^2 := by
    have r := sq_nonneg (√2*x-y+w)
    have s := sq_nonneg (√2*z-y-w)
    nlinarith only [r,s,congrArg (fun v : ℝ => v*x^2) h,congrArg (fun v : ℝ => v*z^2) h]
  nlinarith only [part a.x b.x c.x d.x, part a.y b.y c.y d.y, part a.z b.z c.z d.z,
    a.unit,b.unit,c.unit,d.unit,h]

def corr (w t : ℝ) (a b : Ray) := 1-w + (w-t)*a.z*b.z + t*dot a b
def equalProb (w t : ℝ) (a b : Ray) := (1-corr w t a b)/2

theorem margin (a b c d : Ray) {w t : ℝ} (h : t ≤ w) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    equalProb w t a d - equalProb w t a b - equalProb w t c b - equalProb w t c d
      ≤ (√2-1)/2 := by
  have z := mul_le_mul_of_nonneg_left (scalar a b c d) (sub_nonneg.mpr h)
  have v := mul_le_mul_of_nonneg_left (vector a b c d) ht
  have s : (1:ℝ) ≤ √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have q := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr s)
  unfold equalProb corr
  linarith only [z,v,q]

def raw (u v r s : ℝ) (a b : Ray) :=
  ((u+v+(u-v)*a.z)/2)*((u+v+(u-v)*b.z)/2) +
    (r^2*(1+a.z)*(1+b.z) + s^2*(1-a.z)*(1-b.z) + 2*r*s*(a.x*b.x+a.y*b.y))/4

theorem expand (a b : Ray) {u v r s : ℝ} (hr : r^2 = 1-u^2) (hs : s^2 = 1-v^2) :
    raw u v r s a b = corr ((1-u*v)/2) (r*s/2) a b := by
  unfold raw corr dot
  rw [hr,hs]
  ring

theorem raw_margin (a b c d : Ray) {u v r s : ℝ} (hr : r^2 = 1-u^2) (hs : s^2 = 1-v^2)
    (hp : 0 ≤ r) (hq : 0 ≤ s) :
    (1-raw u v r s a d)/2 - (1-raw u v r s a b)/2 -
      (1-raw u v r s c b)/2 - (1-raw u v r s c d)/2 ≤ (√2-1)/2 := by
  rw [expand a d hr hs,expand a b hr hs,expand c b hr hs,expand c d hr hs]
  exact margin a b c d (by nlinarith [sq_nonneg (r-s),sq_nonneg (u-v)])
    (by positivity) (by nlinarith [sq_nonneg (r-s),sq_nonneg u,sq_nonneg v])

end P11Z
