module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Cosine bound for a chain. Pairing distinct angles first puts each
midpoint in the concavity interval, even if the angles are very uneven. -/
noncomputable section
namespace P11C
open Real Finset

theorem tangent_half {x t : ℝ} (hx : 0 ≤ x) (hxp : x ≤ π/2)
    (ht : 0 ≤ t) (htp : t ≤ π/2) :
    cos x ≤ cos t - sin t*(x-t) := by
  have mv (a b : ℝ) (hab : a < b) :
      ∃ c ∈ Set.Ioo a b, -sin c*(b-a) = cos b - cos a := by
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope cos (fun y => -sin y)
      hab continuous_cos.continuousOn (fun y _ => hasDerivAt_cos y)
    exact ⟨c,hc,(eq_div_iff (by linarith : b-a ≠ 0)).mp e⟩
  rcases lt_trichotomy x t with h|h|h
  · obtain ⟨c,hc,e⟩ := mv x t h
    have k := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hc.1]) htp hc.2.le
    linarith only [e,mul_le_mul_of_nonneg_right k (sub_nonneg.mpr h.le)]
  · rw [h]; simp
  · obtain ⟨c,hc,e⟩ := mv t x h
    have k := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hc.2.le.trans hxp) hc.1.le
    linarith only [e,mul_le_mul_of_nonneg_right k (sub_nonneg.mpr h.le)]

def excess (t x : ℝ) := cos x - cos t + sin t*(x-t)

theorem two_angles {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+y ≤ π)
    (ht : 0 ≤ t) (htp : t ≤ π/2) : excess t x + excess t y ≤ 0 := by
  have q : (x+y)/2 ≤ π/2 := by linarith
  have k := tangent_half (by positivity : 0 ≤ (x+y)/2) q ht htp
  have r := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) q
  rw [cos_pi_div_two] at r
  have e := mul_le_mul_of_nonneg_left (cos_le_one ((x-y)/2)) (by positivity :
    0 ≤ 2*cos ((x+y)/2))
  unfold excess
  linarith only [k,e,cos_add_cos x y]

theorem sum_tangent {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (h : 2 ≤ S.card) (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hp : ∑ i ∈ S, a i = π) :
    ∑ i ∈ S, cos (a i) ≤ S.card*cos (π/S.card) := by
  let n : ℝ := S.card
  let t : ℝ := π/n
  have n2 : 2 ≤ n := by unfold n; exact_mod_cast h
  have n0 : 0 < n := by linarith
  have t0 : 0 ≤ t := by unfold t; positivity
  have t2 : t ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) n2
  let F (i : ι) := excess t (a i)
  let T := ∑ i ∈ S, F i
  have q (i : ι) (hi : i ∈ S) : (n-2)*F i+T ≤ 0 := by
    have u : ∑ j ∈ S.erase i, (F i+F j) ≤ 0 := by
      refine sum_nonpos fun j hj => two_angles (ha i hi) (ha j (mem_erase.mp hj).2) ?_ t0 t2
      have e := single_le_sum (f:=a) (fun l hl => ha l (mem_erase.mp hl).2) hj
      linarith only [e,sum_erase_add S a hi,hp]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
      Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one] at u
    unfold n T
    linarith only [u,sum_erase_add S F hi]
  have r := sum_nonpos q
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at r
  have e : T ≤ 0 := by
    change (n-2)*T+n*T ≤ 0 at r
    by_contra! m
    linarith only [r,mul_pos (by linarith : 0 < 2*n-2) m]
  unfold T F excess at e
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hp] at e
  have ep : (S.card:ℝ)*t = π := mul_div_cancel₀ _ n0.ne'
  rw [ep,sub_self,mul_zero,add_zero] at e
  exact sub_nonpos.mp e

end P11C
