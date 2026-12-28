module

public import P11.Four

@[expose] public section
open Finset
noncomputable section
namespace P11.Four

variable {X Ω : Type} [Fintype X] [Fintype Ω]
  {μ : Ω → ℝ} {f : Ω → Plan}

/-- Concrete pushforward mass of a finite law. -/
def pm [DecidableEq X] (μ : Ω → ℝ) (g : Ω → X) (x : X) : ℝ :=
  ∑ o, if g o = x then μ o else 0

lemma pm_eval [DecidableEq X] (μ : Ω → ℝ) (g : Ω → X) (u : X → ℝ) :
    ∑ x, pm μ g x * u x = ∑ o, μ o * u (g o) := by
  simp only [pm,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  simp [ite_mul]

lemma pm_one [DecidableEq X] (hμ : ∑ o, μ o = 1) (g : Ω → X) :
    ∑ x, pm μ g x = 1 := by
  simpa [hμ] using pm_eval μ g (fun _ => 1)

def localLaw (μ : Ω → ℝ) (f : Ω → Plan) (c : Setting) :=
  pm μ (fun o => restrict (f o) c)

lemma shift_bound {p q u : X → ℝ}
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (a : ℝ) (hu : ∀ x, |u x + a| ≤ 1/2) :
    (∑ x, p x * u x) - (∑ x, q x * u x) ≤ tv p q := by
  calc
    _ = ∑ x, (p x - q x) * (u x + a) := by
      simp only [sub_mul,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hp,hq]
      ring
    _ ≤ ∑ x, |p x - q x|/2 := by
      refine sum_le_sum fun x _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)
    _ = tv p q := by rw [← sum_div,tv]

lemma total_pay (h : ∀ o, 0 ≤ μ o) (f : Ω → Plan) :
    ∑ c, ∑ u, localLaw μ f c u * pay c u ≤ 0 := by
  simp_rw [localLaw,pm_eval]
  rw [sum_comm]
  refine sum_nonpos fun o _ => ?_
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (h _) (payment_bound _)

/-- This lower bound permits inconsistent counts on all four settings. -/
theorem tv_sum_lower (h : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1) (f : Ω → Plan) :
    4*delta ≤ ∑ c, tv (target eta c) (localLaw μ f c) := by
  have hx (c : Setting) : delta - ∑ u, localLaw μ f c u * pay c u ≤
      tv (target eta c) (localLaw μ f c) := by
    have ht : delta = (2*eta-1)/8 := by unfold eta delta; ring
    rw [ht,← target_pay eta c]
    exact shift_bound (target_mass _ _) (pm_one hm _) (1/4) (pay_range c)
  refine le_trans ?_ (sum_le_sum (fun c _ => hx c))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hc : Fintype.card Setting = 4 := by decide
  rw [hc]
  push_cast
  linarith [total_pay h f]

theorem tv_max_lower (h : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1) (f : Ω → Plan) :
    ∃ c, delta ≤ tv (target eta c) (localLaw μ f c) := by
  have hsum := tv_sum_lower h hm f
  have h4 : (∑ _c : Setting, delta) = 4*delta := by
    simp [Fintype.card_prod, Fintype.card_bool]
  rw [← h4] at hsum
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨c,hc⟩

theorem no_global_law (h : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1) (f : Ω → Plan)
    (he : ∀ c, localLaw μ f c = target eta c) : False := by
  obtain ⟨c,hc⟩ := tv_max_lower h hm f
  rw [he] at hc
  simp [tv] at hc
  exact (not_le.mpr delta_pos) hc
end P11.Four