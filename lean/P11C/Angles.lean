module

public import P11C.Tangent

@[expose] public section

/-! An elementary signed-cycle inequality and a spherical triangle
inequality in three real coordinates. -/
noncomputable section
namespace P11C
open Real Finset

theorem scaled_tangent {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (h : 2 ≤ S.card) (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hb : ∀ i ∈ S, a i ≤ π) (hp : π ≤ ∑ i ∈ S, a i) :
    ∑ i ∈ S, cos (a i) ≤ S.card*cos (π/S.card) := by
  let r := π/∑ i ∈ S, a i
  have ht := pi_pos.trans_le hp
  have hr : 0 ≤ r := div_nonneg pi_pos.le ht.le
  have ht1 : r ≤ 1 := (div_le_one ht).mpr hp
  have e := sum_tangent S h (fun i => r*a i)
    (fun i hi => mul_nonneg hr (ha i hi))
    (by rw [←mul_sum]; exact div_mul_cancel₀ _ ht.ne')
  refine le_trans (sum_le_sum fun i hi => ?_) e
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hr (ha i hi))
    (hb i hi) (mul_le_of_le_one_left (ha i hi) ht1)

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2+y^2+z^2=1

def dot (u v : Point) := u.x*v.x+u.y*v.y+u.z*v.z
def angle (u v : Point) := arccos (dot u v)

theorem dot_unit (u v : Point) : -1 ≤ dot u v ∧ dot u v ≤ 1 := by
  unfold dot
  constructor
  · linarith only [u.unit,v.unit,sq_nonneg (u.x+v.x),sq_nonneg (u.y+v.y),sq_nonneg (u.z+v.z)]
  · linarith only [u.unit,v.unit,sq_nonneg (u.x-v.x),sq_nonneg (u.y-v.y),sq_nonneg (u.z-v.z)]

theorem cos_angle (u v : Point) : cos (angle u v) = dot u v :=
  cos_arccos (dot_unit u v).1 (dot_unit u v).2

theorem perp_bound (u v w : Point) :
    (dot u v*dot v w-dot u w)^2 ≤ (1-(dot u v)^2)*(1-(dot v w)^2) := by
  let d := dot u v
  let e := dot v w
  let a := u.x-d*v.x
  let b := u.y-d*v.y
  let c := u.z-d*v.z
  let x := w.x-e*v.x
  let y := w.y-e*v.y
  let z := w.z-e*v.z
  have U : a^2+b^2+c^2 = 1-d^2 := by
    unfold a b c
    have q : u.x*v.x+u.y*v.y+u.z*v.z = d := rfl
    linear_combination u.unit + d^2*v.unit - 2*d*q
  have W : x^2+y^2+z^2 = 1-e^2 := by
    unfold x y z
    have q : v.x*w.x+v.y*w.y+v.z*w.z = e := rfl
    linear_combination w.unit + e^2*v.unit - 2*e*q
  have A : a*x+b*y+c*z = dot u w - d*e := by
    unfold a b c x y z
    have p : u.x*v.x+u.y*v.y+u.z*v.z = d := rfl
    have q : v.x*w.x+v.y*w.y+v.z*w.z = e := rfl
    unfold dot
    linear_combination d*e*v.unit - d*q - e*p
  change (d*e-dot u w)^2 ≤ (1-d^2)*(1-e^2)
  rw [←U,←W,sub_sq_comm,←A]
  linarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]

theorem triangle (u v w : Point) : angle u w ≤ angle u v+angle v w := by
  have an (a b : Point) : 0 ≤ angle a b := arccos_nonneg _
  have ap (a b : Point) : angle a b ≤ π := arccos_le_pi _
  by_cases t : π ≤ angle u v+angle v w
  · exact (ap u w).trans t
  have r (a b : Point) : 1-(dot a b)^2=sin (angle a b)^2 := by
    rw [←cos_angle]
    linarith only [sin_sq_add_cos_sq (angle a b)]
  have q := perp_bound u v w
  rw [r u v,r v w,←mul_pow] at q
  have k := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (an u v) (ap u v))
    (sin_nonneg_of_nonneg_of_le_pi (an v w) (ap v w))
  have p := le_of_sq_le_sq q k
  by_contra! m
  have h := strictAntiOn_cos
    (show angle u v+angle v w ∈ Set.Icc 0 π from ⟨add_nonneg (an _ _) (an _ _),le_of_not_ge t⟩)
    (show angle u w ∈ Set.Icc 0 π from ⟨an _ _,ap _ _⟩) m
  rw [cos_add,cos_angle,cos_angle,cos_angle] at h
  linarith only [p,h]

end P11C