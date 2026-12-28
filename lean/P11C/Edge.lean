module

public import P11C.Signed

@[expose] public section

/-! Each site stores the marginal after alternating bit flips. Across
an edge the two squared overlaps with the projected and complementary
components agree before normalization. The angles below are taken in
that order or the reverse order according to the parity of the edge.
Only the sum of the two angles will enter the path hypothesis. -/
noncomputable section
namespace P11C
open Real Finset

structure Edge (a b : Site) where
  u : ℝ
  v : ℝ
  z : ℝ
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  up : u ≤ π/2
  vp : v ≤ π/2
  occ : a.p*(1-b.p)*cos u^2 = z
  vac : (1-a.p)*b.p*cos v^2 = z

namespace Edge
variable {a b : Site} (e : Edge a b)

/-- The probability of equal bits in the original edge law. -/
def loss := a.p*(1-b.p)+(1-a.p)*b.p-2*e.z
def A := 2*e.loss
def d (_e : Edge a b) := a.t-b.t
def shift := e.u+e.v
def root := √((e.A+e.d)*(e.A-e.d))
def B := e.A+e.root
def D := e.A-e.root

theorem shift_nonneg : 0 ≤ e.shift := add_nonneg e.u0 e.v0
theorem shift_le : e.shift ≤ π := by unfold shift; linarith [e.up,e.vp]

theorem plus_eq : e.A+e.d=4*a.p*(1-b.p)*sin e.u^2 := by
  unfold A d loss Site.t
  linear_combination 4*e.occ - 4*a.p*(1-b.p)*sin_sq_add_cos_sq e.u

theorem minus_eq : e.A-e.d=4*(1-a.p)*b.p*sin e.v^2 := by
  unfold A d loss Site.t
  linear_combination 4*e.vac - 4*(1-a.p)*b.p*sin_sq_add_cos_sq e.v

theorem plus_nonneg : 0 ≤ e.A+e.d := by
  rw [e.plus_eq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) a.lo) (sub_nonneg.mpr b.hi))
    (sq_nonneg _)

theorem minus_nonneg : 0 ≤ e.A-e.d := by
  rw [e.minus_eq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr a.hi)) b.lo)
    (sq_nonneg _)

theorem root_eq : e.root=a.r*b.r*sin e.u*sin e.v := by
  have h := sin_nonneg_of_nonneg_of_le_pi e.u0 (by linarith [e.up,pi_pos])
  have k := sin_nonneg_of_nonneg_of_le_pi e.v0 (by linarith [e.vp,pi_pos])
  have q : 0 ≤ a.r*b.r*sin e.u*sin e.v :=
    mul_nonneg (mul_nonneg (mul_nonneg a.r_nonneg b.r_nonneg) h) k
  unfold root
  rw [e.plus_eq,e.minus_eq,←Real.sqrt_sq q]
  congr 1
  rw [mul_pow,mul_pow,mul_pow,a.r_sq,b.r_sq]
  ring

theorem overlap : a.r*b.r*cos e.u*cos e.v = 4*e.z := by
  have h := cos_le_cos_of_nonneg_of_le_pi e.u0 (by linarith [pi_pos]) e.up
  have k := cos_le_cos_of_nonneg_of_le_pi e.v0 (by linarith [pi_pos]) e.vp
  rw [cos_pi_div_two] at h k
  have q := mul_nonneg (mul_nonneg (mul_nonneg a.r_nonneg b.r_nonneg) h) k
  have z : 0 ≤ e.z := e.occ ▸ mul_nonneg
    (mul_nonneg a.lo (sub_nonneg.mpr b.hi)) (sq_nonneg _)
  have sq : (a.r*b.r*cos e.u*cos e.v)^2 = (4*e.z)^2 := by
    rw [mul_pow,mul_pow,mul_pow,a.r_sq,b.r_sq]
    have r := congrArg₂ (fun x y : ℝ => x*y) e.occ e.vac
    linarith only [r]
  exact le_antisymm (le_of_sq_le_sq sq.le (by positivity)) (le_of_sq_le_sq sq.ge q)

theorem B_eq : 1-e.B=a.t*b.t+a.r*b.r*cos e.shift := by
  unfold B shift
  rw [cos_add,e.root_eq]
  unfold A loss Site.t
  linarith only [e.overlap]

theorem split : e.B+e.D=4*e.loss := by unfold B D A; ring

end Edge
end P11C