module

public import P11C.Angles

@[expose] public section

/-! The signed-cycle comparison using spherical angles. -/
noncomputable section
namespace P11C
open Real Finset

def benchmark (m : ℕ) := (m+1:ℝ)*cos (π/(m+1:ℝ))

theorem path_sum (w : ℕ → Point) (m : ℕ) :
    angle (w 0) (w m) ≤ ∑ i ∈ range m, angle (w i) (w (i+1)) := by
  induction m with
  | zero =>
    simp only [sum_range_zero,angle]
    have k : dot (w 0) (w 0) = 1 := by simpa [dot,pow_two] using (w 0).unit
    rw [k,arccos_one]
  | succ m ih =>
    rw [sum_range_succ]
    exact (triangle _ (w m) _).trans (add_le_add_left ih _)

theorem signed (w : ℕ → Point) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ range m, dot (w i) (w (i+1))) - dot (w 0) (w m) ≤ benchmark m := by
  let A := fun i => if i=m then π-angle (w 0) (w m) else angle (w i) (w (i+1))
  have lo (i : ℕ) (_ : i ∈ range (m+1)) : 0 ≤ A i := by
    unfold A
    split
    · exact sub_nonneg.mpr (arccos_le_pi _)
    · exact arccos_nonneg _
  have hi (i : ℕ) (_ : i ∈ range (m+1)) : A i ≤ π := by
    unfold A
    split
    · exact sub_le_self _ (arccos_nonneg _)
    · exact arccos_le_pi _
  have ea (i : ℕ) (h : i ∈ range m) : A i = angle (w i) (w (i+1)) :=
    ite_eq_right (ne_of_lt (mem_range.mp h))
  have em : A m = π-angle (w 0) (w m) := by simp [A]
  have k : π ≤ ∑ i ∈ range (m+1), A i := by
    rw [sum_range_succ,em,sum_congr rfl ea]
    linarith only [path_sum w m]
  have e := scaled_tangent _ (by rw [card_range]; omega) A lo hi k
  have ec (i : ℕ) (h : i ∈ range m) : cos (A i) = dot (w i) (w (i+1)) := by
    rw [ea i h,cos_angle]
  rw [card_range,sum_range_succ,em,cos_pi_sub,cos_angle,sum_congr rfl ec,
    Nat.cast_add,Nat.cast_one,←sub_eq_add_neg] at e
  exact e

structure Site where
  p : ℝ
  lo : 0 ≤ p
  hi : p ≤ 1

namespace Site

def t (a : Site) : ℝ := 2*a.p-1
def r (a : Site) : ℝ := 2*√(a.p*(1-a.p))

theorem r_nonneg (a : Site) : 0 ≤ a.r := by unfold r; positivity

theorem r_sq (a : Site) : a.r^2 = 4*a.p*(1-a.p) := by
  unfold r
  rw [mul_pow,sq_sqrt (mul_nonneg a.lo (sub_nonneg.mpr a.hi))]
  ring

def lift (a : Site) (z : ℝ) : Point where
  x := a.r*cos z
  y := a.r*sin z
  z := a.t
  unit := by
    rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,r_sq]
    unfold t
    ring

theorem dot_lift (a b : Site) (x y : ℝ) :
    dot (a.lift x) (b.lift y) = a.t*b.t+a.r*b.r*cos (y-x) := by
  unfold dot lift
  simp only [cos_sub]
  ring

end Site
end P11C