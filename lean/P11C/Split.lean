module

public import P11C.Paths

@[expose] public section

/-! Determinantal pair laws from a pair of components of each vector.
They may be the projection and its orthogonal complement or any
isometric two-component dilation applied to a family of rays. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

structure Split (H : Type*) [NormedAddCommGroup H] where
  x : H
  y : H
  unit : ‖x‖^2+‖y‖^2=1

namespace Split
variable (a b : Split H)

def orth : Prop := ⟪a.x,b.x⟫_𝕜 + ⟪a.y,b.y⟫_𝕜 = 0
def original : ℝ := 1-‖a.x‖^2-‖b.x‖^2+2*‖a.x‖^2*‖b.x‖^2-2*‖⟪a.x,b.x⟫_𝕜‖^2
def site (i : ℕ) : Site where
  p := if Even i then ‖a.x‖^2 else ‖a.y‖^2
  lo := by split <;> positivity
  hi := by split <;> linarith only [a.unit,sq_nonneg ‖a.x‖,sq_nonneg ‖a.y‖]

theorem sq_other (h : orth 𝕜 a b) :
    ‖a.y‖^2*‖b.y‖^2*cos (rayAngle 𝕜 a.y b.y)^2 = ‖⟪a.x,b.x⟫_𝕜‖^2 := by
  have e : ⟪a.y,b.y⟫_𝕜 = -⟪a.x,b.x⟫_𝕜 := eq_neg_of_add_eq_zero_right h
  rw [ray_squared,e,norm_neg]

def edge {i j : ℕ} (h : Even i ↔ ¬Even j) (q : orth 𝕜 a b) :
    Edge (a.site i) (b.site j) where
  u := if Even i then rayAngle 𝕜 a.x b.x else rayAngle 𝕜 a.y b.y
  v := if Even i then rayAngle 𝕜 a.y b.y else rayAngle 𝕜 a.x b.x
  z := ‖⟪a.x,b.x⟫_𝕜‖^2
  u0 := by split <;> exact ray_lo _ _ _
  v0 := by split <;> exact ray_lo _ _ _
  up := by split <;> exact ray_hi _ _ _
  vp := by split <;> exact ray_hi _ _ _
  occ := by
    by_cases r : Even i
    · simp only [site,ite_eq_left r,ite_eq_right (h.mp r)]
      rw [show 1-‖b.y‖^2=‖b.x‖^2 by linarith [b.unit],ray_squared]
    · have s : Even j := by tauto
      simp only [site,ite_eq_right r,ite_eq_left s]
      rw [show 1-‖b.x‖^2=‖b.y‖^2 by linarith [b.unit]]
      exact a.sq_other 𝕜 b q
  vac := by
    by_cases r : Even i
    · simp only [site,ite_eq_left r,ite_eq_right (h.mp r)]
      rw [show 1-‖a.x‖^2=‖a.y‖^2 by linarith [a.unit]]
      exact a.sq_other 𝕜 b q
    · have s : Even j := by tauto
      simp only [site,ite_eq_right r,ite_eq_left s]
      rw [show 1-‖a.y‖^2=‖a.x‖^2 by linarith [a.unit],ray_squared]

theorem loss {i j : ℕ} (h : Even i ↔ ¬Even j) (q : orth 𝕜 a b) :
    (edge 𝕜 a b h q).loss = original 𝕜 a b := by
  unfold Edge.loss edge original site
  have ex : ‖a.y‖^2=1-‖a.x‖^2 := by linarith [a.unit]
  have ey : ‖b.y‖^2=1-‖b.x‖^2 := by linarith [b.unit]
  by_cases r : Even i
  · simp only [ite_eq_left r,ite_eq_right (h.mp r),ex,ey]
    ring
  · have s : Even j := by tauto
    simp only [ite_eq_right r,ite_eq_left s,ex,ey]
    ring

theorem shift {i j : ℕ} (h : Even i ↔ ¬Even j) (q : orth 𝕜 a b) :
    (edge 𝕜 a b h q).shift = rayAngle 𝕜 a.x b.x + rayAngle 𝕜 a.y b.y := by
  unfold Edge.shift edge
  by_cases r : Even i <;> simp [r, add_comm]

end Split
end P11C