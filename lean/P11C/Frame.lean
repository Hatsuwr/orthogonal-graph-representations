module

public import P11C.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
/-! An explicit attaining frame in dimension four over either field.
The projection keeps the first two coordinates. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜] 

abbrev Four := EuclideanSpace 𝕜 (Fin 4)

def four (a b c d : 𝕜) : Four 𝕜 := WithLp.toLp 2 ![a,b,c,d]

def occupied (x : Four 𝕜) : Four 𝕜 := four 𝕜 (x 0) (x 1) 0 0

theorem occupied_sym (x y : Four 𝕜) : ⟪occupied 𝕜 x,y⟫_𝕜 = ⟪x,occupied 𝕜 y⟫_𝕜 := by
  simp [PiLp.inner_apply,Fin.sum_univ_four,occupied,four]

theorem occupied_idem (x : Four 𝕜) : occupied 𝕜 (occupied 𝕜 x)=occupied 𝕜 x := by
  rfl

theorem four_ip (a b c d x y z t : ℝ) :
   ⟪four 𝕜 a b c d,four 𝕜 x y z t⟫_𝕜=↑(x*a+y*b+z*c+t*d) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_four,four,RCLike.star_def]

theorem four_norm (a b c d : ℝ) :
   ‖four 𝕜 a b c d‖^2 = a^2+b^2+c^2+d^2 := by
  rw [←inner_self_eq_norm_sq (𝕜:=𝕜),four_ip,RCLike.ofReal_re]
  ring

def ray (a t : ℝ) : Four 𝕜 :=
   four 𝕜 (↑(cos a*√2/2)) (↑(sin a*√2/2)) (↑(t*cos a*√2/2)) (↑(t*sin a*√2/2))

theorem ray_unit (a t : ℝ) (h : t^2=1) : ‖ray 𝕜 a t‖=1 := by
  have sq : ‖ray 𝕜 a t‖^2 = 1 := by
    unfold ray
    rw [four_norm]
    simp only [div_pow,mul_pow,h,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [cos_sq_add_sin_sq a]
  nlinarith only [sq,norm_nonneg (ray 𝕜 a t)]

theorem ray_orth (a b t u : ℝ) (h : t*u = -1) :
    ⟪ray 𝕜 a t,ray 𝕜 b u⟫_𝕜 = 0 := by
  unfold ray
  rw [four_ip]
  suffices cos b*√2/2*(cos a*√2/2)+sin b*√2/2*(sin a*√2/2)+
     u*cos b*√2/2*(t*cos a*√2/2)+u*sin b*√2/2*(t*sin a*√2/2)=0 by
    rw [this,RCLike.ofReal_zero]
  linear_combination (cos b*(√2)^2*cos a/4+sin b*(√2)^2*sin a/4)*h

theorem occ_ray (a t : ℝ) :
    occupied 𝕜 (ray 𝕜 a t) = four 𝕜 (↑(cos a*√2/2)) (↑(sin a*√2/2)) (↑(0:ℝ)) (↑(0:ℝ)) := by
  rw [RCLike.ofReal_zero]
  rfl

theorem occ_half (a t : ℝ) : ‖occupied 𝕜 (ray 𝕜 a t)‖^2=1/2 := by
  rw [occ_ray,four_norm]
  simp only [div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [cos_sq_add_sin_sq a]

theorem occ_ip (a b t u : ℝ) :
    ⟪ray 𝕜 a t,occupied 𝕜 (ray 𝕜 b u)⟫_𝕜 = ↑(cos (b-a)/2) := by
  rw [occ_ray]
  unfold ray
  rw [four_ip]
  congr 1
  rw [cos_sub]
  linear_combination (cos b*cos a/4 + sin b*sin a/4) *
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem ray_probability (a b t u : ℝ) :
    equalBits 𝕜 (occupied 𝕜) (ray 𝕜 a t) (ray 𝕜 b u) = (1-cos (2*(b-a)))/4 := by
  unfold equalBits
  rw [occ_half,occ_half,occ_ip,RCLike.norm_ofReal,sq_abs,cos_two_mul]
  ring

end P11C