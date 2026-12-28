module

public import P11C.Chain
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! Projective angles work over both scalar fields. A zero component
has angle π/2 to every vector, including another zero component. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def unitDir (x : H) := (‖x‖ : 𝕜)⁻¹ • x
def rayAngle (x y : H) := arccos ‖⟪unitDir 𝕜 x,unitDir 𝕜 y⟫_𝕜‖
def transverse (x y : H) := x - ⟪y,x⟫_𝕜 • y

theorem dir_norm {x : H} (h : x ≠ 0) : ‖unitDir 𝕜 x‖ = 1 := by
  unfold unitDir
  rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitDir_norm (x : H) : ‖unitDir 𝕜 x‖ ≤ 1 := by
  by_cases e : x = 0
  · simp [e,unitDir]
  exact (dir_norm 𝕜 e).le

theorem ray_lo (x y : H) : 0 ≤ rayAngle 𝕜 x y := arccos_nonneg _
theorem ray_hi (x y : H) : rayAngle 𝕜 x y ≤ π/2 :=
  arccos_le_pi_div_two.mpr (norm_nonneg _)

theorem ray_cos (x y : H) :
    cos (rayAngle 𝕜 x y) = ‖⟪unitDir 𝕜 x,unitDir 𝕜 y⟫_𝕜‖ := by
  apply cos_arccos (by linarith [norm_nonneg ⟪unitDir 𝕜 x,unitDir 𝕜 y⟫_𝕜])
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unitDir_norm 𝕜 y)).trans
    (unitDir_norm 𝕜 x))

theorem unitDir_mul (x : H) : (‖x‖ : 𝕜) • unitDir 𝕜 x = x := by
  by_cases e : x = 0
  · simp [e]
  unfold unitDir
  rw [smul_smul,mul_inv_cancel₀ (by simpa using e),one_smul]

theorem ray_squared (x y : H) :
    ‖x‖^2 * ‖y‖^2 * cos (rayAngle 𝕜 x y)^2 = ‖⟪x,y⟫_𝕜‖^2 := by
  have a : ⟪(‖x‖:𝕜) • unitDir 𝕜 x,(‖y‖:𝕜) • unitDir 𝕜 y⟫_𝕜 = ⟪x,y⟫_𝕜 := by
    rw [unitDir_mul,unitDir_mul]
  rw [←a,inner_smul_real_left,inner_smul_real_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),
    abs_of_nonneg (norm_nonneg y),ray_cos]
  ring

theorem transverse_ip (u v w : H) (hv : ‖v‖=1) :
    ⟪transverse 𝕜 u v, transverse 𝕜 w v⟫_𝕜 =
      ⟪u,w⟫_𝕜 - ⟪u,v⟫_𝕜*⟪v,w⟫_𝕜 := by
  unfold transverse
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    inner_conj_symm,inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one]
  ring

theorem transverse_norm (u v : H) (hv : ‖v‖=1) :
    ‖transverse 𝕜 u v‖^2 = ‖u‖^2 - ‖⟪u,v⟫_𝕜‖^2 := by
  apply RCLike.ofReal_injective (K:=𝕜)
  have r := RCLike.mul_conj ⟪u,v⟫_𝕜
  rw [inner_conj_symm] at r
  rw [RCLike.ofReal_sub,RCLike.ofReal_pow,RCLike.ofReal_pow,RCLike.ofReal_pow,←inner_self_eq_norm_sq_to_K,transverse_ip 𝕜 u v u hv,
    inner_self_eq_norm_sq_to_K,r]

theorem residual_angle (x y : H) (hy : y ≠ 0) :
    ‖transverse 𝕜 (unitDir 𝕜 x) (unitDir 𝕜 y)‖ ≤ sin (rayAngle 𝕜 x y) := by
  have hn : ‖unitDir 𝕜 y‖=1 := dir_norm 𝕜 hy
  apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi (ray_lo _ _ _)
    (by linarith [ray_hi 𝕜 x y,pi_pos]))
  rw [transverse_norm _ _ _ hn,sin_sq,ray_cos]
  have e := unitDir_norm 𝕜 x
  nlinarith only [e,norm_nonneg (unitDir 𝕜 x)]

end P11C