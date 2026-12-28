module

public import P11.WedgeOps

@[expose] public section

/-!
# Decomposable unit states and their exact marginal splits

The mixed matrix element of two alternating states is one determinant,
by the ordered Cauchy–Binet formula. This suffices for the mean score of
each binary test, including the rank-zero and full-rank extremes.
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [DecidableEq I] in
lemma amplitude_dot (P Q : Matrix I C ℂ) :
    star (amplitude P) ⬝ᵥ amplitude Q = (mult C : ℂ) * (Pᴴ * Q).det := by
  rw [←binet,dotProduct]
  refine sum_congr rfl fun s _ => ?_
  rw [←Matrix.conjTranspose_submatrix,Matrix.det_conjTranspose]
  rfl

lemma normalizer :
    star ((↑(Real.sqrt (mult C)) : ℂ)⁻¹) *
      ((↑(Real.sqrt (mult C)) : ℂ)⁻¹ * (mult C : ℂ)) = 1 := by
  have hs : (↑(Real.sqrt (mult C)) : ℂ) * ↑(Real.sqrt (mult C)) = ↑(mult C) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt mult_pos.le]
  rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_assoc,← mul_inv,hs]
  exact inv_mul_cancel₀ mult_ne

omit [DecidableEq I] in
lemma state_dot (P Q : Matrix I C ℂ) :
    star (state P) ⬝ᵥ state Q = (Pᴴ * Q).det := by
  unfold state
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,amplitude_dot,
    ←mul_assoc _ (mult C : ℂ),←mul_assoc,normalizer,one_mul]

lemma anti_state (P : Matrix I C ℂ) : anti C I *ᵥ state P = state P := by
  rw [state,Matrix.mulVec_smul,anti,←amplitude_mul,Matrix.one_mul]

lemma lift_state (A : Matrix I I ℂ) (P : Matrix I C ℂ) :
    lift C A *ᵥ state P = state (A * P) := by
  rw [lift,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,anti_state,
    sub_self,zero_add,state,state,Matrix.mulVec_smul,amplitude_mul]

variable {P : Matrix I C ℂ}

omit [DecidableEq I] in
lemma state_one (hP : Pᴴ * P = 1) : star (state P) ⬝ᵥ state P = 1 := by
  rw [state_dot,hP,Matrix.det_one]

omit [DecidableEq I] in
lemma state_energy (hP : Pᴴ * P = 1) : energy (state P) = 1 := by
  apply Complex.ofReal_injective
  rw [energy_dot,state_one hP,Complex.ofReal_one]

lemma reflect_expectation (hP : Pᴴ * P = 1) (x : Matrix I Unit ℂ) :
    star (state P) ⬝ᵥ (lift C (reflect x) *ᵥ state P) =
      1 - 2 * (captured (xᴴ * P) () : ℂ) := by
  rw [lift_state,state_dot]
  let A := xᴴ * P
  have he : Pᴴ * (reflect x * P) = 1 - Aᴴ * (A+A) := by
    simp only [reflect,A,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.one_mul,hP,Matrix.mul_assoc,Matrix.mul_add]
    abel
  have ha : (A * Aᴴ) () () = (captured A () : ℂ) := by
    simp only [captured,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.ofReal_sum,
      Complex.star_def,Complex.mul_conj]
  rw [he,Matrix.det_one_sub_mul_comm,Matrix.det_unique,Matrix.sub_apply,
    Matrix.one_apply_eq,Matrix.add_mul,Matrix.add_apply]
  change 1 - ((A * Aᴴ) () () + (A * Aᴴ) () ()) = 1 - 2 * (captured A () : ℂ)
  rw [ha,two_mul]

lemma marginal (hP : Pᴴ * P = 1) (x : Matrix I Unit ℂ) :
    star (state P) ⬝ᵥ (yes C x *ᵥ state P) = (captured (xᴴ * P) () : ℂ) := by
  rw [yes,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Matrix.sub_mulVec,
    Matrix.one_mulVec,dotProduct_sub,state_one hP,reflect_expectation hP]
  ring

lemma ray_marginal {V : Type} (hP : Pᴴ * P = 1) (U : Matrix I V ℂ) (v : V) :
    star (state P) ⬝ᵥ (yes C (oneColumn U v) *ᵥ state P) =
      (captured (Uᴴ * P) v : ℂ) := marginal hP _

end Wedge
end P11