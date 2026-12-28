module

public import P11.WedgeAmbient

@[expose] public section

/-!
# Integer rays in two orthogonal two-planes

An arithmetic interface to real and complex unit rays. The handle is
the orthogonal projection onto {(x,x) : x in the coordinate plane}.
-/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace P11

variable {J : Type} [Fintype J] [DecidableEq J] {𝕜 : Type} [RCLike 𝕜]

lemma psd_of_projection {M : Matrix J J 𝕜} (h : M.IsHermitian) (hid : M * M = M) :
    M.PosSemidef ∧ (1-M).PosSemidef := by
  have hp := posSemidef_conjTranspose_mul_self M
  have hq := posSemidef_conjTranspose_mul_self (1-M)
  rw [h.eq,hid] at hp
  rw [conjTranspose_sub,conjTranspose_one,h.eq,sub_mul,one_mul,mul_sub,mul_one,hid,
    sub_self,sub_zero] at hq
  exact ⟨hp,hq⟩

namespace IntegerRay
abbrev I := Fin 4
abbrev Row := I → ℤ

def pair (x y : Row) : ℤ :=
  x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3

def num (x : Row) : ℤ := (x 0+x 2)^2 + (x 1+x 3)^2

def value (x : Row) : ℝ := num x / (2 * (pair x x : ℝ))

variable (𝕜)

def P : Matrix I I 𝕜 :=
  !![1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2]

def row (x : Row) : I → 𝕜 := fun i => (x i : 𝕜)

def ray (x : Row) : I → 𝕜 :=
  ((Real.sqrt (pair x x : ℝ) : 𝕜)⁻¹) • row 𝕜 x

lemma selfadj : (P 𝕜).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P]

lemma idempotent : P 𝕜 * P 𝕜 = P 𝕜 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,I,Fin.sum_univ_succ]

lemma trace : (P 𝕜).trace = 2 := by
  norm_num [P,Matrix.trace,I,Fin.sum_univ_succ]

lemma dot (x y : Row) : star (row 𝕜 x) ⬝ᵥ row 𝕜 y = (pair x y : 𝕜) := by
  simp [row,dotProduct,pair,I,Fin.sum_univ_succ,add_assoc]

lemma form (x : Row) :
    star (row 𝕜 x) ⬝ᵥ P 𝕜 *ᵥ row 𝕜 x = (num x : 𝕜) / 2 := by
  simp [P,row,Matrix.mulVec,dotProduct,num,I,Fin.sum_univ_succ]
  ring

lemma unit (x : Row) (hx : 0 < pair x x) : star (ray 𝕜 x) ⬝ᵥ ray 𝕜 x = 1 := by
  have h : 0 < (pair x x : ℝ) := by exact_mod_cast hx
  have h' : (pair x x : 𝕜) ≠ 0 := by exact_mod_cast hx.ne'
  rw [ray,star_smul,smul_dotProduct,dotProduct_smul,dot,smul_eq_mul,smul_eq_mul,
    ←starRingEnd_apply,map_inv₀,RCLike.conj_ofReal,←mul_assoc,←mul_inv,←sq,
    ←RCLike.ofReal_pow,Real.sq_sqrt h.le,RCLike.ofReal_intCast,inv_mul_cancel₀ h']

lemma edge (x y : Row) (h : pair x y = 0) :
    star (ray 𝕜 x) ⬝ᵥ ray 𝕜 y = 0 := by
  rw [ray,ray,star_smul,smul_dotProduct,dotProduct_smul,dot,h]
  simp

lemma capture (x : Row) (hx : 0 < pair x x) :
    star (ray 𝕜 x) ⬝ᵥ P 𝕜 *ᵥ ray 𝕜 x = (value x : 𝕜) := by
  have h : 0 < (pair x x : ℝ) := by exact_mod_cast hx
  rw [ray,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,form,smul_eq_mul,
    smul_eq_mul,←starRingEnd_apply,map_inv₀,RCLike.conj_ofReal,←mul_assoc,←mul_inv,
    ←sq,←RCLike.ofReal_pow,Real.sq_sqrt h.le,RCLike.ofReal_intCast,value,
    RCLike.ofReal_div,RCLike.ofReal_mul,RCLike.ofReal_intCast,RCLike.ofReal_intCast]
  rw [show (2 : ℝ) = 1+1 by norm_num,RCLike.ofReal_add,RCLike.ofReal_one]
  ring

lemma nonnegative (x : Row) (hx : 0 < pair x x) : 0 ≤ value x := by
  have hn : 0 ≤ num x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold value
  positivity

theorem projective {V : Type} {E : V → V → Prop} {f : V → Row}
    (hn : ∀ v, 0 < pair (f v) (f v)) (he : ∀ v w, E v w → pair (f v) (f w) = 0) :
    value ∘ f ∈ Wedge.projective I 𝕜 E 2 := by
  obtain ⟨hp,hq⟩ := psd_of_projection (selfadj 𝕜) (idempotent 𝕜)
  exact ⟨P 𝕜,ray 𝕜 ∘ f,⟨hp,hq,by simpa using trace 𝕜,
    fun v => unit 𝕜 _ (hn v),fun v w h => edge 𝕜 _ _ (he v w h),
    fun v => nonnegative _ (hn v),fun v => capture 𝕜 _ (hn v)⟩,idempotent 𝕜⟩

end IntegerRay
end P11