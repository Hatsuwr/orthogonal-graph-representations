module

public import P11.House

@[expose] public section

/-! Quantitative exclusion near a fully captured orthonormal frame.
The estimates apply to an arbitrary positive contraction, directly. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {𝕜 J K : Type} [RCLike 𝕜] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

def energy (M : Matrix J J 𝕜) (u : J → 𝕜) : ℝ := RCLike.re (star u ⬝ᵥ M *ᵥ u)

omit [DecidableEq J] in
theorem energy_smul (M : Matrix J J 𝕜) (c : 𝕜) (u : J → 𝕜) :
    energy M (c • u) = ‖c‖^2 * energy M u := by
  unfold energy
  rw [star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,RCLike.star_def,RCLike.conj_mul,← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul]

theorem energy_compl (M : Matrix J J 𝕜) (u : J → 𝕜) (hu : star u ⬝ᵥ u = 1) :
    energy (1-M) u = 1 - energy M u := by
  simp only [energy,sub_mulVec,one_mulVec,dotProduct_sub,hu,map_sub,RCLike.one_re]

omit [DecidableEq J] in
theorem energy_young {M : Matrix J J 𝕜} (hM : M.PosSemidef)
    (x y : J → 𝕜) (s : ℝ) :
    s * energy M (x-y) ≤ (s+1)*(s*energy M x + energy M y) := by
  have h :
      (star ((s : 𝕜) • x + y) ⬝ᵥ M *ᵥ ((s : 𝕜) • x + y)) +
        (s : 𝕜) * (star (x-y) ⬝ᵥ M *ᵥ (x-y)) =
        ((↑(s+1 : ℝ)) : 𝕜)*((s : 𝕜)*(star x ⬝ᵥ M *ᵥ x) + star y ⬝ᵥ M *ᵥ y) := by
    simp only [star_add, star_smul, star_sub, Matrix.mulVec_smul,Matrix.mulVec_add,
      Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,RCLike.star_def,RCLike.conj_ofReal,
      RCLike.ofReal_add,RCLike.ofReal_one]
    ring
  have hr := congrArg RCLike.re h
  rw [map_add,RCLike.re_ofReal_mul,RCLike.re_ofReal_mul,map_add,RCLike.re_ofReal_mul] at hr
  unfold energy
  exact le_of_le_of_eq (le_add_of_nonneg_left (hM.re_dotProduct_nonneg _)) hr

/-- Trace upper bound on an arbitrary orthonormal family. -/
theorem trace_budget {M : Matrix J J 𝕜} (hM : M.PosSemidef) (u : K → J → 𝕜)
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i=j then 1 else 0) :
    (∑ i, energy M (u i)) ≤ RCLike.re M.trace := by
  let B : Matrix J K 𝕜 := Matrix.of fun j i => u i j
  have hB : Bᴴ * B = 1 := by
    ext i j
    simpa [Matrix.one_apply,Matrix.mul_apply,B,dotProduct] using hu i j
  let P := B * Bᴴ
  have hP : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ B,hB,Matrix.mul_one]
  have hs : RCLike.re (Bᴴ * M * B).trace = ∑ i, energy M (u i) := by
    rw [trace,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,B,Matrix.of_apply,
      energy,dotProduct,Matrix.mulVec,Pi.star_apply]
  rw [trace_mul_cycle Bᴴ M B] at hs
  change RCLike.re (P*M).trace = _ at hs
  let R := 1-P
  have hR : R*R = R := by
    unfold R
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hPP,sub_self,sub_zero]
  have hR' : Rᴴ = R := by simp [R,hP]
  have hn := RCLike.nonneg_iff.mp (hM.conjTranspose_mul_mul_same R).trace_nonneg |>.1
  rw [hR',trace_mul_cycle R M R,hR] at hn
  unfold R at hn
  rw [Matrix.sub_mul,one_mul,trace_sub,map_sub,hs] at hn
  exact sub_nonneg.mp hn

omit [DecidableEq J] in
theorem squared_overlap (a b c : J → 𝕜) (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) (hc : star c ⬝ᵥ c = 1) (hbc : star b ⬝ᵥ c = 0) :
    ‖star a ⬝ᵥ b‖^2 + ‖star a ⬝ᵥ c‖^2 ≤ 1 := by
  let s := star b ⬝ᵥ a
  let t := star c ⬝ᵥ a
  let v := a - s • b - t • c
  have hcb : star c ⬝ᵥ b = 0 := by rw [star_dotProduct,hbc,star_zero]
  have hb' : star b ⬝ᵥ v = 0 := by
    simp only [v,dotProduct_sub,dotProduct_smul,hb,hbc,smul_eq_mul,s,mul_one,mul_zero,sub_self]
  have hc' : star c ⬝ᵥ v = 0 := by
    simp only [v,dotProduct_sub,dotProduct_smul,hc,hcb,smul_eq_mul,t,mul_one,mul_zero,
      sub_zero,sub_self]
  have h : star v ⬝ᵥ v = (1:𝕜) - (‖star a ⬝ᵥ b‖:𝕜)^2 - (‖star a ⬝ᵥ c‖:𝕜)^2 := by
    conv_lhs => lhs; unfold v
    rw [star_sub,star_sub,sub_dotProduct,sub_dotProduct,star_smul,star_smul,smul_dotProduct,
      smul_dotProduct,hb',hc',smul_zero,smul_zero,sub_zero,sub_zero]
    unfold v s t
    rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ha,star_dotProduct b a,star_dotProduct c a,RCLike.star_def,RCLike.conj_mul,
      RCLike.conj_mul]
  have hn := (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1
  rw [h,← RCLike.ofReal_pow,← RCLike.ofReal_pow,map_sub,map_sub,RCLike.one_re,
    RCLike.ofReal_re,RCLike.ofReal_re] at hn
  linarith

end P11.House
#print axioms P11.House.squared_overlap
#print axioms P11.House.energy_young
#print axioms P11.House.trace_budget
