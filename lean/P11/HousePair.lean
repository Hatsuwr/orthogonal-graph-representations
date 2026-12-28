module

public import P11.HouseEnergy

@[expose] public section

/-! Quantitative two-vector saturation after orthogonalization. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {𝕜 J : Type} [RCLike 𝕜] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem weighted_deficit {N : Matrix J J 𝕜} (hN : N.PosSemidef) (a b : J → 𝕜)
    (c : 𝕜) (hc : ‖c‖ ^ 2 ≤ (1/2:ℝ)) {ε : ℝ} (_he : 0 ≤ ε)
    (ha : energy N a ≤ ε) (hb : energy N b ≤ ε) :
    energy N (b-c • a) ≤ ((3 + 2*Real.sqrt 2)/2)*ε := by
  let s : ℝ := Real.sqrt 2 / 2
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s^2 = 1/2 := by
    unfold s
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  apply le_of_mul_le_mul_left _ hs
  have hca : energy N (c • a) ≤ s^2*ε := by
    rw [energy_smul,hs2]
    exact mul_le_mul hc ha (hN.re_dotProduct_nonneg _) (by norm_num)
  calc
    _ ≤ (s+1)*(s*energy N b + energy N (c • a)) := energy_young hN _ _ _
    _ ≤ (s+1)*(s*ε + s^2*ε) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb hs.le)
        hca) (by positivity)
    _ = s*((s^2 + 1 + 2*s)*ε) := by ring
    _ = _ := by rw [hs2]; unfold s; ring

/-- Orthogonalize b against a. Small overlap ensures the resulting
unit ray has controlled loss. Orthogonality to all common neighbors survives. -/
theorem two_ray_budget {M : Matrix J J 𝕜} (hM : (1-M).PosSemidef) (a b : J → 𝕜)
    (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1)
    (hs : ‖star a ⬝ᵥ b‖ ^ 2 ≤ (1/2:ℝ)) {ε : ℝ} (he : 0 ≤ ε)
    (hfa : 1-ε ≤ energy M a) (hfb : 1-ε ≤ energy M b) :
    ∃ v : J → 𝕜, star v ⬝ᵥ v = 1 ∧ star a ⬝ᵥ v = 0 ∧
      (∀ u : J → 𝕜, star u ⬝ᵥ a = 0 → star u ⬝ᵥ b = 0 → star u ⬝ᵥ v = 0) ∧
      2-(4+2*Real.sqrt 2)*ε ≤ energy M a + energy M v := by
  let c := star a ⬝ᵥ b
  let w := b - c • a
  let D := 1 - ‖c‖ ^ 2
  change ‖c‖ ^ 2 ≤ (1/2:ℝ) at hs
  have hD : 0 < D := by unfold D; linarith
  have hd : (1/2 : ℝ) ≤ D := by unfold D; linarith
  have haw : star a ⬝ᵥ w = 0 := by
    unfold w
    rw [dotProduct_sub,dotProduct_smul,ha,smul_eq_mul,mul_one]
    exact sub_self c
  have hww : star w ⬝ᵥ w = (D:𝕜) := by
    conv_lhs => lhs; unfold w
    rw [star_sub,sub_dotProduct,star_smul,smul_dotProduct,haw,smul_zero,sub_zero]
    unfold w
    rw [dotProduct_sub,hb,dotProduct_smul,smul_eq_mul,star_dotProduct b a]
    change (1:𝕜) - c * star c = ((↑(1-‖c‖^2 : ℝ)):𝕜)
    rw [RCLike.star_def,RCLike.mul_conj,RCLike.ofReal_sub,RCLike.ofReal_one,
      RCLike.ofReal_pow]
  let s := (Real.sqrt D)⁻¹
  have hs2 : s^2 = D⁻¹ := by unfold s; rw [inv_pow,Real.sq_sqrt hD.le]
  let v := (s:𝕜) • w
  have hv : star v ⬝ᵥ v = 1 := by
    unfold v
    rw [star_smul,smul_dotProduct,dotProduct_smul,hww,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,RCLike.star_def,RCLike.conj_ofReal,
      ← RCLike.ofReal_mul,← RCLike.ofReal_mul,← pow_two,hs2,inv_mul_cancel₀ hD.ne',
      RCLike.ofReal_one]
  refine ⟨v,hv,?_,?_,?_⟩
  · rw [show v = (s:𝕜) • w from rfl,dotProduct_smul,haw,smul_zero]
  · intro u h₁ h₂
    unfold v w
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,h₁,h₂,smul_zero,sub_zero,smul_zero]
  · have h₁ : energy (1-M) a ≤ ε := by rw [energy_compl _ _ ha]; linarith
    have h₂ : energy (1-M) b ≤ ε := by rw [energy_compl _ _ hb]; linarith
    have hw := weighted_deficit hM a b c hs he h₁ h₂
    have hbound : energy (1-M) v ≤ (3 + 2*Real.sqrt 2)*ε := by
      unfold v
      rw [energy_smul,RCLike.norm_ofReal,sq_abs,hs2]
      have hle : D⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hD]
        linarith
      calc
        _ ≤ 2*energy (1-M) w := mul_le_mul_of_nonneg_right hle (hM.re_dotProduct_nonneg _)
        _ ≤ 2*(((3 + 2*Real.sqrt 2)/2)*ε) := mul_le_mul_of_nonneg_left hw (by norm_num)
        _ = _ := by ring
    rw [energy_compl _ _ hv] at hbound
    linarith

end P11.House
#print axioms P11.House.two_ray_budget
