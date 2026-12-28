module

public import P11.HouseRaw

@[expose] public section

/-! The complete anchor slice. Projections suffice for all attainable points.
Diagonal projection witnesses need exactly the graph's ambient coordinates. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- Diagonal handle on the axis coordinates. -/
def mask (𝕜 : Type) [RCLike 𝕜] : V K L → 𝕜
  | .inl _ => 1
  | .inr _ => 0

/-- Every tip is tilted in a private two-coordinate plane. The anchor uses
the axis indexed by the chosen missing tip. -/
def rays (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (p : V K L → ℝ) (z : L) :
    V K L → V K L → 𝕜
  | .inl i => Pi.single (axis i) 1
  | .inr none => Pi.single (axis (f z)) 1
  | .inr (some l) => Pi.single (axis (f l)) (↑(Real.sqrt (p (tip l))) : 𝕜) +
                      Pi.single (tip l) (↑(Real.sqrt (1-p (tip l))) : 𝕜)

theorem mask_projection (𝕜 : Type) [RCLike 𝕜] :
    let P := Matrix.diagonal (mask (K:=K) (L:=L) 𝕜)
    P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace = (Fintype.card K : 𝕜) ∧ P*P=P := by
  intro P
  have he : Pᴴ = P := by
    apply Matrix.PosSemidef.isHermitian
    apply Matrix.PosSemidef.diagonal
    rintro (i | x) <;> simp [mask]
  have hi : P*P=P := by
    unfold P
    rw [diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext v
    rcases v with i | x <;> simp [mask]
  have hm : P.PosSemidef := by
    simpa only [he,hi] using posSemidef_conjTranspose_mul_self P
  have hc : (1-P).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1-P)
    rw [conjTranspose_sub,conjTranspose_one,he,Matrix.sub_mul,one_mul,
      Matrix.mul_sub,mul_one,hi,sub_self,sub_zero] at h
    exact h
  refine ⟨hm,hc,?_,hi⟩
  unfold P
  rw [trace_diagonal,Fintype.sum_sum_type]
  simp [mask]

theorem root_product (𝕜 : Type) [RCLike 𝕜] {q : ℝ} (h : 0 ≤ q) :
    (↑(Real.sqrt q) : 𝕜) * ↑(Real.sqrt q) = (q : 𝕜) := by
  rw [← RCLike.ofReal_mul,Real.mul_self_sqrt h]

theorem tilted_unit (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (p : V K L → ℝ)
    (z : L) (h : ∀ l, 0 ≤ p (tip l) ∧ p (tip l) ≤ 1) (v : V K L) :
    star (rays 𝕜 f p z v) ⬝ᵥ rays 𝕜 f p z v = 1 := by
  rcases v with i | _ | l
  · simp [rays,Pi.star_single]
  · simp [rays,Pi.star_single]
  · simp only [rays,star_add,Pi.star_single,add_dotProduct,dotProduct_add,single_dotProduct]
    simp [axis,tip]
    rw [root_product 𝕜 (h l).1,root_product 𝕜 (sub_nonneg.mpr (h l).2),
      RCLike.ofReal_sub,RCLike.ofReal_one]
    ring

theorem tilted_capture (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (p : V K L → ℝ)
    (z : L) (h : ∀ l, 0 ≤ p (tip l)) (hb : ∀ i, p (axis i) = 1) (ha : p anchor = 1)
    (v : V K L) : star (rays 𝕜 f p z v) ⬝ᵥ Matrix.diagonal (mask 𝕜) *ᵥ rays 𝕜 f p z v =
    (p v : 𝕜) := by
  rcases v with i | _ | l
  · change star _ ⬝ᵥ _ = (p (axis i) : 𝕜)
    rw [hb,RCLike.ofReal_one]
    simp [rays,Pi.star_single,mask,axis]
  · change star _ ⬝ᵥ _ = (p anchor : 𝕜)
    rw [ha,RCLike.ofReal_one]
    simp [rays,Pi.star_single,mask,axis]
  · simp only [rays,star_add,Pi.star_single,add_dotProduct,single_dotProduct,
      Matrix.mulVec_diagonal,Pi.add_apply]
    simp [mask,axis,tip]
    exact root_product 𝕜 (h l)

theorem tilted_orthogonal (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (p : V K L → ℝ)
    (z : L) (hz : p (tip z) = 0) (v w : V K L) (he : Adj f v w) :
    star (rays 𝕜 f p z v) ⬝ᵥ rays 𝕜 f p z w = 0 := by
  have htip : p (.inr (some z)) = 0 := hz
  rcases v with i | _ | l <;> rcases w with j | _ | m
  · have hn : i ≠ j := he
    simp [rays,Pi.star_single,axis,hn]
  · have hn : i ≠ f z := fun h => he ⟨z,h.symm⟩
    simp [rays,Pi.star_single,axis,hn]
  · have hn : i ≠ f m := Ne.symm he
    simp [rays,Pi.star_single,axis,tip,hn]
  · have hn : f z ≠ j := fun h => he ⟨z,h⟩
    simp [rays,Pi.star_single,axis,hn]
  · exact False.elim (he rfl)
  · rcases eq_or_ne z m with rfl | hne
    · simp [rays,Pi.star_single,axis,tip,htip]
    · simp [rays,Pi.star_single,axis,tip,hne]
  · have hn : f l ≠ j := he
    simp [rays,Pi.star_single,axis,tip,hn]
  · rcases eq_or_ne z l with rfl | hne
    · simp [rays,Pi.star_single,axis,tip,htip]
    · simp [rays,Pi.star_single,axis,tip,hne.symm]
  · have hn : l ≠ m := fun h => he (congrArg some h)
    simp [rays,Pi.star_single,axis,tip,hn]

theorem tilted_projective (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (p : V K L → ℝ)
    (hb : ∀ i, p (axis i) = 1) (ha : p anchor = 1)
    (h : ∀ l, 0 ≤ p (tip l) ∧ p (tip l) ≤ 1) (hz : ∃ l, p (tip l) = 0) :
    p ∈ projective 𝕜 (Adj f) (Fintype.card K) := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨hp,hc,ht,hi⟩ := mask_projection (K:=K) (L:=L) 𝕜
  refine ⟨Matrix.diagonal (mask 𝕜),rays 𝕜 f p z,
    ⟨hp,hc,ht,tilted_unit 𝕜 f p z h,tilted_orthogonal 𝕜 f p z hz,?_,
      tilted_capture 𝕜 f p z (fun l => (h l).1) hb ha⟩,hi⟩
  rintro (i | _ | l)
  · exact (hb i).symm ▸ (zero_le_one : (0:ℝ) ≤ 1)
  · exact ha.symm ▸ (zero_le_one : (0:ℝ) ≤ 1)
  · exact (h l).1

end P11.House
#print axioms P11.House.tilted_projective
