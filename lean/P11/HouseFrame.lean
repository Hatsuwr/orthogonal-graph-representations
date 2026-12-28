module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-! Saturation of a trace-constrained contraction by a full frame.
All quantities are actual finite matrices over the reals or the complex numbers.
The trace is equal to the number of frame labels. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {𝕜 J K : Type} [RCLike 𝕜] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

theorem fixed_of_full {M : Matrix J J 𝕜} (hc : (1-M).PosSemidef) {v : J → 𝕜}
    (hv : star v ⬝ᵥ v = 1) (hf : star v ⬝ᵥ M *ᵥ v = 1) :
    M *ᵥ v = v := by
  have hz : (1-M) *ᵥ v = 0 := by
    apply hc.dotProduct_mulVec_zero_iff.mp
    rw [sub_mulVec, one_mulVec,dotProduct_sub,hv,hf,sub_self]
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at hz
  exact hz.symm

/-- If an orthonormal frame saturates its contraction, and the trace
is the frame size, the whole contraction equals the frame projector. -/
theorem frame_projection {M : Matrix J J 𝕜} (hp : M.PosSemidef)
    (hc : (1-M).PosSemidef) (ht : M.trace = (Fintype.card K : 𝕜))
    (B : Matrix J K 𝕜) (hB : Bᴴ * B = 1)
    (hf : ∀ i, star (fun j => B j i) ⬝ᵥ M *ᵥ (fun j => B j i) = 1) :
    M = B * Bᴴ := by
  let P := B * Bᴴ
  have hfix : M * B = B := by
    ext j i
    have hu : star (fun j => B j i) ⬝ᵥ (fun j => B j i) = 1 := by
      have h := congrArg (fun T : Matrix K K 𝕜 => T i i) hB
      simpa [Matrix.mul_apply,dotProduct] using h
    exact congrFun (fixed_of_full hc hu (hf i)) j
  have hP : Pᴴ = P := by simp [P]
  have hMP : M * P = P := by unfold P; rw [← Matrix.mul_assoc,hfix]
  have hPM : P * M = P := by
    simpa only [conjTranspose_mul,hP,hp.isHermitian.eq] using
      congrArg (fun T : Matrix J J 𝕜 => Tᴴ) hMP
  have hPP : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc B Bᴴ B,hB,Matrix.mul_one]
  have hR : (M-P).PosSemidef := by
    have h := hp.conjTranspose_mul_mul_same (1-P)
    rw [conjTranspose_sub,conjTranspose_one,hP,Matrix.sub_mul,one_mul,hPM,
      Matrix.mul_sub,mul_one,Matrix.sub_mul,hMP,hPP,sub_self,sub_zero] at h
    exact h
  have htr : P.trace = (Fintype.card K : 𝕜) := by
    unfold P
    rw [trace_mul_comm,hB,trace_one]
  exact sub_eq_zero.mp (hR.trace_eq_zero_iff.mp (by rw [trace_sub,ht,htr,sub_self]))

/-- A full anchor orthogonal to all the test rays forces at least one
test ray to have zero capture. The i-th test ray sees at most one axis,
namely the i-th frame vector. No orthogonality between test rays is needed. -/
theorem obstruction {M : Matrix J J 𝕜} (hp : M.PosSemidef)
    (hc : (1-M).PosSemidef) (ht : M.trace = (Fintype.card K : 𝕜))
    (b : K → J → 𝕜) (a : J → 𝕜) (x : K → J → 𝕜)
    (hb : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hbf : ∀ i, star (b i) ⬝ᵥ M *ᵥ b i = 1)
    (ha : star a ⬝ᵥ a = 1) (haf : star a ⬝ᵥ M *ᵥ a = 1)
    (hxa : ∀ i, star (x i) ⬝ᵥ a = 0)
    (hxb : ∀ i j, i ≠ j → star (b j) ⬝ᵥ x i = 0) :
    ∃ i, star (x i) ⬝ᵥ M *ᵥ x i = 0 := by
  let B := Matrix.of fun j i => b i j
  have hB : Bᴴ * B = 1 := by
    ext i j
    simpa [Matrix.one_apply,Matrix.mul_apply,B,dotProduct] using hb i j
  have hM := frame_projection hp hc ht B hB hbf
  have hfix : B *ᵥ (Bᴴ *ᵥ a) = a := by
    rw [mulVec_mulVec,← hM]
    exact fixed_of_full hc ha haf
  have hvanish (i j : K) (hne : j ≠ i) : (Bᴴ *ᵥ x i) j = 0 := by
    simpa [Matrix.mulVec,B,dotProduct] using hxb i j hne.symm
  by_contra hnone
  have hm (i : K) : (Bᴴ *ᵥ x i) i ≠ 0 := by
    intro h
    have hz : Bᴴ *ᵥ x i = 0 := by
      funext j
      rcases eq_or_ne j i with rfl | hn
      · exact h
      · exact hvanish i j hn
    apply hnone
    refine ⟨i,?_⟩
    rw [hM,← mulVec_mulVec,hz,mulVec_zero,dotProduct_zero]
  have ha0 : Bᴴ *ᵥ a = 0 := by
    funext i
    have he : star (Bᴴ *ᵥ x i) ⬝ᵥ (Bᴴ *ᵥ a) = 0 := by
      rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,hfix,hxa]
    rw [dotProduct,Finset.sum_eq_single i] at he
    · rw [Pi.star_apply] at he
      exact (mul_eq_zero.mp he).resolve_left (star_ne_zero.mpr (hm i))
    · intro j _ hn
      rw [Pi.star_apply,hvanish i j hn,star_zero,zero_mul]
    · simp
  rw [ha0,mulVec_zero] at hfix
  rw [← hfix,star_zero,zero_dotProduct] at ha
  exact zero_ne_one ha

end P11.House
#print axioms P11.House.frame_projection
#print axioms P11.House.obstruction
