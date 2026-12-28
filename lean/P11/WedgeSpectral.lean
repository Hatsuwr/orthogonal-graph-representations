module

public import P11.WedgeOccupancy
public import P11.Field

@[expose] public section

/-!
# Spectral reduction for real and complex positive contractions

The contraction is the original d-by-d matrix. Changing to its eigenbasis
preserves the rays' Gram data, and the eigenvalues are fractional
occupancies summing to the prescribed integer trace.
-/
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {V I : Type} {𝕜 : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I]
  {E : V → V → Prop} {k : ℕ} {p : V → ℝ}

def embed (𝕜 : Type) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z,RCLike.im z⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp [RCLike.mul_re,RCLike.mul_im,Complex.mul_re,Complex.mul_im]

lemma embed_star : RespectsStar (embed 𝕜) := by
  intro z
  apply Complex.ext <;> simp [embed,RCLike.star_def]

lemma embed_real (x : ℝ) : embed 𝕜 (x:𝕜) = (x:ℂ) := by
  apply Complex.ext <;> simp [embed]

lemma diagonalize {M : Matrix I I 𝕜}
    (hp : M.PosSemidef) (hc : (1-M).PosSemidef) (ht : M.trace = (k:𝕜)) :
    ∃ (R : Matrix I I 𝕜) (q : I → ℝ),
      R * Rᴴ = 1 ∧ M = R * Matrix.diagonal (fun i => (q i : 𝕜)) * Rᴴ ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = k := by
  let R : Matrix I I 𝕜 := hp.isHermitian.eigenvectorUnitary
  let q := hp.isHermitian.eigenvalues
  let D : Matrix I I 𝕜 := Matrix.diagonal (fun i => (q i : 𝕜))
  have h1 : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    hp.isHermitian.eigenvectorUnitary.property
  have h2 : Rᴴ * R = 1 := Matrix.mem_unitaryGroup_iff'.mp
    hp.isHermitian.eigenvectorUnitary.property
  have he : M = R * D * Rᴴ := by
    have h := hp.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hq : (1-D).PosSemidef := by
    have h := hc.conjTranspose_mul_mul_same R
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,h2,he,
      ←Matrix.mul_assoc,←Matrix.mul_assoc,h2,Matrix.one_mul,
      Matrix.mul_assoc,h2,Matrix.mul_one] at h
    exact h
  refine ⟨R,q,h1,he,fun i => ⟨hp.eigenvalues_nonneg i,?_⟩,?_⟩
  · have hn := RCLike.nonneg_iff.mp (hq.diag_nonneg (i:=i)) |>.1
    simpa [D] using hn
  · have h := hp.isHermitian.trace_eq_sum_eigenvalues
    rw [ht,←RCLike.ofReal_sum] at h
    simpa [q] using congrArg RCLike.re h.symm

omit [DecidableEq I] in
lemma mapped_rays {U Y : Matrix I V 𝕜} (he : Yᴴ * Y = Uᴴ * U)
    (hu : ∀ v, (Uᴴ * U) v v = 1)
    (ho : ∀ v w, E v w → (Uᴴ * U) v w = 0) :
    Rays E (Y.map (embed 𝕜)) := by
  have hm : (Y.map (embed 𝕜))ᴴ * Y.map (embed 𝕜) = (Uᴴ * U).map (embed 𝕜) := by
    rw [←embed_star.adj,←Matrix.map_mul,he]
  exact ⟨fun v => by rw [hm,Matrix.map_apply,hu,map_one],
    fun v w h => by rw [hm,Matrix.map_apply,ho _ _ h,map_zero]⟩

lemma mapped_diag (Y : Matrix I V 𝕜) (q : I → ℝ) (v : V) :
    embed 𝕜 ((Yᴴ * (Matrix.diagonal (fun i => (q i : 𝕜)) * Y)) v v) =
      (occupancy (Y.map (embed 𝕜)) q v : ℂ) := by
  rw [Matrix.mul_apply,map_sum,occupancy,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply,diagonal_mul,map_mul,map_mul,embed_real,embed_star _,
    Complex.star_def,Matrix.map_apply,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem raw_occupancy (h : p ∈ raw I 𝕜 E k) :
    ∃ (Y : Matrix I V ℂ) (q : I → ℝ), Rays E Y ∧ p = occupancy Y q ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = k := by
  obtain ⟨M,u,hp,hc,ht,hu,ho,_,hv⟩ := h
  obtain ⟨R,q,hR,he,hq,hk⟩ := diagonalize hp hc ht
  let U : Matrix I V 𝕜 := Matrix.of fun i v => u v i
  let Y := Rᴴ * U
  have hg : Yᴴ * Y = Uᴴ * U := by
    unfold Y
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ,hR,Matrix.mul_one]
  refine ⟨Y.map (embed 𝕜),q,mapped_rays hg hu ho,?_,hq,hk⟩
  have hm : Yᴴ * (Matrix.diagonal (fun i => (q i:𝕜)) * Y) = Uᴴ * (M * U) := by
    rw [he]
    simp only [Y,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  ext v
  have hx : (Uᴴ * (M * U)) v v = (p v : 𝕜) := hv v
  apply Complex.ofReal_injective
  rw [←mapped_diag,hm,hx,embed_real]

lemma raw_dim (h : p ∈ raw I 𝕜 E k) : k ≤ Fintype.card I := by
  obtain ⟨_,q,_,_,hq,he⟩ := raw_occupancy h
  have hh := sum_le_sum (s:=univ) (fun i _ => (hq i).2)
  rw [he] at hh
  simpa using hh

variable [Fintype V] [DecidableEq V] {C : Type} [Fintype C] [DecidableEq C]

theorem Envelope.raw_upper (h : Envelope E I C) (𝕜 : Type) [RCLike 𝕜] :
    raw I 𝕜 E (Fintype.card C) ⊆ Slice.hull (Budget E (Fintype.card I) (Fintype.card C)) := by
  intro p hp
  obtain ⟨Y,q,hY,rfl,hq,hk⟩ := raw_occupancy hp
  exact h.occupancy hY hq hk

end Wedge
end P11