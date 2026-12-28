module

public import P11.GapAmbient
public import P11.Complement
public import P11.WedgeSpectral

@[expose] public section

/-!
# Relating the two definitions of a projection profile

An actual real or complex Hermitian projector can be written in its
eigenbasis as a coordinate frame in the same dimension. Conversely
each complex orthonormal frame yields an idempotent positive contraction.
-/
open Matrix Finset Function
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace P11.Wedge

variable {V I C 𝕜 : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [RCLike 𝕜] {E : V → V → Prop} {p : V → ℝ}

lemma diagonal_projector {M R D : Matrix I I 𝕜} (hr : R * Rᴴ = 1)
    (he : M = R * D * Rᴴ) (hid : M * M = M) : D * D = D := by
  have hl : Rᴴ * R = 1 := mul_eq_one_comm.mp hr
  have hd : Rᴴ * M * R = D := by
    rw [he,←Matrix.mul_assoc,←Matrix.mul_assoc,hl,Matrix.one_mul,Matrix.mul_assoc,hl,
      Matrix.mul_one]
  calc
    _ = Rᴴ * M * R * (Rᴴ * M * R) := by rw [hd]
    _ = Rᴴ * M * (R * Rᴴ) * M * R := by simp only [Matrix.mul_assoc]
    _ = D := by rw [hr,Matrix.mul_one,Matrix.mul_assoc Rᴴ M M,hid,hd]

lemma binary_diagonal {q : I → ℝ}
    (hd : let D := Matrix.diagonal (fun i => (q i : 𝕜)); D * D = D) :
    ∃ T : Finset I, q = House.binary T := by
  classical
  refine ⟨univ.filter (fun i => q i ≠ 0),?_⟩
  ext i
  by_cases hi : q i = 0
  · simp [House.binary,hi]
  · have hh : (q i : 𝕜) * q i = q i := by
      simpa [Matrix.diagonal_mul_diagonal] using
        congrArg (fun X : Matrix I I 𝕜 => X i i) hd
    have hi' : (q i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hi
    have h1 : (q i : 𝕜) = 1 := (mul_eq_left₀ hi').mp hh
    have hv : q i = 1 := RCLike.ofReal_injective (K:=𝕜) (by simpa using h1)
    simp [House.binary,hv]

theorem projective_frame (hp : p ∈ projective I 𝕜 E (Fintype.card C)) :
    ∃ (U : Matrix I V ℂ) (P : Matrix I C ℂ), Rays E U ∧ Pᴴ * P = 1 ∧
      captured (Uᴴ * P) = p := by
  obtain ⟨M,u,⟨hM,hc,ht,hu,ho,_,hv⟩,hid⟩ := hp
  obtain ⟨R,q,hR,he,_,hk⟩ := diagonalize hM hc ht
  obtain ⟨T,hT⟩ := binary_diagonal (diagonal_projector hR he hid)
  have hs : T.card = Fintype.card C := by
    rw [hT] at hk
    simpa [House.binary] using hk
  let U : Matrix I V 𝕜 := Matrix.of fun i v => u v i
  let Y := Rᴴ * U
  have hg : Yᴴ * Y = Uᴴ * U := by
    unfold Y
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ,hR,Matrix.mul_one]
  obtain ⟨P,hP,hp⟩ := coordinate_occupancy (C:=C) (Y.map (embed 𝕜)) hs
  refine ⟨Y.map (embed 𝕜),P,mapped_rays hg hu ho,hP,?_⟩
  have hm : Yᴴ * (Matrix.diagonal (fun i => (q i:𝕜)) * Y) = Uᴴ * (M * U) := by
    rw [he]
    simp only [Y,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hp,←hT]
  ext v
  have hx : (Uᴴ * (M * U)) v v = (p v : 𝕜) := hv v
  apply Complex.ofReal_injective
  rw [←mapped_diag,hm,hx,embed_real]

theorem frame_projective {U : Matrix I V ℂ} {P : Matrix I C ℂ}
    (hu : Rays E U) (hp : Pᴴ * P = 1) :
    captured (Uᴴ * P) ∈ projective I ℂ E (Fintype.card C) := by
  have hid : (P * Pᴴ) * (P * Pᴴ) = P * Pᴴ := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc P Pᴴ P,hp,Matrix.mul_one]
  have hh : (P * Pᴴ).IsHermitian := by simp [IsHermitian]
  obtain ⟨hM,hc⟩ := psd_of_projection hh hid
  refine ⟨P * Pᴴ,fun v i => U i v,⟨hM,hc,?_,hu.unit,hu.orth,?_,?_⟩,hid⟩
  · rw [Matrix.trace_mul_comm,hp,trace_one]
  · intro v
    exact sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  · intro v
    change (Uᴴ * ((P * Pᴴ) * U)) v v = (captured (Uᴴ * P) v : ℂ)
    rw [←kernel_diag,kernel,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]

theorem projective_iff_frame :
    p ∈ projective I ℂ E (Fintype.card C) ↔
      ∃ (U : Matrix I V ℂ) (P : Matrix I C ℂ), Rays E U ∧ Pᴴ * P = 1 ∧
        captured (Uᴴ * P) = p := by
  refine ⟨projective_frame,?_⟩
  rintro ⟨U,P,hu,hp,rfl⟩
  exact frame_projective hu hp

end P11.Wedge