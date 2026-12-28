module

public import P11.Bounds

@[expose] public section
open Matrix Finset Function
open scoped InnerProductSpace
noncomputable section
namespace P11

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
  {𝕜 : Type} [RCLike 𝕜]

def ecols (A : Matrix I C 𝕜) (x : C) : EuclideanSpace 𝕜 I :=
  WithLp.toLp 2 (fun i => A i x)

omit [Fintype C] [DecidableEq C] in
lemma column_inner (A : Matrix I C 𝕜) (x y : C) :
    ⟪ecols A x, ecols A y⟫_𝕜 = (Aᴴ * A) x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,Matrix.mul_apply]
  rfl

omit [Fintype C] in
lemma columns_orthonormal {A : Matrix I C 𝕜} (h : Aᴴ * A = 1) :
    Orthonormal 𝕜 (ecols A) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [column_inner,h,Matrix.one_apply]

lemma columns_size {A : Matrix I C 𝕜} (h : Aᴴ * A = 1) :
    Fintype.card C ≤ Fintype.card I := by
  simpa [finrank_euclideanSpace] using
    (columns_orthonormal h).linearIndependent.fintype_card_le_finrank

variable [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]

structure FramePair (A : Matrix I C 𝕜) (B : Matrix I D 𝕜) : Prop where
  left : Aᴴ * A = 1
  right : Bᴴ * B = 1
  orth : Aᴴ * B = 0
  sum : A * Aᴴ + B * Bᴴ = 1

lemma FramePair.symm {A : Matrix I C 𝕜} {B : Matrix I D 𝕜}
    (h : FramePair A B) : FramePair B A := by
  refine ⟨h.right,h.left,?_,(add_comm _ _).trans h.sum⟩
  simpa using congrArg Matrix.conjTranspose h.orth

theorem complete_frame {A : Matrix I C 𝕜} (hA : Aᴴ * A = 1)
    (hsize : Fintype.card C + Fintype.card D = Fintype.card I) :
    ∃ B : Matrix I D 𝕜, FramePair A B := by
  classical
  let s : Set (C ⊕ D) := Set.range Sum.inl
  let f : C ⊕ D → EuclideanSpace 𝕜 I := Sum.elim (ecols A) (fun _ => 0)
  have hp : Orthonormal 𝕜 (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    obtain ⟨x,rfl⟩ := hi
    obtain ⟨y,rfl⟩ := hj
    simpa [s,f,Set.domRestrict,Subtype.ext_iff] using
      (orthonormal_iff_ite.mp (columns_orthonormal hA) x y)
  have hc : Module.finrank 𝕜 (EuclideanSpace 𝕜 I) = Fintype.card (C ⊕ D) := by
    rw [finrank_euclideanSpace,Fintype.card_sum,hsize]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc hp
  let B := Matrix.of fun i (j : D) => b (Sum.inr j) i
  let M := Matrix.fromCols A B
  have he : ecols M = b := by
    funext a
    cases a with
    | inl i =>
      rw [hb _ (show Sum.inl i ∈ s from ⟨i,rfl⟩)]
      rfl
    | inr i => rfl
  have hM : Mᴴ * M = 1 := by
    ext i j
    rw [← column_inner,he, orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]
  have ht : Mᴴ = Matrix.fromRows Aᴴ Bᴴ := by
    ext i j
    cases i <;> rfl
  have hz : M * Mᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq
      (Fintype.card_sum.trans hsize))).mp hM
  rw [ht,show M = Matrix.fromCols A B from rfl, fromCols_mul_fromRows] at hz
  refine ⟨B,hA,?_,?_,hz⟩
  · ext i j
    change (Mᴴ * M) (Sum.inr i) (Sum.inr j) = _
    rw [hM]
    simp [Matrix.one_apply]
  · ext i j
    change (Mᴴ * M) (Sum.inl i) (Sum.inr j) = _
    rw [hM]
    simp

end P11