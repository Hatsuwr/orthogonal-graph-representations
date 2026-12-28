module

public import P11.Exterior

@[expose] public section

/-!
# Coupling projection samples on two cliques

Dummy labels are arbitrary rows of the orthogonal residual 1−UU*. These
rows need not form an ONB. The padded map is an isometry and the transition
between two padded maps is a partial isometry.
-/
open Matrix Finset Function
noncomputable section
namespace P11

variable {I J K C X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype K] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def pad (U : Matrix I X ℂ) : Matrix (X ⊕ I) I ℂ :=
  Matrix.fromRows Uᴴ (1-U * Uᴴ)

omit [Fintype I] [DecidableEq X] in
theorem pad_apply (U : Matrix I X ℂ) (x : X) (i : I) :
    pad U (Sum.inl x) i = Uᴴ x i := rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem pad_overlap (U : Matrix I X ℂ) (V : Matrix I Y ℂ) (x : X) (y : Y) :
    (pad U * (pad V)ᴴ) (Sum.inl x) (Sum.inl y) = (Uᴴ * V) x y := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pad_apply,
    star_star]

omit [DecidableEq X] [Fintype C] [DecidableEq C] in
theorem pad_row (U : Matrix I X ℂ) (P : Matrix I C ℂ) (x : X) (a : C) :
    (pad U * P) (Sum.inl x) a = (Uᴴ * P) x a := rfl

theorem pad_iso (U : Matrix I X ℂ) (hU : Uᴴ * U = 1) :
    (pad U)ᴴ * pad U = 1 := by
  have ht : (pad U)ᴴ = Matrix.fromCols U (1-U * Uᴴ) := by
    have h : (pad U)ᴴ = Matrix.fromCols (Uᴴ)ᴴ (1-U * Uᴴ)ᴴ := by
      ext i j
      cases j <;> rfl
    simpa using h
  have he : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U Uᴴ U, hU, Matrix.mul_one]
  rw [ht,pad,fromCols_mul_fromRows,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,he]
  abel

omit [Fintype C] in
theorem iso_composite {A : Matrix J I ℂ} {W : Matrix I C ℂ}
    (hA : Aᴴ * A = 1) (hW : Wᴴ * W = 1) :
    (A * W)ᴴ * (A * W) = 1 := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, hA, Matrix.mul_one, hW]

theorem couple_frames [DecidableEq K] (A : Matrix J I ℂ) (B : Matrix K I ℂ)
    (P : Matrix I C ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hP : Pᴴ * P = 1) :
    ∃ f, Coupling (fun s t => ((A * Bᴴ).submatrix s t).det ≠ 0)
      (sample (A * P)) (sample (B * P)) f := by
  have h : (A * Bᴴ)ᴴ * (A * Bᴴ) = B * Bᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc B, hA, Matrix.mul_one]
  have hpart : (A * Bᴴ)ᴴ * (A * Bᴴ) * ((A * Bᴴ)ᴴ * (A * Bᴴ)) =
      (A * Bᴴ)ᴴ * (A * Bᴴ) := by
    rw [h, ← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ B, hB, Matrix.mul_one]
  have ha : A * Bᴴ * (B * P) = A * P := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A, hB, Matrix.mul_one]
  have hw : (A * Bᴴ * (B * P))ᴴ * (A * Bᴴ * (B * P)) = 1 := by
    rw [ha]
    exact iso_composite hA hP
  have hc := couple_samples _ hpart _ (iso_composite hB hP) hw
  rw [ha] at hc
  exact hc

theorem couple_cliques (U : Matrix I X ℂ) (V : Matrix I Y ℂ) (P : Matrix I C ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hP : Pᴴ * P = 1) :
    ∃ f, Coupling (fun s t => ((pad U * (pad V)ᴴ).submatrix s t).det ≠ 0)
      (sample (pad U * P)) (sample (pad V * P)) f :=
  couple_frames _ _ _ (pad_iso _ hU) (pad_iso _ hV) hP

end P11