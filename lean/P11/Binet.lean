module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
/-!
# Exterior coordinates on ordered tuples

All C-tuples of indices are used. Singular tuples have zero weight. The
normalization is the size of the permutation group of C, so no global choice
of an ordering of any auxiliary ONB is needed.
-/
namespace P11
variable {I J K C : Type} [Fintype C] [DecidableEq C]

def mult (C : Type) [Fintype C] [DecidableEq C] : ℝ :=
  Fintype.card (Equiv.Perm C)

theorem mult_pos : 0 < mult C := by
  unfold mult
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm C))

theorem mult_ne : (mult C : ℂ) ≠ 0 := by
  exact_mod_cast (mult_pos (C := C)).ne'

variable [Fintype I] [Fintype J] [Fintype K]

theorem expand_product (A : Matrix C I ℂ) (B : Matrix I C ℂ) :
    (A * B).det =
      ∑ x : C → I, (A.submatrix id x).det * ∏ j : C, B (x j) j := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum, Matrix.submatrix_apply,
    id_eq, Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]

theorem binet (A : Matrix C I ℂ) (B : Matrix I C ℂ) :
    (∑ x : C → I, (A.submatrix id x).det * (B.submatrix x id).det) =
      (mult C : ℂ) * (A * B).det := by
  classical
  simp only [Matrix.det_apply' (B.submatrix _ id), Matrix.submatrix_apply,
    id_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : (mult C : ℂ) * (A * B).det =
      ∑ _σ : Equiv.Perm C, (A * B).det := by
    simp [mult]
  rw [h, expand_product]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I)) _ _ fun x => ?_
  change _ = (A.submatrix id (x ∘ σ)).det * ∏ j, B (x (σ j)) j
  have hp : A.submatrix id (x ∘ σ) = (A.submatrix id x).submatrix id σ := rfl
  rw [hp, Matrix.det_permute']
  ring

def compound (C : Type) [Fintype C] [DecidableEq C] (A : Matrix I J ℂ) :
    Matrix (C → I) (C → J) ℂ :=
  Matrix.of fun s t => (A.submatrix s t).det / mult C

omit [Fintype I] [Fintype J] in
theorem compound_apply (A : Matrix I J ℂ) (s : C → I) (t : C → J) :
    compound C A s t = (A.submatrix s t).det / mult C := rfl

omit [Fintype I] [Fintype J] in
theorem compound_adj (A : Matrix I J ℂ) :
    compound C (Aᴴ) = (compound C A)ᴴ := by
  ext s t
  rw [Matrix.conjTranspose_apply, compound_apply, compound_apply,
    ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose]
  simp

omit [Fintype I] [Fintype K] in
theorem compound_mul (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    compound C (A * B) = compound C A * compound C B := by
  ext s t
  rw [Matrix.mul_apply, compound_apply]
  simp_rw [compound_apply, div_mul_div_comm, ← Finset.sum_div]
  have h := binet (A.submatrix s id) (B.submatrix id t)
  simp only [Matrix.submatrix_submatrix, id_comp, comp_id] at h
  have he : A.submatrix s id * B.submatrix id t = (A * B).submatrix s t := by
    ext i j
    rfl
  rw [h, he]
  field_simp [mult_ne]

end P11