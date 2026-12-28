module

public import P11.Binet

@[expose] public section

/-!
# Projection sampling on a basis

The input matrix W records coefficients of the k orthonormal columns of an
arbitrary k-dimensional subspace in the given basis. The probability of an
ordered tuple is the squared determinant of its row restriction divided by k!.
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11

variable {I C : Type} [Fintype C] [DecidableEq C]

def amplitude (W : Matrix I C ℂ) (s : C → I) : ℂ :=
  (W.submatrix s id).det

def sample (W : Matrix I C ℂ) (s : C → I) : ℝ :=
  Complex.normSq (amplitude W s) / mult C

def captured (W : Matrix I C ℂ) (i : I) : ℝ :=
  ∑ a, Complex.normSq (W i a)

theorem sample_nonneg (W : Matrix I C ℂ) (s : C → I) : 0 ≤ sample W s :=
  div_nonneg (Complex.normSq_nonneg _) mult_pos.le

theorem sample_injective (W : Matrix I C ℂ) (s : C → I) (h : 0 < sample W s) :
    Injective s := by
  intro i j he
  by_contra hn
  have hz : amplitude W s = 0 := by
    apply Matrix.det_zero_of_row_eq hn
    funext k
    simp [he]
  simp [sample, hz] at h

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem sample_total (W : Matrix I C ℂ) :
    (↑(∑ s, sample W s) : ℂ) = (Wᴴ * W).det := by
  have h := binet Wᴴ W
  have h' (s : C → I) : (Wᴴ.submatrix id s).det * (W.submatrix s id).det =
      (↑(Complex.normSq (amplitude W s)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, ← Matrix.conjTranspose_submatrix,
      Matrix.det_conjTranspose]
    rfl
  simp_rw [h'] at h
  simp only [sample, ← Finset.sum_div, Complex.ofReal_div, Complex.ofReal_sum]
  rw [h]
  rw [mul_div_cancel_left₀ _ mult_ne]

omit [DecidableEq I] in
theorem sample_one (W : Matrix I C ℂ) (hW : Wᴴ * W = 1) : ∑ s, sample W s = 1 := by
  apply Complex.ofReal_injective
  rw [sample_total, hW, det_one, Complex.ofReal_one]

/-- Set one coefficient row to zero. -/
def dropRow (W : Matrix I C ℂ) (i : I) : Matrix I C ℂ :=
  Matrix.of fun j a => if j = i then 0 else W j a

omit [Fintype C] [DecidableEq C] [Fintype I] in
theorem dropRow_apply (W : Matrix I C ℂ) (i j : I) (a : C) :
    dropRow W i j a = if j = i then 0 else W j a := rfl

omit [Fintype I] in
theorem dropRow_sample (W : Matrix I C ℂ) (i : I) (s : C → I) :
    sample (dropRow W i) s = if i ∈ Set.range s then 0 else sample W s := by
  split
  · rename_i h
    obtain ⟨a,ha⟩ := h
    have hz : amplitude (dropRow W i) s = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro j
      simp [dropRow_apply,ha]
    simp [sample, hz]
  · rename_i h
    have hne (a : C) : s a ≠ i := fun he => h ⟨a,he⟩
    have hmat : (dropRow W i).submatrix s id = W.submatrix s id := by
      ext a b
      simp [dropRow_apply,hne]
    simp [sample,amplitude,hmat]

omit [Fintype C] [DecidableEq C] in
theorem dropRow_gram (W : Matrix I C ℂ) (i : I) :
    (dropRow W i)ᴴ * dropRow W i =
      Wᴴ * W - replicateCol Unit (fun a => conj (W i a)) * replicateRow Unit (W i) := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, dropRow_apply, Complex.star_def,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Fintype.sum_unique]
  calc
    _ = ∑ j, (conj (W j a) * W j b - (if j=i then conj (W i a) * W i b else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j=i
      · simp [h]
      · simp [h]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

theorem dropRow_total (W : Matrix I C ℂ) (hW : Wᴴ * W = 1) (i : I) :
    ∑ s, sample (dropRow W i) s = 1 - captured W i := by
  apply Complex.ofReal_injective
  rw [sample_total, dropRow_gram, hW, Matrix.det_one_sub_mul_comm, Matrix.det_unique,
    Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply]
  simp only [captured, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Complex.normSq_eq_conj_mul_self]
  simp_rw [mul_comm (W i _)]

theorem sample_marginal (W : Matrix I C ℂ) (hW : Wᴴ * W = 1) (i : I) :
    ∑ s, (if i ∈ Set.range s then sample W s else 0) = captured W i := by
  have h : (∑ s, (if i ∈ Set.range s then sample W s else 0)) +
      (∑ s, sample (dropRow W i) s) = ∑ s, sample W s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dropRow_sample]
    split <;> simp
  rw [sample_one W hW, dropRow_total W hW] at h
  linarith

omit [Fintype I] [DecidableEq I] in
theorem amplitude_mul {J : Type} [Fintype J]
    (A : Matrix I J ℂ) (W : Matrix J C ℂ) :
    amplitude (A * W) = (compound C A) *ᵥ amplitude W := by
  funext s
  have h := binet (A.submatrix s id) W
  simp only [Matrix.submatrix_submatrix, id_comp, comp_id] at h
  have he : A.submatrix s id * W = (A * W).submatrix s id := by
    ext i j
    rfl
  rw [he] at h
  simp only [Matrix.mulVec, dotProduct, compound_apply, amplitude, div_mul_eq_mul_div,
    ← sum_div]
  rw [h]
  rw [mul_div_cancel_left₀ _ mult_ne]
end P11