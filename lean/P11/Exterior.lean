module

public import P11.Hall

@[expose] public section

/-!
# A single common projection gives a coupling on the nonzero change-of-basis minors
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]

def energy (u : I → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

theorem energy_nonneg (u : I → ℂ) : 0 ≤ energy u :=
  sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem energy_dot (u : I → ℂ) :
    (energy u : ℂ) = star u ⬝ᵥ u := by
  simp [energy,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,dotProduct]

theorem energy_mul (A : Matrix I J ℂ) (u : J → ℂ) :
    (energy (A *ᵥ u) : ℂ) = star u ⬝ᵥ (Aᴴ * A) *ᵥ u := by
  rw [energy_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

variable [DecidableEq J]

theorem energy_contract (A : Matrix I J ℂ) (hA : Aᴴ * A * (Aᴴ * A) = Aᴴ * A)
    (u : J → ℂ) : energy (A *ᵥ u) ≤ energy u := by
  let N := (1 : Matrix J J ℂ) - Aᴴ * A
  have hN : Nᴴ * N = N := by
    unfold N
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hA, sub_self, sub_zero]
  have he : energy u - energy (A *ᵥ u) = energy (N *ᵥ u) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub,energy_dot,energy_mul,energy_mul,hN]
    unfold N
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
  exact sub_nonneg.mp (he.symm ▸ energy_nonneg (N *ᵥ u))

theorem transfer_cut (A : Matrix I J ℂ) (hA : Aᴴ * A * (Aᴴ * A) = Aᴴ * A)
    (u : J → ℂ) (s : Finset I) (t : Finset J)
    (h : ∀ i ∈ s, ∀ j, A i j ≠ 0 → j ∈ t) :
    (∑ i ∈ s, Complex.normSq ((A *ᵥ u) i)) ≤ ∑ j ∈ t, Complex.normSq (u j) := by
  let v j := if j ∈ t then u j else 0
  have hv : energy v = ∑ j ∈ t, Complex.normSq (u j) := by
    unfold energy
    rw [← Finset.sum_filter_of_ne (p := fun j => j ∈ t)]
    · simp [v, apply_ite]
    · intro j _ hne
      by_contra hnot
      simp [v,hnot] at hne
  have hs (i : I) (hi : i ∈ s) : (A *ᵥ u) i = (A *ᵥ v) i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ t
    · simp [v,hj]
    · simp [show A i j = 0 by by_contra hn; exact hj (h i hi j hn)]
  calc
    _ = ∑ i ∈ s, Complex.normSq ((A *ᵥ v) i) := sum_congr rfl
      (fun i hi => congrArg _ (hs i hi))
    _ ≤ energy (A *ᵥ v) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => Complex.normSq_nonneg _)
    _ ≤ _ := (energy_contract A hA v).trans_eq hv

variable [DecidableEq C]

omit [DecidableEq J] in
theorem compound_contract (A : Matrix I J ℂ) (hA : Aᴴ * A * (Aᴴ * A) = Aᴴ * A) :
    (compound C A)ᴴ * compound C A * ((compound C A)ᴴ * compound C A) =
      (compound C A)ᴴ * compound C A := by
  rw [← compound_adj, ← compound_mul, ← compound_mul, hA]

/-- Transport projection samples through a partial isometry between two frames.
The coupling gives no mass to a pair of tuples if the corresponding minor vanishes. -/
theorem couple_samples (A : Matrix I J ℂ) (hA : Aᴴ * A * (Aᴴ * A) = Aᴴ * A)
    (W : Matrix J C ℂ) (hW : Wᴴ * W = 1)
    (hAW : (A * W)ᴴ * (A * W) = 1) :
    ∃ f, Coupling (fun s t => (A.submatrix s t).det ≠ 0)
      (sample (A * W)) (sample W) f := by
  refine couple (sample_nonneg (A * W)) (sample_nonneg W)
    ((sample_one _ hAW).trans (sample_one _ hW).symm) ?_
  intro s t h
  have hc : ∀ i ∈ s, ∀ j, compound C A i j ≠ 0 → j ∈ t := by
    intro i hi j hn
    apply h i hi j
    intro hz
    simp [compound_apply,hz] at hn
  have hl := transfer_cut _ (compound_contract A hA) (amplitude W) s t hc
  simp only [sample, amplitude_mul, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hl mult_pos.le

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem support_perm {A : Matrix I J ℂ} {s : C → I} {t : C → J}
    (h : (A.submatrix s t).det ≠ 0) :
    ∃ σ : Equiv.Perm C, ∀ i, A (s (σ i)) (t i) ≠ 0 := by
  by_contra! hm
  apply h
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := hm σ
  apply mul_eq_zero_of_right
  exact prod_eq_zero (f := fun j => A.submatrix s t (σ j) j) (mem_univ i) hi

end P11