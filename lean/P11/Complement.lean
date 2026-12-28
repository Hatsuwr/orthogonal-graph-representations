module

public import P11.Complete
public import P11.Lift

@[expose] public section

/-!
# Complementation of strong laws
-/
open Matrix Finset Function
noncomputable section
namespace P11

variable {I V C D Ω X : Type}

def opposite (x : Option C) : Option Unit :=
  if x.isSome then none else some ()

lemma select_opposite (x : Option C) : select (opposite x) = 1 - select x := by
  cases x <;> norm_num [opposite,select]

/-- Existence of a global random subset with the specified clique laws.
Colorability is deduced separately on perfect graphs. -/
def Compatible (E : V → V → Prop) (K : Matrix V V ℂ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → V → Option Unit),
    (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧ Strong E K μ σ

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] {E : V → V → Prop}
  {U : Matrix I V ℂ} {P : Matrix I C ℂ} {Q : Matrix I D ℂ}

omit [DecidableEq I] [DecidableEq C] in
lemma kernel_diag (U : Matrix I V ℂ) (P : Matrix I C ℂ) (v : V) :
    kernel U P v v = (captured (Uᴴ * P) v : ℂ) := by
  simp only [kernel,captured,Matrix.mul_apply,Complex.ofReal_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]

lemma FramePair.kernel_sum (h : FramePair P Q) (U : Matrix I V ℂ) :
    kernel U P + kernel U Q = Uᴴ * U := by
  unfold kernel
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hsum : Uᴴ * (P * Pᴴ + Q * Qᴴ) * U = Uᴴ * U := by rw [h.sum,Matrix.mul_one]
  rw [Matrix.mul_add,Matrix.add_mul] at hsum
  simpa only [Matrix.mul_assoc] using hsum

lemma FramePair.capture_sum (h : FramePair P Q) (hU : Rays E U) (v : V) :
    captured (Uᴴ * P) v + captured (Uᴴ * Q) v = 1 := by
  have he := congrArg (fun M : Matrix V V ℂ => M v v) (h.kernel_sum U)
  apply Complex.ofReal_injective
  simpa only [Matrix.add_apply,kernel_diag,hU.unit,Complex.ofReal_one,Complex.ofReal_add]
    using he

lemma FramePair.clique_sum (h : FramePair P Q) (hU : Rays E U)
    [DecidableEq V] {S : Finset V} (hc : Clique E S) :
    (kernel U Q).submatrix ((↑) : S → V) ((↑) : S → V) =
    1 - (kernel U P).submatrix ((↑) : S → V) ((↑) : S → V) := by
  have he := h.symm.kernel_sum (restrictCols U S)
  rw [hU.on_clique hc] at he
  exact eq_sub_of_add_eq he

theorem Strong.complement [Fintype Ω] {μ : Ω → ℝ} {Z : Type} {σ : Ω → V → Option Z}
    (h : Strong E (kernel U P) μ σ) (hU : Rays E U) (pair : FramePair P Q) :
    Strong E (kernel U Q) μ (fun o v => opposite (σ o v)) := by
  classical
  intro S hc
  rw [pair.clique_sum hU hc]
  simp only [select_opposite]
  exact (h S hc).compl

theorem FramePair.strong_iff (h : FramePair P Q) (hU : Rays E U) :
    Compatible E (kernel U P) ↔ Compatible E (kernel U Q) := by
  constructor
  · rintro ⟨Ω, _, μ, σ, hp, hm, hs⟩
    exact ⟨Ω,inferInstance,μ,_,hp,hm,hs.complement hU h⟩
  · rintro ⟨Ω, _, μ, σ, hp, hm, hs⟩
    exact ⟨Ω,inferInstance,μ,_,hp,hm,hs.complement hU h.symm⟩

theorem strong_ambient (hU : Rays E U) (hP : Pᴴ * P = 1)
    (hsize : Fintype.card C + Fintype.card D = Fintype.card I) :
    ∃ Q : Matrix I D ℂ, FramePair P Q ∧
      (Compatible E (kernel U P) ↔ Compatible E (kernel U Q)) := by
  obtain ⟨Q,h⟩ := complete_frame hP hsize
  exact ⟨Q,h,h.strong_iff hU⟩

end P11
