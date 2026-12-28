module

public import P11.Sample

@[expose] public section

/-!
# Finite determinantal laws and complementation

The kernel determines all inclusion moments of the indicator functions.
We allow any finite reindexing of a tested subfamily. Working at this level
makes restriction and complementation independent of any basis choices.
-/
open Matrix Finset Function
noncomputable section
namespace P11
variable {X Y B Ω : Type}

def splice [DecidableEq X] (M : Matrix X X ℂ) (S : Finset X) : Matrix X X ℂ :=
  Matrix.of fun i j => if j ∈ S then M i j else (1 : Matrix X X ℂ) i j

theorem det_splice [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (S : Finset X) :
    (splice M S).det = (M.submatrix ((↑) : S → X) ((↑) : S → X)).det := by
  let e := Equiv.sumCompl (fun x => x ∈ S)
  let Y := {x : X // x ∉ S}
  let r : S → X := Subtype.val
  let t : Y → X := Subtype.val
  have he : (splice M S).submatrix e e =
      fromBlocks (M.submatrix r r) 0 (M.submatrix t r) 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [e,splice,r,j.property]
      | inr j =>
        have hne : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
        simp [e,splice,j.property,hne,Matrix.one_apply]
    | inr i =>
      cases j with
      | inl j => simp [e,splice,r,t,j.property]
      | inr j => simp [e,splice,j.property,Matrix.one_apply,Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e,he,det_fromBlocks_zero₁₂, det_one,mul_one]

theorem det_add_identity [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    (M + 1).det = ∑ S ∈ (univ : Finset X).powerset,
      (M.submatrix ((↑) : S → X) ((↑) : S → X)).det := by
  simp_rw [← det_splice, Matrix.det_apply', Matrix.add_apply, Finset.prod_add,
    Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_mul_prod_compl S (fun i => splice M S (σ i) i)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) ?_
  · simp [splice,hi]
  · rw [← compl_eq_univ_sdiff]
    exact prod_congr rfl fun j hj => by simp [splice,mem_compl.mp hj]

theorem det_one_sub [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    (1-M).det = ∑ S ∈ (univ : Finset X).powerset, (-1:ℂ)^S.card *
      (M.submatrix ((↑) : S → X) ((↑) : S → X)).det := by
  rw [sub_eq_add_neg,add_comm,det_add_identity]
  refine sum_congr rfl fun S _ => ?_
  change (-(M.submatrix ((↑) : S → X) ((↑) : S → X))).det = _
  rw [Matrix.det_neg,Fintype.card_coe]

variable [Fintype Ω]

def Determinantal (μ : Ω → ℝ) (z : Ω → X → ℝ) (K : Matrix X X ℂ) :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (e : B → X), Injective e →
    (↑(∑ o, μ o * ∏ x, z o (e x)) : ℂ) = (K.submatrix e e).det

theorem Determinantal.restrict {μ : Ω → ℝ} {z : Ω → X → ℝ} {K : Matrix X X ℂ}
    (h : Determinantal μ z K) {a : Y → X} (ha : Injective a) :
    Determinantal μ (fun o y => z o (a y)) (K.submatrix a a) := by
  intro B _ _ e he
  exact h B (a ∘ e) (ha.comp he)

theorem Determinantal.compl [DecidableEq X] {μ : Ω → ℝ} {z : Ω → X → ℝ}
    {K : Matrix X X ℂ} (h : Determinantal μ z K) :
    Determinantal μ (fun o i => 1-z o i) (1-K) := by
  intro B _ _ e he
  have hs : (1-K).submatrix e e = 1-K.submatrix e e := by
    change (1 : Matrix X X ℂ).submatrix e e - K.submatrix e e = _
    rw [Matrix.submatrix_one _ he]
  rw [hs,det_one_sub]
  simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.mul_sum]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  let t := e ∘ ((↑) : S → B)
  have ht := h S t (he.comp Subtype.val_injective)
  rw [Matrix.submatrix_submatrix, ← ht]
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun o _ => ?_
  have hp : (∏ x : S, z o (t x)) = ∏ i ∈ S, z o (e i) :=
    prod_coe_sort S (fun i => z o (e i))
  rw [hp, Finset.prod_neg]
  push_cast
  ring

end P11