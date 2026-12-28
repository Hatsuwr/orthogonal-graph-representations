module

public import P11.WedgeOps

@[expose] public section

/-! The exterior reflection tests occurrence of a basis coordinate. -/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable {J : Type} [Fintype J] [DecidableEq J]

def axis (j : J) : Matrix J Unit ℂ := oneColumn 1 j

omit [Fintype J] in
lemma axis_apply (j r : J) : axis j r () = if r = j then 1 else 0 :=
  Matrix.one_apply

def sgn (j r : J) : ℂ := if r = j then -1 else 1

omit [Fintype J] in
lemma axis_reflect (j : J) : reflect (axis j) = Matrix.diagonal (sgn j) := by
  ext r c
  simp only [reflect,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,
    Matrix.conjTranspose_apply,sgn,Matrix.diagonal_apply,Matrix.one_apply]
  change (if r = c then (1:ℂ) else 0) - axis j r () * star (axis j c ()) -
    axis j r () * star (axis j c ()) = _
  rw [axis_apply,axis_apply]
  by_cases h : r = j <;> by_cases h' : c = j
  · subst r; subst c; norm_num
  · subst r; simp [h',Ne.symm h']
  · subst c; simp [h]
  · simp [h,h']

omit [Fintype J] [DecidableEq C] in
lemma sign_hit {s : C → J} (hs : Injective s) (j : J) :
    ∏ k, sgn j (s k) = if j ∈ Set.range s then -1 else 1 := by
  split
  · next h =>
    obtain ⟨k,rfl⟩ := h
    rw [prod_eq_single_of_mem k (mem_univ _)]
    · simp [sgn]
    · intro i _ hn
      simp [sgn,show s i ≠ s k from fun he => hn (hs he)]
  · next h =>
    exact prod_eq_one fun i _ =>
      ite_eq_right (show s i ≠ j from fun he => h ⟨i,he⟩)

omit [Fintype I] [DecidableEq I] in
lemma reflect_row (A : Matrix J I ℂ) {s : C → J} (hs : Injective s) (j : J) (t : C → I) :
    compound C (reflect (axis j) * A) s t =
      (if j ∈ Set.range s then -1 else 1 : ℂ) * compound C A s t := by
  have he : (reflect (axis j) * A).submatrix s t =
      Matrix.diagonal (fun k => sgn j (s k)) * A.submatrix s t := by
    rw [axis_reflect]
    ext r c
    simp [Matrix.diagonal_mul]
  rw [compound_apply,compound_apply,he,det_mul,det_diagonal,sign_hit hs,mul_div_assoc]

lemma gate_row {A : Matrix J I ℂ} (hA : Aᴴ * A = 1)
    {x : Matrix I Unit ℂ} {j : J} (hx : A * x = axis j)
    {s : C → J} (hs : Injective s) (t : C → I) (b : Bool) :
    (compound C A * gate C x b) s t =
      if (b = true ↔ j ∈ Set.range s) then compound C A s t else 0 := by
  have he : A * reflect x = reflect (axis j) * A := by
    rw [←hx,reflect_intertwine hA]
  cases b <;> by_cases hh : j ∈ Set.range s <;>
    simp [gate,yes,Matrix.mul_sub,compound_lift,he,reflect_row A hs,hh] <;> ring

lemma gate_row_mul {A : Matrix J I ℂ} (hA : Aᴴ * A = 1)
    {x : Matrix I Unit ℂ} {j : J} (hx : A * x = axis j)
    {s : C → J} (hs : Injective s) (t : C → I) (b : Bool)
    (M : Matrix (C → I) (C → I) ℂ) :
    (compound C A * (gate C x b * M)) s t =
      if (b = true ↔ j ∈ Set.range s) then (compound C A * M) s t else 0 := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [gate_row hA hx hs]
  split <;> simp_all

end Wedge
end P11