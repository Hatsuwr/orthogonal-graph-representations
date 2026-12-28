module

public import P11.Wedge

@[expose] public section

/-!
# A unitary exterior representation on all ordered coordinates

The normalized compound of the identity is the alternating projection.
We extend the exterior group representation by the identity on its
orthogonal complement, so all split matrices act on a plain function space.
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [Fintype I] in
lemma anti_adj : (anti C I)ᴴ = anti C I := by
  rw [anti,← compound_adj,conjTranspose_one]

lemma anti_left (A : Matrix I I ℂ) : anti C I * compound C A = compound C A := by
  rw [anti,←compound_mul,Matrix.one_mul]

lemma anti_right (A : Matrix I I ℂ) : compound C A * anti C I = compound C A := by
  rw [anti,←compound_mul,Matrix.mul_one]

lemma anti_sq : anti C I * anti C I = anti C I := anti_left _

omit [Fintype I] in
lemma lift_one : lift C (1 : Matrix I I ℂ) = 1 := by
  rw [lift,anti,sub_add_cancel]

omit [Fintype I] in
lemma lift_adj (A : Matrix I I ℂ) : (lift C A)ᴴ = lift C Aᴴ := by
  rw [lift,lift,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
    anti_adj,compound_adj]

lemma lift_mul (A B : Matrix I I ℂ) : lift C (A * B) = lift C A * lift C B := by
  simp only [lift,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,anti_sq,anti_left,anti_right,compound_mul]
  abel

lemma lift_anti (A : Matrix I I ℂ) : lift C A * anti C I = compound C A := by
  rw [lift,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,anti_sq,anti_right,sub_self,zero_add]

lemma anti_lift (A : Matrix I I ℂ) : anti C I * lift C A = compound C A := by
  rw [lift,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,anti_sq,anti_left,sub_self,zero_add]

omit [Fintype I] in
lemma reflect_adj (x : Matrix I Unit ℂ) : (reflect x)ᴴ = reflect x := by
  simp [reflect]

lemma reflect_sq {x : Matrix I Unit ℂ} (hx : xᴴ * x = 1) :
    reflect x * reflect x = 1 := by
  have he : x * xᴴ * (x * xᴴ) = x * xᴴ := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc x xᴴ x,hx,Matrix.mul_one]
  simp only [reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,he]
  abel

lemma lift_iso {A : Matrix I I ℂ} (h : Aᴴ * A = 1) :
    (lift C A)ᴴ * lift C A = 1 := by
  rw [lift_adj,←lift_mul,h,lift_one]

omit [Fintype I] in
lemma yes_adj (x : Matrix I Unit ℂ) : (yes C x)ᴴ = yes C x := by
  simp [yes,lift_adj,reflect_adj]

lemma yes_sq {x : Matrix I Unit ℂ} (hx : xᴴ * x = 1) :
    yes C x * yes C x = yes C x := by
  have hr : lift C (reflect x) * lift C (reflect x) = 1 := by
    rw [←lift_mul,reflect_sq hx,lift_one]
  rw [yes,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hr]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply,smul_eq_mul]
  ring

omit [Fintype I] in
lemma gate_adj (x : Matrix I Unit ℂ) (b : Bool) : (gate C x b)ᴴ = gate C x b := by
  cases b <;> simp [gate,yes_adj]

lemma gate_sq {x : Matrix I Unit ℂ} (hx : xᴴ * x = 1) (b : Bool) :
    gate C x b * gate C x b = gate C x b := by
  cases b
  · simp [gate,Matrix.sub_mul,Matrix.mul_sub,yes_sq hx]
  · exact yes_sq hx

omit [Fintype I] in
lemma gate_add (x : Matrix I Unit ℂ) : gate C x false + gate C x true = 1 := by
  simp [gate]

omit [Fintype I] in
lemma gate_sub (x : Matrix I Unit ℂ) : gate C x false - gate C x true = lift C (reflect x) := by
  ext i j
  simp [gate,yes]
  ring

lemma gate_orth {x : Matrix I Unit ℂ} (hx : xᴴ * x = 1) {a b : Bool} (hab : a ≠ b) :
    (gate C x a)ᴴ * gate C x b = 0 := by
  rw [gate_adj]
  cases a <;> cases b <;> simp_all [gate,Matrix.sub_mul,Matrix.mul_sub,yes_sq hx]

lemma anti_gate (x : Matrix I Unit ℂ) (b : Bool) :
    anti C I * gate C x b = gate C x b * anti C I := by
  cases b <;> simp [gate,yes,Matrix.mul_sub,Matrix.sub_mul,
    anti_lift,lift_anti]

variable {J : Type} [Fintype J] [DecidableEq J]

lemma reflect_intertwine {A : Matrix J I ℂ} (hA : Aᴴ * A = 1) (x : Matrix I Unit ℂ)
    : reflect (A * x) * A = A * reflect x := by
  simp only [reflect,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,hA]

lemma gate_lift {A : Matrix I I ℂ} (hA : Aᴴ * A = 1)
    (x : Matrix I Unit ℂ) (b : Bool) :
    gate C (A * x) b * lift C A = lift C A * gate C x b := by
  cases b <;> simp only [gate, Bool.false_eq_true,↓reduceIte,yes,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    ←lift_mul,reflect_intertwine hA]

omit [Fintype I] [DecidableEq I] in
lemma left_anti (A : Matrix J I ℂ) : anti C J * compound C A = compound C A := by
  rw [anti,←compound_mul,Matrix.one_mul]

omit [Fintype J] [DecidableEq J] in
lemma right_anti (A : Matrix J I ℂ) : compound C A * anti C I = compound C A := by
  rw [anti,←compound_mul,Matrix.mul_one]

omit [Fintype I] [DecidableEq I] in
lemma lift_compound (A : Matrix J J ℂ) (B : Matrix J I ℂ) :
    lift C A * compound C B = compound C (A * B) := by
  rw [lift,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,left_anti,sub_self,zero_add,
    compound_mul]

omit [Fintype J] [DecidableEq J] in
lemma compound_lift (A : Matrix J I ℂ) (B : Matrix I I ℂ) :
    compound C A * lift C B = compound C (A * B) := by
  rw [lift,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,right_anti,sub_self,zero_add,
    compound_mul]

lemma gate_compound {A : Matrix J I ℂ} (hA : Aᴴ * A = 1)
    (x : Matrix I Unit ℂ) (b : Bool) :
    gate C (A * x) b * compound C A = compound C A * gate C x b := by
  cases b <;> simp only [gate,Bool.false_eq_true,↓reduceIte,yes,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    lift_compound,compound_lift,reflect_intertwine hA]

end Wedge
end P11