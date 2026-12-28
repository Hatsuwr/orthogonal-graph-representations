module

public import P11.Exterior

@[expose] public section

/-! Finite sums with repetitions. Ordered words are represented by lists. -/
noncomputable section
open Matrix Finset
namespace P11.Phase
variable {T U : Type} {M : Type} [AddCommMonoid M]

def accum (l : List T) (f : T → M) := (l.map f).sum

@[simp] lemma accum_nil (f : T → M) : accum [] f = 0 := rfl
@[simp] lemma accum_cons (x : T) (l : List T) (f : T → M) :
    accum (x::l) f = f x + accum l f := rfl

lemma accum_add (l : List T) (f g : T → M) :
    accum l (fun i => f i + g i) = accum l f + accum l g := by
  induction l with
  | nil => simp
  | cons x l ih => rw [accum_cons,accum_cons,accum_cons,ih]; ac_rfl

lemma accum_congr {l : List T} (f g : T → M) (h : ∀ i ∈ l, f i = g i) :
    accum l f = accum l g := congrArg List.sum (List.map_congr_left h)

@[simp] lemma accum_zero (l : List T) : accum l (fun _ => (0:M)) = 0 := by
  induction l <;> simp_all

lemma accum_swap (l : List T) (s : List U) (f : T → U → M) :
    accum l (fun i => accum s (f i)) = accum s (fun j => accum l (fun i => f i j)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [accum_cons]
    rw [ih,accum_add]

lemma accum_mul (l : List T) (a : ℝ) (f : T → ℝ) :
    accum l (fun i => a * f i) = a * accum l f := by
  induction l <;> simp_all [mul_add]

lemma accum_sub (l : List T) (f g : T → ℝ) :
    accum l (fun i => f i - g i) = accum l f - accum l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [accum_cons,ih]; ring

lemma accum_append (l s : List T) (f : T → M) :
    accum (l++s) f = accum l f + accum s f := by simp [accum]

lemma accum_map (l : List T) (g : T → U) (f : U → M) :
    accum (l.map g) f = accum l (fun i => f (g i)) := by simp [accum,Function.comp_def]

variable {I : Type} [Fintype I]
abbrev Vec (I : Type) := I → ℂ
def ip (x y : Vec I) := (star x ⬝ᵥ y).re

lemma ip_self (u : Vec I) : ip u u = energy u := by rw [ip,← energy_dot,Complex.ofReal_re]

@[simp] lemma ip_zero_l (u : Vec I) : ip 0 u = 0 := by simp [ip]
@[simp] lemma ip_zero_r (u : Vec I) : ip u 0 = 0 := by simp [ip]
lemma ip_add_l (x y z : Vec I) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,add_dotProduct]
lemma ip_add_r (x y z : Vec I) : ip x (y+z) = ip x y + ip x z := by
  simp [ip,dotProduct_add]
lemma ip_sym (x y : Vec I) : ip x y = ip y x := by
  unfold ip
  rw [star_dotProduct x y]
  rfl

lemma ip_accum_l (l : List T) (x : T → Vec I) (u : Vec I) :
    ip (accum l x) u = accum l (fun i => ip (x i) u) := by
  induction l <;> simp_all [ip_add_l]
lemma ip_accum_r (l : List T) (x : T → Vec I) (u : Vec I) :
    ip u (accum l x) = accum l (fun i => ip u (x i)) := by
  induction l <;> simp_all [ip_add_r]

def twiceSum (l : List T) (f : T → T → ℝ) := accum l fun i => accum l (f i)

lemma twice_add (l : List T) (f g : T → T → ℝ) :
    twiceSum l (fun i j => f i j + g i j) = twiceSum l f + twiceSum l g := by
  simp only [twiceSum,accum_add]

lemma twice_sub (l : List T) (f g : T → T → ℝ) :
    twiceSum l (fun i j => f i j - g i j) = twiceSum l f - twiceSum l g := by
  simp only [twiceSum,accum_sub]

lemma twice_mul (l : List T) (a : ℝ) (f : T → T → ℝ) :
    twiceSum l (fun i j => a * f i j) = a * twiceSum l f := by
  simp only [twiceSum,accum_mul]

lemma twice_congr {l : List T} (f g : T → T → ℝ)
    (h : ∀ i ∈ l, ∀ j ∈ l, f i j = g i j) : twiceSum l f = twiceSum l g :=
  accum_congr _ _ (fun i hi => accum_congr _ _ (h i hi))

lemma twice_ip (l : List T) (x : T → Vec I) :
    twiceSum l (fun i j => ip (x i) (x j)) = energy (accum l x) := by
  rw [← ip_self,ip_accum_l]
  simp only [ip_accum_r,twiceSum]

end P11.Phase
