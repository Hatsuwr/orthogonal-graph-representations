module

public import P11.Real
public import P11.Attain

@[expose] public section

/-! Exact real coordinates for the four-setting example. -/
open Finset Matrix
noncomputable section
namespace P11.Four

/-- Side, setting and output label (the two partners in one basis). -/
abbrev Vertex := Bool × Bool × Bool
abbrev Point := Bool × Bool

def adj (v w : Vertex) : Prop :=
  v.1 ≠ w.1 ∨ (v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2)
instance (v w : Vertex) : Decidable (adj v w) := by unfold adj; infer_instance

def context (c : Setting) (p : Point) : Vertex :=
  (p.1,if p.1 then c.2 else c.1,p.2)

lemma context_inj (c : Setting) : Function.Injective (context c) := by
  intro p q h
  exact Prod.ext (congrArg (fun v : Vertex => v.1) h) (congrArg (fun v : Vertex => v.2.2) h)

lemma context_adj (c : Setting) (p q : Point) (hn : p ≠ q) :
    adj (context c p) (context c q) := by
  by_cases he : p.1=q.1
  · exact Or.inr ⟨by simp [context,he], fun h => hn (Prod.ext he h)⟩
  · exact Or.inl he

lemma eta_sq : eta^2 = 1/2 := by
  unfold eta
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

lemma eta_lt_one : eta < 1 := by nlinarith [eta_sq]

def co : ℝ := Real.sqrt ((1+eta)/2)
def si : ℝ := Real.sqrt ((1-eta)/2)

lemma co_sq : co^2 = (1+eta)/2 :=
  Real.sq_sqrt (by linarith [eta_gt_half])

lemma si_sq : si^2 = (1-eta)/2 :=
  Real.sq_sqrt (by linarith [eta_lt_one])

lemma cosin : co^2 + si^2 = 1 := by rw [co_sq, si_sq];ring

lemma cosin_mul : co * si = eta / 2 := by
  have h : (co * si)^2 = (eta / 2)^2 := by
    rw [mul_pow,co_sq,si_sq,div_pow]
    nlinarith [eta_sq]
  have hn : 0 ≤ co * si := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp : 0 < eta/2 := by linarith [eta_gt_half]
  nlinarith

def base (b t : Bool) : ℝ × ℝ :=
  if b then (co, if t then -si else si)
  else if t then (eta,eta) else (1,0)

def turn (a : ℝ × ℝ) (partner i : Bool) : ℝ :=
  if partner then (if i then a.1 else -a.2) else (if i then a.2 else a.1)

def dir (v : Vertex) : Bool → ℝ := turn (base v.1 v.2.1) v.2.2
def ip (v w : Vertex) := ∑ i, dir v i * dir w i

lemma base_unit (b t : Bool) : (base b t).1^2 + (base b t).2^2 = 1 := by
  cases b <;> cases t <;> simp [base] <;> nlinarith [cosin,eta_sq]

lemma turn_eq (a b : ℝ × ℝ) (k : Bool) :
    (∑ i, turn a k i * turn b k i) = a.1*b.1+a.2*b.2 := by
  cases k <;> simp [turn]
  ring

lemma turn_ne (a b : ℝ × ℝ) {i j : Bool} (h : i ≠ j) :
    (∑ k, turn a i k * turn b j k)^2 = (a.1*b.2-a.2*b.1)^2 := by
  cases i <;> cases j <;> simp_all [turn] <;> ring

lemma ip_self (v : Vertex) : ip v v = 1 := by
  unfold ip dir
  rw [turn_eq, ← sq, ← sq,base_unit]

lemma ip_orth (b t : Bool) {i j : Bool} (h : i ≠ j) :
    ip (b,t,i) (b,t,j) = 0 := by
  have h' := turn_ne (base b t) (base b t) h
  change (ip (b,t,i) (b,t,j))^2 = _ at h'
  rw [mul_comm (base b t).1, sub_self] at h'
  nlinarith

lemma ip_symm (v w : Vertex) : ip v w = ip w v := by
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma base_cross (x y : Bool) :
    ((base false x).1 * (base true y).1 + (base false x).2 * (base true y).2)^2 =
      if x && y then (1-eta)/2 else (1+eta)/2 := by
  cases x <;> cases y <;> simp only [base,Bool.false_eq_true,ite_false,
    ite_true, Bool.false_and,Bool.true_and,one_mul,zero_mul,add_zero,mul_neg,neg_zero]
  · exact co_sq
  · exact co_sq
  · rw [← mul_add,mul_pow,eta_sq,add_sq,co_sq,si_sq]
    linarith [cosin_mul]
  · rw [← mul_neg, ← mul_add,mul_pow,eta_sq,add_sq,co_sq,neg_sq,si_sq]
    linarith [cosin_mul]

lemma cross_sq (x y i j : Bool) :
    ip (false,x,i) (true,y,j) ^ 2 =
      if ((i == j) == (x && y)) then (1-eta)/2 else (1+eta)/2 := by
  by_cases he : i=j
  · subst j
    unfold ip dir
    rw [turn_eq]
    simpa using base_cross x y
  · unfold ip dir
    rw [turn_ne _ _ he]
    let a := base false x
    let b := base true y
    have hz : (a.1*b.2-a.2*b.1)^2 + (a.1*b.1+a.2*b.2)^2 = 1 := by
      rw [show (a.1*b.2-a.2*b.1)^2 + (a.1*b.1+a.2*b.2)^2 =
          (a.1^2 + a.2^2)*(b.1^2 + b.2^2) by ring, base_unit,base_unit, one_mul]
    change (a.1*b.2-a.2*b.1)^2 = _
    have hh : (a.1*b.1+a.2*b.2)^2 = _ := base_cross x y
    rw [hh] at hz
    cases h : x && y <;> simp [h] at hz <;> simp [he] <;> linarith
end P11.Four
