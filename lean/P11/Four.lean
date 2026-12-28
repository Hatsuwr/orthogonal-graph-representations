module

public import P11.Colors

@[expose] public section
/-!
# The four contexts, an integer Bell inequality, and sharp extremal laws

A pick is a pair of membership bits. No local cardinality condition is
assumed on the global subset. In particular the invalid outcomes count.
-/
open Finset
noncomputable section
namespace P11.Four

abbrev Setting := Bool × Bool
abbrev Pick := Bool × Bool
abbrev Pair := Pick × Pick
abbrev Plan := (Bool → Pick) × (Bool → Pick)

def restrict (p : Plan) (c : Setting) : Pair := (p.1 c.1,p.2 c.2)

def size (x : Pick) := x.1.toNat + x.2.toNat
def active (u : Pair) := size u.1 = 1 ∧ size u.2 = 1
instance (u : Pair) : Decidable (active u) := by unfold active; infer_instance

def parity (c : Setting) (u : Pair) : Bool :=
  (u.1.1 == u.2.1) == (c.1 && c.2)

/-- The integer score is four times the payoff. -/
def score (c : Setting) (u : Pair) : ℤ :=
  if active u then (if parity c u then 1 else -3)
    else if size u.1 + size u.2 = 2 then 0 else -1

def pay (c : Setting) (u : Pair) := (score c u : ℝ)/4

def target (q : ℝ) (c : Setting) (u : Pair) : ℝ :=
  if active u then (if parity c u then (1+q)/8 else (1-q)/8)
    else if size u.1 + size u.2 = 2 then 1/4 else 0

def eta : ℝ := Real.sqrt 2 / 2
def delta : ℝ := (Real.sqrt 2 - 1)/8

def tv {X : Type} [Fintype X] (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|)/2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem deterministic :
    ∀ a b c d : Pick,
      score (false,false) (a,c) + score (false,true) (a,d) +
        score (true,false) (b,c) + score (true,true) (b,d) ≤ 0 := by
  decide +kernel

lemma payment_bound (p : Plan) : ∑ c, pay c (restrict p c) ≤ 0 := by
  have h := deterministic (p.1 false) (p.1 true) (p.2 false) (p.2 true)
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pay, restrict]
  linarith

lemma pay_range (c : Setting) (u : Pair) : |pay c u + 1/4| ≤ 1/2 := by
  unfold pay score
  split_ifs <;> norm_num

lemma target_mass (q : ℝ) (c : Setting) : ∑ u, target q c u = 1 := by
  obtain ⟨x,y⟩ := c
  cases x <;> cases y <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,target,active,size,parity] <;> ring

lemma target_pay (q : ℝ) (c : Setting) :
    ∑ u, target q c u * pay c u = (2*q-1)/8 := by
  obtain ⟨x,y⟩ := c
  cases x <;> cases y <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,target,active,size,parity,pay,score] <;> ring

lemma target_gap (q t : ℝ) (c : Setting) :
    tv (target q c) (target t c) = |q-t|/4 := by
  have hi : |(1+q)/8 - (1+t)/8| = |q-t|/8 := by
    rw [←sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  have hj : |(1-q)/8 - (1-t)/8| = |q-t|/8 := by
    rw [←sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm q t,
      abs_of_pos (by norm_num : (0:ℝ)<8)]
  obtain ⟨x,y⟩ := c
  cases x <;> cases y <;>
    simp [tv,Fintype.sum_prod_type,target,active,size,parity,hi,hj] <;> ring

lemma eta_gt_half : 1/2 < eta := by
  unfold eta
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  nlinarith [Real.sqrt_nonneg 2]

lemma delta_pos : 0 < delta := by
  have h := eta_gt_half
  unfold eta at h
  unfold delta
  linarith

lemma benchmark (c : Setting) : tv (target eta c) (target (1/2) c) = delta := by
  rw [target_gap, abs_of_pos (sub_pos.mpr eta_gt_half)]
  unfold eta delta
  ring

end P11.Four