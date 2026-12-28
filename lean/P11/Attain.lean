module

public import P11.TV

@[expose] public section

/-!
# The sharp global law

Use two monochromatic sides with mass one quarter each and eight CHSH
strategies of mass one sixteenth each. The exact integer multiplicity
calculation covers every one of the 64 outcome/context pairs.
-/
open Finset
noncomputable section
namespace P11.Four

abbrev Scenario := Bool × Option Setting

def single (x : Bool) : Pick := (x,!x)
def both (x : Bool) : Pick := (x,x)
def pairSign (a : Bool) (lose : Bool) := if lose then a else !a

def strategy (z : Scenario) : Plan :=
  match z.2 with
  | none => (fun _ => both z.1, fun _ => both (!z.1))
  | some d =>
    let a0 := z.1
    let b0 := pairSign a0 (d == (false,false))
    let b1 := pairSign a0 (d == (false,true))
    let a1 := pairSign b0 (d == (true,false))
    (fun i => single (if i then a1 else a0), fun j => single (if j then b1 else b0))

def mult (z : Scenario) : ℕ := if z.2.isSome then 1 else 4

def law (z : Scenario) : ℝ := mult z / (16:ℝ)

def counts (c : Setting) (u : Pair) : ℕ :=
  if active u then (if parity c u then 3 else 1)
    else if size u.1 + size u.2 = 2 then 4 else 0

lemma law_nonneg (z : Scenario) : 0 ≤ law z := by
  unfold law
  positivity

lemma law_one : ∑ z, law z = 1 := by
  norm_num [law,mult,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_option]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem exact_counts :
    ∀ (c : Setting) (u : Pair),
      (∑ z, if restrict (strategy z) c = u then mult z else 0) = counts c u := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_option]
  decide +kernel

lemma law_context (c : Setting) :
    localLaw law strategy c = target (1/2) c := by
  funext u
  have h : ((counts c u : ℝ)/16) = target (1/2) c u := by
    unfold counts target
    split_ifs <;> norm_num
  rw [← h,← exact_counts]
  simp only [localLaw, pm,law,Nat.cast_sum, Nat.cast_ite,Nat.cast_zero,
    Finset.sum_div,ite_div,zero_div]

theorem attain_tv (c : Setting) :
    tv (target eta c) (localLaw law strategy c) = delta := by
  rw [law_context,benchmark]

theorem attain_total : ∑ c, tv (target eta c) (localLaw law strategy c) = 4*delta := by
  simp [attain_tv,Fintype.card_prod,Fintype.card_bool]

end P11.Four
