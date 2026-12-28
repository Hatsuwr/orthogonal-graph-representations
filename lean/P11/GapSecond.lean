module

public import P11.GapEleven
public import P11.GapLift
public import P11.GapOut

@[expose] public section

/-!
# A second obstruction using a saturated four-clique

Dot 3's original eleven vertices, with the rational simplification of
the directions. Scaling rows individually clears their denominators.
-/
open Matrix Finset Function
noncomputable section
namespace P11.Gap
open IntegerRay Wedge

def u : V → Row :=
  ![![1,0,0,0], ![3,4,0,0], ![0,0,12,5], ![0,0,12,-5], ![-52,39,25,60],
    ![-52,39,-25,-60], ![0,13,-5,12], ![0,13,5,12], ![-52,39,-25,60],
    ![104,-78,230,45], ![8,-6,10,-15]]

def p : V → ℝ := IntegerRay.value ∘ u

theorem positive : ∀ i, 0 < pair (u i) (u i) := by decide +kernel

theorem zero_pattern : ∀ i j, E i j ↔ pair (u i) (u j) = 0 := by decide +kernel

theorem captured :
    p = ![1/2,1/2,1/2,1/2,81/130,49/130,25/26,25/26,121/130,1733/2210,9/10] := by
  funext i
  fin_cases i <;> norm_num [p,u,IntegerRay.value,Function.comp_apply,num,pair]

theorem saturated : total p = 2 := by
  rw [captured]
  norm_num [total]

theorem eval_both : score (fun i => (weight i : ℝ)) p = 6 + 42/1105 := by
  rw [weight_eval,captured]
  norm_num [base]

theorem eval_red : score (fun i => (weight' i : ℝ)) p = 8 + 42/1105 := by
  have h := eval_both
  rw [weight_eval] at h
  rw [weight'_eval,h,saturated]
  ring

theorem projector (𝕜 : Type) [RCLike 𝕜] :
    p ∈ Wedge.projective (Fin 4) 𝕜 E 2 :=
  IntegerRay.projective 𝕜 positive fun i j => (zero_pattern i j).mp

theorem verified : GapWitness E 2 p weight' 8 (42/1105) := by
  refine ⟨perfect,symm,fun _ => upper,?_,?_,by simpa using eval_red,by norm_num⟩
  · intro _ hd
    exact ⟨winner,winner_bi hd,winner_score.2⟩
  · intro J 𝕜 _ _ _ hd
    exact pad_projective (projector 𝕜) (by simpa using hd)

theorem separated_both :
    (∃ S, BiPaint E 4 2 S ∧ ∑ i ∈ S, weight i = 6) ∧
    (∀ S, Budget E 4 2 S →
      (∑ i ∈ S, (weight i : ℝ)) + 42/1105 ≤ score (fun i => (weight i : ℝ)) p) := by
  refine ⟨⟨winner,winner_bi le_rfl,winner_score.1⟩,?_⟩
  intro S h
  rw [eval_both]
  have hs : (∑ i ∈ S, (weight i : ℝ)) ≤ 6 := by exact_mod_cast upper_both h
  linarith

theorem lifted (r : ℕ) :
    GapWitness (completeJoin E (fun i j : Fin r => i ≠ j)) (2+r)
      (Sum.elim p (fun _ => 1)) (Sum.elim weight' (fun _ => 4)) (8+r*4) (42/1105) := by
  have h := verified.raise (Fin r) 4 (by norm_num [weight',V,Fin.sum_univ_succ])
  rw [Fintype.card_fin] at h
  exact h

end P11.Gap
