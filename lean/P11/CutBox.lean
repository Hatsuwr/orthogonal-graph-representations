module

public import P11.CutPack
public import P11.Compact

@[expose] public section

/-! Exact fractional and integral optima from the same five clique covers. -/
noncomputable section
open Finset Function
namespace P11.Decorated
open Cut Phase Wedge
variable {r : ℕ}

abbrev Box (r : ℕ) := FeasibleBox (Fin (2+r)) (edge r)

lemma pair_clique {L : List (V r)} (h : L.Pairwise (edge r)) :
    Clique (edge r) L.toFinset := by
  intro a ha b hb hn
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb)
  rcases lt_trichotomy i j with hi|hi|hi
  · exact List.pairwise_iff_get.mp h _ _ hi
  · exact (hn (congrArg L.get hi)).elim
  · exact (symm _ _).mpr (List.pairwise_iff_get.mp h _ _ hi)

lemma tip_le (p : V r → ℝ) (hp : ∀ i, p i ≤ 1) (j : J) :
    accum (tips r j) p ≤ r + 1 := by
  have h := sum_le_sum (s := univ) (fun (t : Fin r) _ => hp (ear j t))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [tips_sum]
  linarith only [h,hp (.inl (tip j))]

lemma box_term {p : V r → ℝ} (hp : Box r p) (j : J) :
    term p j ≤ ((2+r:ℕ):ℝ) - 1/2 := by
  have h := (packed r j).1
  have hn : (tips r j ++ [Sum.inl (left j),Sum.inl (right j)]).Nodup :=
    h.imp (fun {x y} (e : edge r x y) (he : x = y) => (perfect r).no_loop x (he.symm ▸ e))
  have hs := hp.2 _ (pair_clique h)
  rw [List.sum_toFinset _ hn,Fintype.card_fin] at hs
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,add_zero] at hs
  unfold term
  have ht := tip_le p (fun i => (hp.1 i).2) j
  unfold accum at ht ⊢
  push_cast at hs ⊢
  linarith only [ht, hs]

theorem box_upper {p : V r → ℝ} (hp : Box r p) :
    ∑ i, p i ≤ 5*((2+r:ℕ):ℝ) - 5/2 := by
  rw [total]
  refine (sum_le_sum (fun j _ => box_term hp j)).trans_eq ?_
  simp only [J,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma left_bound {A : Finset (V r)} (h : Clique (edge r) A) :
    Clique Ten.E A.toLeft ∧ A.toRight.card ≤ r := by
  constructor
  · intro i hi j hj hn
    exact h _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj) (fun e => hn (Sum.inl.inj e))
  · have hf : Set.InjOn Prod.snd (A.toRight : Set (J × Fin r)) := by
      rintro ⟨j,t⟩ h₁ ⟨l,u⟩ h₂ he
      by_contra hn
      have he' := h _ (mem_toRight.mp h₁) _ (mem_toRight.mp h₂) (fun e => hn (Sum.inr.inj e))
      exact he'.2 he
    rw [←card_image_iff.mpr hf]
    simpa using card_le_univ (A.toRight.image Prod.snd)

def frac (r : ℕ) : V r → ℝ := Sum.elim
    (fun i => 1/2 + if privateTip i then 1/2 else 0) (fun _ => 1)

theorem attained (r : ℕ) : Box r (frac r) ∧
    ∑ i, frac r i = 5*((2+r:ℕ):ℝ) - 5/2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (i|i)
    · by_cases h : privateTip i <;> norm_num [frac,h]
    · norm_num [frac]
  · intro A hA
    obtain ⟨hl,hr⟩ := left_bound hA
    have ht := Ten.clique_number.1 _ hl
    have hs : (A.toLeft.filter privateTip).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi,hpi⟩ := mem_filter.mp hi
      obtain ⟨hj,hpj⟩ := mem_filter.mp hj
      by_contra hn
      exact nonadjacent i j hpi hpj (hl i hi j hj hn)
    conv_lhs => rw [←split_set A]
    simp only [Fintype.card_fin,sum_disjSum,frac,Sum.elim_inl,Sum.elim_inr,
      sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    push_cast
    linarith only [show (A.toLeft.card:ℝ) ≤ 3 by exact_mod_cast ht,
      show ((A.toLeft.filter privateTip).card:ℝ) ≤ 1 by exact_mod_cast hs,
      show (A.toRight.card:ℝ) ≤ r by exact_mod_cast hr]
  · norm_num [frac,Fintype.sum_sum_type,J,U,Ten.V,Fin.sum_univ_succ,privateTip]
    ring

#print axioms box_upper
#print axioms attained
end P11.Decorated
