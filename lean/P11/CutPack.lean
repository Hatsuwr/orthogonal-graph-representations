module

public import P11.CutGraph

@[expose] public section

/-! Packing all five decorated edges. They partition the tip vertices. -/
noncomputable section
open Finset Function
namespace P11.Decorated
open Cut Phase Wedge
variable {r : ℕ}

def ear (j : J) (t : Fin r) : V r := Sum.inr (j,t)
def tips (r : ℕ) (j : J) : List (V r) :=
  (Sum.inl (tip j)) :: (univ : Finset (Fin r)).toList.map (ear j)

theorem packed (r : ℕ) (j : J) :
    Pack (edge r) (2+r) (tips r j) (.inl (left j)) (.inl (right j)) := by
  obtain ⟨h₁,h₂,h₃⟩ := distinct j
  have hb (i i' : U) (hi : i ∈ bag j) (hi' : i' ∈ bag j) (hn : i ≠ i') :
      edge r (.inl i) (.inl i') := bag_clique j _ hi _ hi' hn
  have hl : left j ∈ bag j := by simp [bag]
  have hr : right j ∈ bag j := by simp [bag]
  have ht : tip j ∈ bag j := by simp [bag]
  constructor
  · rw [List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · unfold tips
      rw [List.pairwise_cons,List.pairwise_map]
      constructor
      · intro a ha
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
        exact ht
      · exact (Finset.nodup_toList _).imp (fun h => ⟨rfl,h⟩)
    · simpa using hb _ _ hl hr h₁
    · intro a ha b hB
      rcases List.mem_cons.mp ha with rfl|ha
      · rcases List.mem_cons.mp hB with rfl|hB
        · exact hb _ _ ht hl h₂.symm
        · rw [List.mem_singleton] at hB
          subst b
          exact hb _ _ ht hr h₃.symm
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
        rcases List.mem_cons.mp hB with rfl|hB
        · exact hl
        · rw [List.mem_singleton] at hB
          subst b
          exact hr
  · simp [tips]
    omega

lemma tips_sum (j : J) (p : V r → ℝ) :
    accum (tips r j) p = p (.inl (tip j)) + ∑ t : Fin r, p (ear j t) := by
  simp [tips,accum,List.map_map,Function.comp_def]

def term (p : V r → ℝ) (j : J) :=
  (p (.inl (left j)) + p (.inl (right j))) / 2 + accum (tips r j) p

lemma total (p : V r → ℝ) : ∑ i, p i = ∑ j, term p j := by
  simp only [term,tips_sum,Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_add_distrib,ear]
  simp [J,U,Ten.V,left,right,tip,Fin.sum_univ_succ]
  ring

lemma total_expand (p : V r → ℝ) :
    ∑ i, p i = p (.inl 1) + p (.inl 2) + p (.inl 0) + p (.inl 3) + p (.inl 7) +
        accum (tips r 0) p + accum (tips r 1) p + accum (tips r 2) p + 
        accum (tips r 3) p + accum (tips r 4) p := by
  rw [total]
  simp [J,U,Ten.V,left,right,term,Fin.sum_univ_succ]
  ring

theorem geom_upper {I 𝕜 : Type} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {p : V r → ℝ} (hp : p ∈ raw I 𝕜 (edge r) (2+r)) :
    ∑ i, p i ≤ 5*((2+r:ℕ):ℝ) - 7/2 + Real.sqrt 2/2 := by
  rw [total_expand]
  exact raw_five hp (packed r 0) (packed r 1) (packed r 2) (packed r 3) (packed r 4)
    (by change Ten.E 1 3; decide +kernel)

#print axioms packed
#print axioms total
#print axioms geom_upper
end P11.Decorated
