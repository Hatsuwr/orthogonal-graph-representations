module

public import P11.Matching

@[expose] public section

/-! A finite permutation decomposition with arbitrary nonnegative real masses. -/
open Finset Function
noncomputable section
namespace P11
namespace Integral
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℝ}
  {f : X → X → ℝ}

structure EqualMass (k : ℝ) (f : X → X → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  rows : ∀ i, ∑ j, f i j = k
  cols : ∀ j, ∑ i, f i j = k

structure Mix {Ω : Type} [Fintype Ω] (f : X → X → ℝ) (k : ℝ)
    (μ : Ω → ℝ) (σ : Ω → Equiv.Perm X) : Prop where
  nonneg : ∀ o, 0 ≤ μ o
  one : ∑ o, μ o = k
  entry : ∀ i j, ∑ o, (if σ o i = j then μ o else 0) = f i j

def Decomposition (f : X → X → ℝ) (k : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → Equiv.Perm X), Mix f k μ σ

omit [Fintype X] in
lemma Mix.support {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {σ : Ω → Equiv.Perm X}
    (h : Mix f k μ σ) {o : Ω} (ho : 0 < μ o) (i : X) :
    0 < f i (σ o i) := by
  rw [←h.entry]
  have hp (w : Ω) : 0 ≤ (if σ w i = σ o i then μ w else 0) :=
    ite_nonneg (h.nonneg w) le_rfl
  have hh := single_le_sum (f:=fun w => if σ w i = σ o i then μ w else 0)
    (fun w _ => hp w) (mem_univ o)
  exact ho.trans_le (by simpa using hh)

omit [DecidableEq X] in
lemma EqualMass.entry_bound (h : EqualMass k f) (i j : X) : f i j ≤ k :=
  (single_le_sum (f:=f i) (fun _ _ => h.nonneg _ _) (mem_univ j)).trans_eq (h.rows i)

lemma EqualMass.permutation (h : EqualMass k f) (hk : 0 < k) :
    ∃ g : Equiv.Perm X, ∀ i, 0 < f i (g i) := by
  apply perfect_matching (E:=fun x y => 0 < f x y)
  intro S _ T _ ht
  have le : (S.card : ℝ) * k ≤ T.card * k := calc
    _ = ∑ i ∈ S, ∑ j, f i j := by simp [h.rows]
    _ = ∑ i ∈ S, ∑ j ∈ T, f i j := by
      refine sum_congr rfl fun i hi => (sum_subset (subset_univ _) ?_).symm
      intro j _ hj
      exact le_antisymm (le_of_not_gt (fun h => hj (ht i hi j (mem_univ _) h))) (h.nonneg _ _)
    _ = ∑ j ∈ T, ∑ i ∈ S, f i j := sum_comm
    _ ≤ ∑ j ∈ T, ∑ i, f i j := sum_le_sum (fun _ _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => h.nonneg _ _))
    _ = _ := by simp [h.cols]
  exact_mod_cast le_of_mul_le_mul_right le hk

def minus (f : X → X → ℝ) (g : Equiv.Perm X) (a : ℝ) (i j : X) :=
  f i j - if g i = j then a else 0

lemma EqualMass.subtract (h : EqualMass k f) {g : Equiv.Perm X} {a : ℝ}
    (ha : ∀ i, a ≤ f i (g i)) : EqualMass (k-a) (minus f g a) := by
  constructor
  · intro i j
    apply sub_nonneg.mpr
    split
    · next he => exact he ▸ ha i
    · exact h.nonneg _ _
  · intro i
    simp [minus,sum_sub_distrib,h.rows]
  · intro j
    simp [minus,sum_sub_distrib,h.cols,←Equiv.eq_symm_apply]

omit [Fintype X] in
lemma Decomposition.plus {g : Equiv.Perm X} {a : ℝ}
    (h : Decomposition (minus f g a) (k-a)) (ha : 0 ≤ a) :
    Decomposition f k := by
  obtain ⟨Ω,_,μ,σ,h⟩ := h
  let ν : Option Ω → ℝ := fun o => Option.elim o a μ
  let τ : Option Ω → Equiv.Perm X := fun o => Option.elim o g σ
  refine ⟨Option Ω,inferInstance,ν,τ,?_,?_,?_⟩
  · rintro (_|o)
    · exact ha
    · exact h.nonneg o
  · rw [Fintype.sum_option]
    change a + ∑ o, μ o = k
    rw [h.one]
    ring
  · intro i j
    rw [Fintype.sum_option]
    change (if g i = j then a else 0) + ∑ o, (if σ o i = j then μ o else 0) = f i j
    rw [h.entry,minus]
    ring

def supportCells (f : X → X → ℝ) : Finset (X × X) :=
  univ.filter (fun z => 0 < f z.1 z.2)

lemma EqualMass.decompose (h : EqualMass k f) (hk : 0 ≤ k) : Decomposition f k := by
  rcases isEmpty_or_nonempty X with hX|hX
  · refine ⟨Unit,inferInstance,fun _ => k,fun _ => Equiv.refl X,
      fun _ => hk,by simp,?_⟩
    intro i
    exact isEmptyElim i
  generalize he : supportCells f = S
  induction S using Finset.strongInductionOn generalizing k f with
  | _ S ih =>
    rcases hk.eq_or_lt with h0|hp
    · refine ⟨Unit,inferInstance,fun _ => k,fun _ => Equiv.refl X,fun _ => hk,
        by simp,?_⟩
      intro i j
      have hz := le_antisymm ((h.entry_bound i j).trans_eq h0.symm) (h.nonneg i j)
      simp [←h0,hz]
    obtain ⟨g,hg⟩ := h.permutation hp
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => f i (g i)) univ_nonempty
    let a := f i (g i)
    have ha : ∀ x, a ≤ f x (g x) := fun x => hi x (mem_univ x)
    have ha' : 0 < a := hg i
    have hs : supportCells (minus f g a) ⊂ S := by
      rw [←he]
      have sub : supportCells (minus f g a) ⊆ supportCells f := by
        rintro ⟨x,y⟩ hx
        have hh : 0 < f x y - if g x = y then a else 0 := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _, hh.trans_le
          (sub_le_self _ (ite_nonneg ha'.le le_rfl))⟩
      rw [ssubset_iff_of_subset sub]
      exact ⟨(i,g i), mem_filter.mpr ⟨mem_univ _,ha'⟩,by simp [supportCells,minus,a]⟩
    exact (ih _ hs (h.subtract ha) (sub_nonneg.mpr (h.entry_bound _ _)) rfl).plus ha'.le

end Integral
end P11