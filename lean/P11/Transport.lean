module

public import P11.Hall
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
A supported Birkhoff decomposition in a form convenient for an arbitrary
pair of finite types. This is the classical repeated minimum-weight
subtraction proof, with finite Hall's theorem providing each permutation.
-/
noncomputable section
open Finset
namespace P11.Transport
variable {X Y : Type} [Fintype X] [Fintype Y]

structure DS (f : X → Y → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ f x y
  rows : ∀ x, ∑ y, f x y = 1
  cols : ∀ y, ∑ x, f x y = 1

variable {f : X → Y → ℝ}

lemma DS.card (hf : DS f) : Fintype.card X = Fintype.card Y := by
  have h : (∑ _ : X, (1:ℝ)) = ∑ _ : Y, (1:ℝ) := by
    calc
      _ = ∑ x, ∑ y, f x y := by simp only [hf.rows]
      _ = ∑ y, ∑ x, f x y := sum_comm
      _ = _ := by simp only [hf.cols]
  simpa using h

lemma DS.le (hf : DS f) (x : X) (y : Y) : f x y ≤ 1 := by
  rw [← hf.rows x]
  exact single_le_sum (fun j _ => hf.nn x j) (mem_univ y)

theorem DS.matching (hf : DS f) : ∃ e : X ≃ Y, ∀ x, 0 < f x (e x) := by
  classical
  let t := fun x => univ.filter (fun y => 0 < f x y)
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    have he (x : X) (hx : x ∈ s) : ∑ y ∈ s.biUnion t, f x y = 1 := by
      rw [← hf.rows x]
      refine sum_subset (subset_univ _) ?_
      intro y _ hy
      exact le_antisymm (le_of_not_gt (fun h =>
        hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩))) (hf.nn _ _)
    have ha : (s.card : ℝ) ≤ (s.biUnion t).card := by
      calc
        _ = ∑ x ∈ s, (1:ℝ) := by simp
        _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, f x y := sum_congr rfl (fun x hx => (he x hx).symm)
        _ = ∑ y ∈ s.biUnion t, ∑ x ∈ s, f x y := sum_comm
        _ ≤ ∑ y ∈ s.biUnion t, ∑ x, f x y :=
          sum_le_sum (fun y _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun x _ _ => hf.nn x y))
        _ = _ := by simp [hf.cols]
    exact_mod_cast ha
  obtain ⟨e,hi,he⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have hb : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hi,hf.card⟩
  exact ⟨Equiv.ofBijective e hb,fun x => (mem_filter.mp (he x)).2⟩

open scoped Classical in
def matchM (e : X ≃ Y) (x : X) (y : Y) : ℝ := if e x = y then 1 else 0

theorem ds_match (e : X ≃ Y) : DS (matchM e) := by
  classical
  constructor
  · intro x y; unfold matchM; split <;> simp
  · intro x; simp [matchM]
  · intro y; simp [matchM,← Equiv.eq_symm_apply]

def rem (f : X → Y → ℝ) (e : X ≃ Y) (a : ℝ) (x : X) (y : Y) : ℝ :=
  (f x y - a * matchM e x y)/(1-a)

theorem DS.peel {e : X ≃ Y} {a : ℝ} (hf : DS f) (ha : a < 1)
    (hm : ∀ x, a ≤ f x (e x)) : DS (rem f e a) := by
  classical
  constructor
  · intro x y
    refine div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ha.le)
    by_cases h : e x = y
    · subst y; simpa [matchM] using hm x
    · simpa [matchM,h] using hf.nn x y
  · intro x
    simp only [rem,← sum_div,sum_sub_distrib,← mul_sum,hf.rows,(ds_match e).rows,
      mul_one,div_self (sub_pos.mpr ha).ne']
  · intro y
    simp only [rem,← sum_div,sum_sub_distrib,← mul_sum,hf.cols,(ds_match e).cols,
      mul_one,div_self (sub_pos.mpr ha).ne']

theorem DS.eq_match {e : X ≃ Y} (hf : DS f)
    (hm : ∀ x, 1 ≤ f x (e x)) : f = matchM e := by
  classical
  funext x y
  by_cases h : e x = y
  · subst y; simp [matchM,le_antisymm (hf.le _ _) (hm x)]
  have h2 : ∑ j ∈ ({e x,y} : Finset Y), f x j ≤ 1 := by
    rw [← hf.rows x]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hf.nn x j)
  rw [sum_pair h] at h2
  rw [matchM,ite_eq_right h]
  exact le_antisymm (by linarith [hm x]) (hf.nn _ _)


open scoped Classical in
def support (f : X → Y → ℝ) := univ.filter (fun z : X × Y => 0 < f z.1 z.2)

lemma strict_peel {e : X ≃ Y} (hf : DS f) (hm : ∀ x, 0 < f x (e x)) (i : X) :
    (support (rem f e (f i (e i)))).card < (support f).card := by
  classical
  refine card_lt_card ⟨?_,?_⟩
  · rintro ⟨x,y⟩ h
    simp only [support,mem_filter,mem_univ,true_and] at h ⊢
    by_contra he
    have hz := le_antisymm (le_of_not_gt he) (hf.nn x y)
    have hne : e x ≠ y := by rintro rfl; exact not_lt_of_ge hz.le (hm x)
    unfold rem at h
    simp [hz,matchM,hne] at h
  · intro hs
    have hmem : (i,e i) ∈ support f := by simp [support,hm]
    have he := hs hmem
    simp [support,rem,matchM] at he

/-- A convex predicate true of all supported permutations is true of the
original matrix. This includes rectangularly indexed doubly stochastic data. -/
theorem DS.convex_test (hf : DS f) (C : Set (X → Y → ℝ)) (hc : Convex ℝ C)
    (hp : ∀ e : X ≃ Y, (∀ x, 0 < f x (e x)) → matchM e ∈ C) : f ∈ C := by
  classical
  induction f using WellFounded.induction (measure (fun g : X → Y → ℝ =>
    (support g).card)).wf with
  | h f ih =>
    obtain ⟨e,he⟩ := hf.matching
    by_cases h : ∀ x, 1 ≤ f x (e x)
    · exact (hf.eq_match h).symm ▸ hp e he
    push Not at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => f j (e j)) ⟨x,mem_univ _⟩
    let a := f i (e i)
    have ha : a < 1 := (hi x (mem_univ _)).trans_lt hx
    have hn : 0 < a := he i
    have hr := hf.peel ha (fun j => hi j (mem_univ _))
    have hr' : rem f e a ∈ C := by
      apply ih (rem f e a) (strict_peel hf he i) hr
      intro σ hσ
      apply hp
      intro j
      have hg := hσ j
      rw [rem,lt_div_iff₀ (sub_pos.mpr ha),zero_mul] at hg
      exact lt_of_le_of_lt (mul_nonneg hn.le ((ds_match e).nn _ _)) (sub_pos.mp hg)
    have hdecomp : a • matchM e + (1-a) • rem f e a = f := by
      funext i j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,rem]
      rw [mul_div_cancel₀ _ (sub_pos.mpr ha).ne']
      ring
    rw [← hdecomp]
    exact hc (hp e he) hr' hn.le (sub_nonneg.mpr ha.le) (by ring)

#print axioms DS.convex_test
end P11.Transport
