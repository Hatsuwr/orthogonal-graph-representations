module

public import P11.Sample

@[expose] public section
/-!
# Weighted Hall coupling over the reals

Take a maximum partial coupling. Let S be the rows with slack in *some*
maximum solution. An average argument and a transfer along two incident
edges show that all neighbors of S are full and receive flow solely from S.
This makes the weighted Hall cut contradict any strict deficit.
-/

open Finset
noncomputable section
namespace P11

variable {X Y : Type} [Fintype X] [Fintype Y]

def row (f : X → Y → ℝ) (x : X) := ∑ y, f x y
def col (f : X → Y → ℝ) (y : Y) := ∑ x, f x y
def total (f : X → Y → ℝ) := ∑ x, row f x

structure Coupling (E : X → Y → Prop) (p : X → ℝ) (q : Y → ℝ)
    (f : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ f x y
  support : ∀ x y, ¬ E x y → f x y = 0
  rows : ∀ x, row f x = p x
  cols : ∀ y, col f y = q y

namespace Hall
def Feasible (E : X → Y → Prop) (p : X → ℝ) (q : Y → ℝ)
    (f : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ f x y) ∧
  (∀ x y, ¬ E x y → f x y = 0) ∧
  (∀ x, row f x ≤ p x) ∧ ∀ y, col f y ≤ q y

variable {E : X → Y → Prop} {p : X → ℝ} {q : Y → ℝ} {f g : X → Y → ℝ}

lemma closed_feasible (E : X → Y → Prop) (p : X → ℝ) (q : Y → ℝ) :
    IsClosed {f | Feasible E p q f} := by
  unfold Feasible
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_) ?_
  · exact isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun _ => ?_) ?_
  · exact isClosed_eq ((continuous_apply y).comp (continuous_apply x)) continuous_const
  refine IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun y => ?_)
  · apply isClosed_le _ continuous_const
    unfold row
    fun_prop
  · apply isClosed_le _ continuous_const
    unfold col
    fun_prop

lemma compact_feasible (E : X → Y → Prop) (p : X → ℝ) (q : Y → ℝ) :
    IsCompact {f | Feasible E p q f} := by
  have h : {f | Feasible E p q f} ⊆ Set.Icc 0 (fun x _ => p x : X → Y → ℝ) := by
    intro f hf
    refine ⟨hf.1, fun x y => ?_⟩
    exact (Finset.single_le_sum (f := f x) (fun y _ => hf.1 x y)
      (Finset.mem_univ y)).trans (hf.2.2.1 x)
  exact isCompact_Icc.of_isClosed_subset (closed_feasible E p q) h

lemma average (hf : Feasible E p q f) (hg : Feasible E p q g) :
    Feasible E p q (fun x y => (f x y + g x y)/2) := by
  refine ⟨fun x y => by have := hf.1 x y; have := hg.1 x y; linarith, ?_, ?_, ?_⟩
  · intro x y h
    simp [hf.2.1 x y h, hg.2.1 x y h]
  · intro x
    simp only [row, ← sum_div, sum_add_distrib]
    change (row f x + row g x) / 2 ≤ _
    linarith [hf.2.2.1 x,hg.2.2.1 x]
  · intro y
    simp only [col, ← sum_div, sum_add_distrib]
    change (col f y + col g y) / 2 ≤ _
    linarith [hf.2.2.2 y,hg.2.2.2 y]

variable [DecidableEq X] [DecidableEq Y]
def addAt (f : X → Y → ℝ) (x : X) (y : Y) (a : ℝ) (u : X) (v : Y) :=
  f u v + if u=x ∧ v=y then a else 0

omit [Fintype X] in
lemma row_addAt (x u : X) (y : Y) (a : ℝ) :
    row (addAt f x y a) u = row f u + if u=x then a else 0 := by
  by_cases h : u=x <;> simp [addAt,row,h,sum_add_distrib]

omit [Fintype Y] in
lemma col_addAt (x : X) (y v : Y) (a : ℝ) :
    col (addAt f x y a) v = col f v + if v=y then a else 0 := by
  by_cases h : v=y <;> simp [addAt,col,h,sum_add_distrib]

lemma total_addAt (x : X) (y : Y) (a : ℝ) :
    total (addAt f x y a) = total f + a := by
  simp [total,row_addAt,sum_add_distrib]

omit [Fintype X] [Fintype Y] in
lemma support_addAt (hs : ∀ x y, ¬ E x y → f x y = 0) {x : X} {y : Y}
    (hE : E x y) (a : ℝ) :
    ∀ u v, ¬ E u v → addAt f x y a u v = 0 := by
  intro u v h
  have hn : ¬(u=x ∧ v=y) := by rintro ⟨rfl,rfl⟩; contradiction
  simp [addAt, hs u v h, hn]

structure Maximum (E : X → Y → Prop) (p : X → ℝ) (q : Y → ℝ)
    (f : X → Y → ℝ) : Prop where
  ok : Feasible E p q f
  best : ∀ g, Feasible E p q g → total g ≤ total f

omit [DecidableEq X] [DecidableEq Y] in
lemma maximum_exists (E : X → Y → Prop) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) :
    ∃ f, Maximum E p q f := by
  have hzero : Feasible E p q 0 := by
    simp [Feasible,row,col,hp,hq]
  have hcont : Continuous (total (X:=X) (Y:=Y)) := by
    unfold total row
    fun_prop
  obtain ⟨f,hf,hmax⟩ := (compact_feasible E p q).exists_isMaxOn
    ⟨0,hzero⟩ hcont.continuousOn
  exact ⟨f, hf, fun _ hx => hmax hx⟩

omit [DecidableEq X] [DecidableEq Y] in
lemma Maximum.average (hf : Maximum E p q f) (hg : Maximum E p q g) :
    Maximum E p q (fun x y => (f x y + g x y)/2) := by
  refine ⟨Hall.average hf.ok hg.ok, ?_⟩
  intro t ht
  have h1 := hf.best t ht
  have h2 := hg.best t ht
  simp only [total, row, ← sum_div, sum_add_distrib]
  unfold total row at h1 h2
  linarith

lemma Maximum.full (hf : Maximum E p q f) {x : X} {y : Y}
    (hs : row f x < p x) (hE : E x y) : col f y = q y := by
  refine le_antisymm (hf.ok.2.2.2 y) ?_
  by_contra! hlt
  let a := min (p x - row f x) (q y - col f y)
  have ha : 0 < a := lt_min (sub_pos.mpr hs) (sub_pos.mpr hlt)
  have hfeas : Feasible E p q (addAt f x y a) := by
    refine ⟨?_,support_addAt hf.ok.2.1 hE a,?_,?_⟩
    · intro i j
      unfold addAt
      exact add_nonneg (hf.ok.1 i j) (by split <;> linarith)
    · intro i
      rw [row_addAt]
      split
      · subst i; rw [add_comm]; exact le_sub_iff_add_le.mp (min_le_left _ _)
      · rw [add_zero]; exact hf.ok.2.2.1 _
    · intro j
      rw [col_addAt]
      split
      · subst j; rw [add_comm]; exact le_sub_iff_add_le.mp (min_le_right _ _)
      · rw [add_zero]; exact hf.ok.2.2.2 _
  have hl := hf.best _ hfeas
  rw [total_addAt] at hl
  linarith

lemma Maximum.transfer (hf : Maximum E p q f) {x u : X} {y : Y}
    (hs : row f x < p x) (hE : E x y) (hpos : 0 < f u y) :
    ∃ g, Maximum E p q g ∧ row g u < p u := by
  by_cases heq : u=x
  · exact ⟨f,hf,heq.symm ▸ hs⟩
  have hu : E u y := by
    by_contra h
    exact hpos.ne' (hf.ok.2.1 _ _ h)
  let a := min (p x - row f x) (f u y)
  have ha : 0 < a := lt_min (sub_pos.mpr hs) hpos
  have ha' : a ≤ p x - row f x := min_le_left _ _
  have ha'' : a ≤ f u y := min_le_right _ _
  let g := addAt (addAt f u y (-a)) x y a
  have hfeas : Feasible E p q g := by
    refine ⟨?_,support_addAt (support_addAt hf.ok.2.1 hu _) hE _,?_,?_⟩
    · intro i j
      unfold g addAt
      apply add_nonneg _ (by split <;> linarith)
      split
      · next h => rcases h with ⟨rfl,rfl⟩; linarith
      · exact add_nonneg (hf.ok.1 i j) le_rfl
    · intro i
      unfold g
      rw [row_addAt,row_addAt]
      have hi := hf.ok.2.2.1 i
      by_cases hx : i=x
      · subst i; simp [Ne.symm heq]; linarith
      · rw [ite_eq_right hx]; split <;> linarith
    · intro j
      unfold g
      rw [col_addAt,col_addAt]
      split <;> linarith [hf.ok.2.2.2 j]
  refine ⟨g,⟨hfeas,?_⟩,?_⟩
  · intro t ht
    unfold g
    rw [total_addAt,total_addAt]
    linarith [hf.best t ht]
  · unfold g
    rw [row_addAt,row_addAt]
    simp [heq]
    linarith [hf.ok.2.2.1 u]

omit [DecidableEq X] [DecidableEq Y] in
lemma Maximum.avg_slack (_hf : Maximum E p q f) (hg : Maximum E p q g)
    {x : X} (h : row f x < p x) :
    row (fun i j => (f i j + g i j)/2) x < p x := by
  simp only [row, ← sum_div, sum_add_distrib]
  change (row f x + row g x) / 2 < _
  linarith [hg.ok.2.2.1 x]

end Hall

/-- Real capacitated Hall theorem, with no rationality or positivity beyond
nonnegative margins. The neighborhood may be replaced by any covering set. -/
theorem couple {E : X → Y → Prop} {p : X → ℝ} {q : Y → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (heq : ∑ x, p x = ∑ y, q y)
    (hcuts : ∀ s : Finset X, ∀ t : Finset Y,
      (∀ x ∈ s, ∀ y, E x y → y ∈ t) → ∑ x ∈ s, p x ≤ ∑ y ∈ t, q y) :
    ∃ f, Coupling E p q f := by
  classical
  obtain ⟨f,hf⟩ := Hall.maximum_exists E hp hq
  let slack x := ∃ g, Hall.Maximum E p q g ∧ row g x < p x
  let s := univ.filter slack
  let t := univ.filter (fun y => ∃ x ∈ s, E x y)
  have hc := hcuts s t (fun x hx y hxy => mem_filter.mpr ⟨mem_univ _,x,hx,hxy⟩)
  have hfull (y : Y) (hy : y ∈ t) : col f y = q y := by
    obtain ⟨x,hx,hE⟩ := (mem_filter.mp hy).2
    obtain ⟨g,hg,hs⟩ := (mem_filter.mp hx).2
    have h := (hg.average hf).full (hg.avg_slack hf hs) hE
    simp only [col,← sum_div,sum_add_distrib] at h
    change (col g y + col f y)/2 = q y at h
    linarith [hg.ok.2.2.2 y,hf.ok.2.2.2 y]
  have hout (y : Y) (hy : y ∈ t) (u : X) (hu : u ∉ s) : f u y = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (hf.ok.1 u y) (Ne.symm hn)
    obtain ⟨x,hx,hE⟩ := (mem_filter.mp hy).2
    obtain ⟨g,hg,hs⟩ := (mem_filter.mp hx).2
    have hm : 0 < (g u y + f u y) / 2 := by linarith [hg.ok.1 u y]
    exact hu (mem_filter.mpr ⟨mem_univ _, (hg.average hf).transfer
      (hg.avg_slack hf hs) hE hm⟩)
  have cost : (∑ y ∈ t, q y) ≤ ∑ x ∈ s, row f x := by
    calc
      _ = ∑ y ∈ t, ∑ x ∈ s, f x y := by
        refine sum_congr rfl fun y hy => ?_
        rw [← hfull y hy, col]
        exact (sum_subset (subset_univ s) (fun u _ hu => hout y hy u hu)).symm
      _ ≤ _ := by
        rw [sum_comm]
        exact sum_le_sum fun x _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun y _ _ => hf.ok.1 x y)
  have hrows (x : X) : row f x = p x := by
    refine le_antisymm (hf.ok.2.2.1 _) ?_
    by_contra! hlt
    have hx : x ∈ s := mem_filter.mpr ⟨mem_univ _, f,hf,hlt⟩
    exact (not_lt.mpr (hc.trans cost)) (sum_lt_sum (fun i _ => hf.ok.2.2.1 i) ⟨x,hx,hlt⟩)
  refine ⟨f,hf.ok.1,hf.ok.2.1,hrows,?_⟩
  intro y
  refine le_antisymm (hf.ok.2.2.2 _) ?_
  by_contra! hlt
  have hsum : (∑ j, col f j) < ∑ j, q j :=
    sum_lt_sum (fun j _ => hf.ok.2.2.2 j) ⟨y,mem_univ _,hlt⟩
  have he : (∑ j, col f j) = ∑ i, row f i := sum_comm
  simp_rw [he,hrows, heq] at hsum
  exact (lt_irrefl _) hsum

end P11
