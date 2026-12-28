module

public import P11.Birkhoff
public import P11.Bounds

@[expose] public section

/-!
# Incomparability graphs via a weighted chain covering

A partial transport on a poset is closed through |C| extra nodes. The
necessary and sufficient Hall cuts reduce directly to antichain bounds.
Adding diagonal slack produces a doubly stochastic matrix. There is no
rational approximation in this argument.
-/
open Finset Function P11.Integral
noncomputable section
namespace P11
namespace Poset

variable {V C : Type} [PartialOrder V] [Fintype V] [Fintype C]
  [DecidableEq V] [DecidableEq C] {p : V → ℝ}

def inco (v w : V) := ¬ (v ≤ w ∨ w ≤ v)

def step : V ⊕ C → V ⊕ C → Prop
  | .inl x, .inl y => x < y
  | _, _ => True

def demand (p : V → ℝ) : V ⊕ C → ℝ
  | .inl x => p x
  | .inr _ => 1

omit [PartialOrder V] [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
lemma demand_nonneg (hp : ∀ v, 0 ≤ p v) : ∀ z : V ⊕ C, 0 ≤ demand p z
  | .inl x => hp x
  | .inr _ => le_rfl.trans zero_le_one

omit [DecidableEq V] [DecidableEq C] in
lemma transport (hp : ∀ v, 0 ≤ p v)
    (hs : ∀ S : Finset V, Clique inco S → ∑ v ∈ S, p v ≤ (Fintype.card C : ℝ)) :
    ∃ f : V ⊕ C → V ⊕ C → ℝ, Coupling step (demand p) (demand p) f := by
  classical
  apply couple (demand_nonneg hp) (demand_nonneg hp) rfl
  intro S T ht
  have mono {A B : Finset (V ⊕ C)} (hab : A ⊆ B) :
      ∑ i ∈ A, demand p i ≤ ∑ i ∈ B, demand p i :=
    sum_le_sum_of_subset_of_nonneg hab (fun _ _ _ => demand_nonneg hp _)
  by_cases hr : ∃ c : C, Sum.inr c ∈ S
  · obtain ⟨c,hc⟩ := hr
    exact mono (fun i _ => ht _ hc _ (by cases i <;> trivial))
  push Not at hr
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi⟩ := hS
    let A := univ.filter (fun v : V => Sum.inl v ∈ S \ T)
    have hl : A.image Sum.inl = S \ T := by
      ext z
      cases z with
      | inl v => simp [A]
      | inr c => simp [hr c]
    have hu : (univ : Finset C).image Sum.inr ⊆ T \ S := by
      intro z hz
      obtain ⟨c,_,rfl⟩ := mem_image.mp hz
      exact mem_sdiff.mpr ⟨ht i hi _ (by cases i <;> trivial), hr c⟩
    have hc : Clique inco A := by
      intro x hx y hy ne
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp (mem_filter.mp hx).2
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp (mem_filter.mp hy).2
      rintro (he|he)
      · exact hy' (ht _ hx _ (he.lt_of_ne ne))
      · exact hx' (ht _ hy _ (he.lt_of_ne ne.symm))
    have hh : ∑ z ∈ S \ T, demand p z ≤ ∑ z ∈ T \ S, demand p z := calc
      _ = ∑ v ∈ A, p v := by rw [←hl,sum_image Sum.inl_injective.injOn]; rfl
      _ ≤ (Fintype.card C : ℝ) := hs _ hc
      _ = ∑ z ∈ (univ : Finset C).image Sum.inr, demand p z := by
        rw [sum_image Sum.inr_injective.injOn];simp [demand]
      _ ≤ _ := mono hu
    have decomp (A B : Finset (V ⊕ C)) :
        ∑ i ∈ A \ B, demand p i + ∑ i ∈ A ∩ B, demand p i = ∑ i ∈ A, demand p i := by
      have hd : Disjoint (A \ B) (A ∩ B) :=
        disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
      have he : A \ B ∪ A ∩ B = A := by ext; simp
      rw [←sum_union hd,he]
    have h1 := decomp S T
    have h2 := decomp T S
    rw [inter_comm T S] at h2
    exact h1.symm.trans_le ((add_le_add_left hh _).trans_eq h2)
  · exact mono (by simp [not_nonempty_iff_eq_empty.mp hS])

def closed (p : V → ℝ) (f : V ⊕ C → V ⊕ C → ℝ) (x y : V ⊕ C) :=
  f x y + if x = y then 1 - demand p x else 0

lemma stochastic {f : V ⊕ C → V ⊕ C → ℝ} (h : Coupling step (demand p) (demand p) f)
    (hle : ∀ v, p v ≤ 1) : EqualMass 1 (closed p f) := by
  have hbox (x : V ⊕ C) : demand p x ≤ 1 := by
    cases x with
    | inl v => exact hle _
    | inr _ => exact le_rfl
  refine ⟨fun i j => add_nonneg (h.nonneg _ _)
    (ite_nonneg (sub_nonneg.mpr (hbox i)) le_rfl),?_,?_⟩
  · intro x
    have he := h.rows x
    unfold row at he
    simp [closed,sum_add_distrib,he]
  · intro y
    have he := h.cols y
    unfold col at he
    simp [closed,sum_add_distrib,he]

omit [Fintype V] [Fintype C] in
lemma supported {f : V ⊕ C → V ⊕ C → ℝ}
    (h : ∀ x y, ¬ step x y → f x y = 0) {x y : V ⊕ C}
    (hp : 0 < closed p f x y) (hne : x ≠ y) : step x y := by
  by_contra hn
  simp [closed,hne,h _ _ hn] at hp

variable {g : Equiv.Perm (V ⊕ C)} {x y : V} {c : C} {m n : ℕ}

/-- A strict path with terminal color node c and length n+1. -/
inductive Path (g : Equiv.Perm (V ⊕ C)) : V → C → ℕ → Prop
  | last {v : V} {c : C} (he : g (.inl v) = .inr c) : Path g v c 0
  | next {v w : V} {c : C} {n : ℕ} (he : g (.inl v) = .inl w)
      (hv : v < w) (ht : Path g w c n) : Path g v c (n+1)

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
lemma Path.endAt (h : Path g x c n) : (g^[n+1]) (.inl x) = .inr c := by
  induction h with
  | last he => exact he
  | next he _ _ ih => rw [iterate_succ_apply,he,ih]

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
lemma Path.unique (h : Path g x c n) (ht : Path g y c n) : x = y :=
  Sum.inl.inj ((g.injective.iterate (n+1)) (h.endAt.trans ht.endAt.symm))

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
lemma Path.le_of_path (h : Path g x c n) (ht : Path g y c m) (hle : m ≤ n) : x ≤ y := by
  induction h with
  | last he =>
    have : m = 0 := by omega
    subst m
    exact le_of_eq ((Path.last he).unique ht)
  | @next v w c n he hw hs ih =>
    rcases hle.eq_or_lt with h'|h'
    · subst m
      exact le_of_eq ((Path.next he hw hs).unique ht)
    · exact hw.le.trans (ih ht (by omega))

omit [Fintype C] [DecidableEq V] [DecidableEq C] in
lemma path_exists (h : ∀ z, g z ≠ z → step z (g z))
    (hne : g (.inl x) ≠ .inl x) : ∃ c n, Path g x c n := by
  classical
  by_contra hn
  let A := univ.filter (fun v : V => g (.inl v) ≠ .inl v ∧ ¬∃ c n, Path g v c n)
  have hA : A.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hne,hn⟩⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_maximal hA
  obtain ⟨hv,hnv⟩ := (mem_filter.mp hv).2
  have he := h _ hv
  cases hq : g (.inl v) with
  | inr c => exact hnv ⟨c,0,Path.last hq⟩
  | inl w =>
    rw [hq] at he
    change v < w at he
    have hne : g (.inl w) ≠ .inl w :=
      fun hh => he.ne (Sum.inl.inj (g.injective (hq.trans hh.symm)))
    have hnw : ¬∃ c n, Path g w c n := by
      rintro ⟨c,n,ht⟩
      exact hnv ⟨c,n+1,Path.next hq he ht⟩
    exact he.not_ge (hm (mem_filter.mpr ⟨mem_univ _,hne,hnw⟩) he.le)

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
lemma color_perm (h : ∀ z, g z ≠ z → step z (g z)) :
    ∃ τ : V → Option C, Proper inco τ ∧
      ∀ v, τ v = none ↔ g (.inl v) = .inl v := by
  classical
  have hall (v : V) : ∃ s : Option C,
      (s = none ↔ g (.inl v) = .inl v) ∧ ∀ a, s = some a → ∃ n, Path g v a n := by
    by_cases he : g (.inl v) = .inl v
    · exact ⟨none,by simp [he]⟩
    obtain ⟨c,n,hp⟩ := path_exists h he
    exact ⟨some c,by simp [he],by rintro a h; cases h; exact ⟨n,hp⟩⟩
  choose τ ht using hall
  refine ⟨τ,?_,fun v => (ht v).1⟩
  intro v w hne a hv hw
  obtain ⟨m,hv'⟩ := (ht v).2 _ hv
  obtain ⟨n,hw'⟩ := (ht w).2 _ hw
  exact hne ((le_total n m).imp (hv'.le_of_path hw') (hw'.le_of_path hv'))

omit [DecidableEq C] [DecidableEq V] in
theorem pack (hp : ∀ v, 0 ≤ p v) (hle : ∀ v, p v ≤ 1)
    (hs : ∀ S : Finset V, Clique inco S → ∑ v ∈ S, p v ≤ (Fintype.card C : ℝ)) :
    Rounded C inco p := by
  classical
  obtain ⟨f,hf⟩ := transport hp hs
  obtain ⟨Ω,_,μ,σ,hm⟩ := (stochastic hf hle).decompose zero_le_one
  have hc (o : Ω) : ∃ τ : V → Option C, 0 < μ o → Proper inco τ ∧
      ∀ v, τ v = none ↔ σ o (.inl v) = .inl v := by
    by_cases ho : 0 < μ o
    · obtain ⟨τ,ht⟩ := color_perm (g:=σ o)
        (fun z hz => supported hf.support (hm.support ho z) hz.symm)
      exact ⟨τ,fun _ => ht⟩
    · exact ⟨fun _ => none,fun h => False.elim (ho h)⟩
  choose τ ht using hc
  refine ⟨Ω,inferInstance,μ,τ,hm.nonneg,hm.one,fun i hi => (ht i hi).1,?_⟩
  intro v
  let z : V ⊕ C := .inl v
  have he (o : Ω) : μ o * select (τ o v) =
      μ o - if σ o z = z then μ o else 0 := by
    rcases (hm.nonneg o).eq_or_lt with ho|ho
    · simp [←ho]
    have h' : (τ o v = none ↔ σ o z = z) := (ht o ho).2 v
    simp only [←h']
    cases τ o v <;> simp [select]
  have h0 : f z z = 0 := hf.support z z (lt_irrefl v)
  simp only [he,sum_sub_distrib,hm.one,hm.entry,closed,h0,ite_true,zero_add]
  change 1 - (1 - p v) = p v
  ring

omit [DecidableEq C] [DecidableEq V] in
theorem pack_iff : Rounded C inco p ↔
    (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧
    ∀ S : Finset V, Clique inco S → ∑ v ∈ S, p v ≤ (Fintype.card C : ℝ) := by
  constructor
  · rintro ⟨Ω,_,μ,σ,h⟩
    exact ⟨h.box,fun _ hc => h.bessel hc⟩
  · exact fun ⟨h,hs⟩ => pack (fun v => (h v).1) (fun v => (h v).2) hs

omit [DecidableEq V] in
theorem rounds : Rounds C (inco (V:=V)) := by
  intro I _ U P hU hP
  exact pack_iff.mpr ⟨hU.box hP,fun _ hc => hU.bessel hP hc⟩

end Poset
end P11