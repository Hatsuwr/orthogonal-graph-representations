module

public import P11.ChainRanks

@[expose] public section

/-!
# Perfect orderability

An explicit order works on every induced subset. First fit is formulated
by its least unused nonnegative integer at each vertex.
-/
open Finset Function
open scoped Classical
noncomputable section
namespace P11

variable {V : Type} {E : V → V → Prop} {r : V → ℕ} {A : Finset V} {f : V → ℕ}

def earlier (E : V → V → Prop) (r : V → ℕ) (A : Finset V) (v : V) :=
  A.filter fun i => E v i ∧ r i < r v

def FirstFit (E : V → V → Prop) (r : V → ℕ) (A : Finset V) (f : V → ℕ) :=
  ∀ v ∈ A, f v ∉ (earlier E r A v).image f ∧
    ∀ j < f v, j ∈ (earlier E r A v).image f

/-- A certificate that every greedy color on every induced subset is
attained within the optimum palette size. -/
def PerfectOrder (E : V → V → Prop) (r : V → ℕ) :=
  Injective r ∧ ∀ (A : Finset V) (f : V → ℕ), FirstFit E r A f →
    ∀ v ∈ A, ∃ T ⊆ A, Clique E T ∧ f v < T.card

theorem first_fit_exists (E : V → V → Prop) (r : V → ℕ) (A : Finset V) :
    ∃ f, FirstFit E r A f := by
  induction A using Finset.strongInductionOn
  rename_i A ih
  rcases A.eq_empty_or_nonempty with he|hn
  · subst A
    exact ⟨0,by simp [FirstFit]⟩
  obtain ⟨v,hv,hmax⟩ := A.exists_max_image r hn
  obtain ⟨f,hf⟩ := ih _ (erase_ssubset hv)
  let C := (earlier E r (A.erase v) v).image f
  have hex : ∃ n, n ∉ C := by
    refine ⟨C.sup id + 1,?_⟩
    intro hh
    exact (Nat.not_succ_le_self _) (le_sup (f:=id) hh)
  let g i := if i = v then Nat.find hex else f i
  refine ⟨g,?_⟩
  intro i hi
  have hm (j) (hj : j ∈ earlier E r A i) : j ≠ v := by
    rintro rfl
    exact not_lt_of_ge (hmax _ hi) (mem_filter.mp hj).2.2
  have he : earlier E r A i = earlier E r (A.erase v) i := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj',he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hm j hj,hj'⟩,he⟩
    · intro hj
      obtain ⟨hj',he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_of_mem_erase hj',he⟩
  have him : (earlier E r A i).image g = (earlier E r (A.erase v) i).image f :=
    (image_congr (fun j hj => show g j = f j by simp [g,hm j hj])).trans (by rw [he])
  rw [him]
  by_cases h : i = v
  · subst i
    rw [show g v = Nat.find hex by simp [g]]
    exact ⟨Nat.find_spec hex,fun j hj => not_not.mp (Nat.find_min hex hj)⟩
  · rw [show g i = f i by simp [g,h]]
    exact hf i (mem_erase.mpr ⟨h,hi⟩)

lemma FirstFit.proper (h : FirstFit E r A f) (hr : Injective r)
    (hs : ∀ i j, E i j ↔ E j i) (hl : ∀ i, ¬ E i i) :
    ∀ i ∈ A, ∀ j ∈ A, E i j → f i ≠ f j := by
  intro i hi j hj he heq
  rcases lt_trichotomy (r i) (r j) with hlt|he'|hgt
  · exact (h j hj).1 (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(hs _ _).mp he,hlt⟩,heq⟩)
  · exact hl _ (hr he' ▸ he)
  · exact (h i hi).1 (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,he,hgt⟩,heq.symm⟩)

lemma FirstFit.at_simplicial (h : FirstFit E r A f)
    (hs : ∀ i j, E i j ↔ E j i) {v : V} (hv : v ∈ A)
    (hc : Clique E (earlier E r A v)) :
    ∃ T ⊆ A, Clique E T ∧ f v < T.card := by
  let N := earlier E r A v
  have hn : v ∉ N := fun e => (lt_irrefl _) (mem_filter.mp e).2.2
  refine ⟨insert v N,insert_subset_iff.mpr ⟨hv,filter_subset _ _⟩,?_,?_⟩
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|hi
    · have hj' := (mem_insert.mp hj).resolve_left ne.symm
      exact (mem_filter.mp hj').2.1
    · rcases mem_insert.mp hj with rfl|hj
      · exact (hs _ _).mp (mem_filter.mp hi).2.1
      · exact hc i hi j hj ne
  · have he : range (f v) ⊆ N.image f := fun _ hj => (h v hv).2 _ (mem_range.mp hj)
    rw [card_insert_of_notMem hn]
    have hs := (card_le_card he).trans card_image_le
    rw [card_range] at hs
    omega

namespace Chain
variable {L : ℕ}

theorem perfect_order (G : Core L) : PerfectOrder G.adj paintIndex := by
  refine ⟨paintIndex_inj,?_⟩
  intro A f h v hv
  by_cases hs : 0 < height v
  · apply h.at_simplicial G.symmetric hv
    obtain ⟨x,y,hxy,he⟩ := earlier_neighbors G paint_refines hs
    intro i hi j hj ne
    obtain ⟨_,ei,ri⟩ := mem_filter.mp hi
    obtain ⟨_,ej,rj⟩ := mem_filter.mp hj
    rcases he i ei ri with rfl|rfl <;> rcases he j ej rj with he'|he'
    · exact (ne he'.symm).elim
    · exact he'.symm ▸ hxy
    · exact he'.symm ▸ (G.symmetric _ _).mp hxy
    · exact (ne he'.symm).elim
  obtain ⟨j,rfl⟩ := at_core (Nat.eq_zero_of_not_pos hs)
  by_cases hz : f (node j) = 0
  · exact ⟨{node j},singleton_subset_iff.mpr hv,by simp [Clique],by simp [hz]⟩
  obtain ⟨u,hu,hf⟩ := mem_image.mp ((h _ hv).2 (f (node j)-1) (by omega))
  obtain ⟨ha,eu,ru⟩ := mem_filter.mp hu
  obtain ⟨i,rfl⟩ := at_core (Nat.eq_zero_of_le_zero (paint_refines _ _ ru))
  have hi := (core_priority (G:=G) (i:=i) (j:=j) ((G.symmetric _ _).mp eu) ru).1
  have h0 : f (node i) = 0 := by
    by_contra hn
    obtain ⟨w,hw,_⟩ := mem_image.mp ((h _ ha).2 0 (by omega))
    obtain ⟨_,ew,rw⟩ := mem_filter.mp hw
    obtain ⟨k,rfl⟩ := at_core (Nat.eq_zero_of_le_zero (paint_refines _ _ rw))
    have hk := (core_priority (G:=G) (i:=k) (j:=i) ((G.symmetric _ _).mp ew) rw).2
    simp [hi] at hk
  have hne : node i ≠ node j := fun e => ne_of_lt ru (congrArg _ e)
  refine ⟨{node i,node j},insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hv⟩,?_,?_⟩
  · intro x hx y hy hn
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hn rfl).elim
    · exact (G.symmetric _ _).mp eu
    · exact eu
    · exact (hn rfl).elim
  · rw [card_insert_of_notMem (by simpa using hne),card_singleton]
    omega

end Chain
end P11
