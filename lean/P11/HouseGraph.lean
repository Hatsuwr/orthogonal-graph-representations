module

public import P11.HouseFrame

@[expose] public section

/-! Perfect graphs formed by two cliques whose missing cross edges form
a subdivided star with any number of isolated vertices in the complement.
Taking two leaves gives the house joined to a universal clique. -/
noncomputable section
open Finset
namespace P11.House

variable {K L : Type}
abbrev V (K L : Type) := K ⊕ Option L
abbrev axis (i : K) : V K L := .inl i
abbrev tip (l : L) : V K L := .inr (some l)
abbrev anchor : V K L := .inr none

/-- Missing cross edges at an axis f(l) point to the anchor and tip l. -/
def Cross (f : L ↪ K) (i : K) : Option L → Prop
  | none => ¬ ∃ l, f l = i
  | some l => f l ≠ i

def Adj (f : L ↪ K) : V K L → V K L → Prop
  | .inl i, .inl j => i ≠ j
  | .inr x, .inr y => x ≠ y
  | .inl i, .inr x => Cross f i x
  | .inr x, .inl i => Cross f i x

theorem adj_symmetric (f : L ↪ K) : ∀ u v, Adj f u v → Adj f v u := by
  rintro (i | x) (j | y) h
  · exact Ne.symm h
  · exact h
  · exact h
  · exact Ne.symm h

theorem adj_loopless (f : L ↪ K) : ∀ u, ¬ Adj f u u := by
  rintro (i | x) h <;> exact h rfl

/-- Each induced vertex set S contains a clique C onto which S can be
properly colored. Thus the clique number and chromatic number agree on S. -/
def Perfect {W : Type} (G : W → W → Prop) : Prop :=
  ∀ S : Finset W, ∃ C : Finset W, C ⊆ S ∧
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G u v) ∧
    ∃ c : W → W, (∀ u ∈ S, c u ∈ C) ∧
      (∀ u ∈ S, ∀ v ∈ S, G u v → c u ≠ c v)

/-- The clique retains every tip. It drops every axis whose tip is present.
It retains the anchor if no surviving axis is a non-neighbor of the anchor. -/
def Keep (f : L ↪ K) (S : Finset (V K L)) : V K L → Prop
  | .inl i => ∀ l, f l = i → tip l ∉ S
  | .inr none => ¬ ∃ l, axis (f l) ∈ S ∧ tip l ∉ S
  | .inr (some _) => True

theorem kept_cross (f : L ↪ K) (S : Finset (V K L)) (i : K) (x : Option L)
    (hi : axis i ∈ S) (hx : .inr x ∈ S)
    (hki : Keep f S (axis i)) (hkx : Keep f S (.inr x)) : Cross f i x := by
  cases x with
  | none =>
    rintro ⟨l,rfl⟩
    exact hkx ⟨l,hi,hki l rfl⟩
  | some l =>
    intro h
    exact hki l h hx

/-- Possible members of the color class named by the first vertex. -/
def Group (f : L ↪ K) : V K L → V K L → Prop
  | .inl i, u => u = axis i ∨ (u = anchor ∧ ∃ l, f l = i)
  | .inr none, u => u = anchor
  | .inr (some l), u => u = tip l ∨ u = axis (f l)

theorem group_independent (f : L ↪ K) (w u v : V K L)
    (hu : Group f w u) (hv : Group f w v) : ¬ Adj f u v := by
  rcases w with i | _ | l
  · rcases hu with rfl | ⟨rfl,hu⟩ <;> rcases hv with rfl | ⟨rfl,hv⟩
    · exact adj_loopless _ _
    · intro h; exact h hv
    · intro h; exact h hu
    · exact adj_loopless _ _
  · change u = anchor at hu
    change v = anchor at hv
    rw [hu,hv]
    exact adj_loopless _ _
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact adj_loopless _ _
    · intro h; exact h rfl
    · intro h; exact h rfl
    · exact adj_loopless _ _

theorem exists_group (f : L ↪ K) (S : Finset (V K L)) (u : V K L) (hu : u ∈ S) :
    ∃ w ∈ S, Keep f S w ∧ Group f w u := by
  rcases u with i | _ | l
  · by_cases h : ∃ l, f l = i ∧ tip l ∈ S
    · obtain ⟨l,rfl,hl⟩ := h
      exact ⟨tip l,hl,True.intro,Or.inr rfl⟩
    · exact ⟨axis i,hu,fun l he hm => h ⟨l,he,hm⟩,Or.inl rfl⟩
  · by_cases h : ∃ l, axis (f l) ∈ S ∧ tip l ∉ S
    · obtain ⟨l,hl,hx⟩ := h
      refine ⟨axis (f l),hl,?_,Or.inr ⟨rfl,l,rfl⟩⟩
      intro m hm
      rwa [f.injective hm]
    · exact ⟨anchor,hu,h,rfl⟩
  · exact ⟨tip l,hu,True.intro,Or.inl rfl⟩

theorem perfect (f : L ↪ K) : Perfect (Adj f) := by
  classical
  intro S
  let C := S.filter (Keep f S)
  have hclique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Adj f u v := by
    intro u hu v hv hne
    obtain ⟨hu,ku⟩ := mem_filter.mp hu
    obtain ⟨hv,kv⟩ := mem_filter.mp hv
    rcases u with i | x <;> rcases v with j | y
    · exact fun eq => hne (congrArg Sum.inl eq)
    · exact kept_cross f S i y hu hv ku kv
    · exact kept_cross f S j x hv hu kv ku
    · exact fun eq => hne (congrArg Sum.inr eq)
  have hall (u : V K L) : ∃ w, u ∈ S → w ∈ C ∧ Group f w u := by
    by_cases hu : u ∈ S
    · obtain ⟨w,hw,hk,hg⟩ := exists_group f S u hu
      exact ⟨w, fun _ => ⟨mem_filter.mpr ⟨hw,hk⟩,hg⟩⟩
    · exact ⟨u, fun h => False.elim (hu h)⟩
  choose c hc using hall
  refine ⟨C,filter_subset _ _,hclique,c,fun u hu => (hc u hu).1,?_⟩
  intro u hu v hv hE he
  exact group_independent f (c v) u v (he ▸ (hc u hu).2) (hc v hv).2 hE

end P11.House
#print axioms P11.House.perfect
