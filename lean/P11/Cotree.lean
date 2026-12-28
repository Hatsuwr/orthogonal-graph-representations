module

public import P11.Obstruction

@[expose] public section

/-!
# Perfectness certificates

A certificate for an induced subgraph consists of a clique in that subgraph
and a coloring using its vertices as the palette. This equality witness
gives both upper and lower bounds on the chromatic number.
-/
open Finset Function
noncomputable section
namespace P11

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {E : V → V → Prop} {F : W → W → Prop} {S A B T R Q : Finset V}

def Palette (E : V → V → Prop) (T R : Finset V) (f : V → V) :=
  (∀ x ∈ T, f x ∈ R) ∧ ∀ x ∈ T, ∀ y ∈ T, E x y → f x ≠ f y

def Cert (E : V → V → Prop) (T : Finset V) :=
  ∃ (R : Finset V) (f : V → V), R ⊆ T ∧ Clique E R ∧ Palette E T R f

def Perfect (E : V → V → Prop) := ∀ T : Finset V, Cert E T

/-- A binary decomposition into cliques, disjoint unions, and joins. -/
inductive Cotree (E : V → V → Prop) : Finset V → Prop
  | block {S : Finset V} (h : Clique E S)
      (loopless : ∀ x ∈ S, ¬ E x x) : Cotree E S
  | split {A B : Finset V} (a : Cotree E A) (b : Cotree E B) (disjoint : Disjoint A B)
      (empty : ∀ x ∈ A, ∀ y ∈ B, ¬ E x y ∧ ¬ E y x) : Cotree E (A ∪ B)
  | join {A B : Finset V} (a : Cotree E A) (b : Cotree E B) (disjoint : Disjoint A B)
      (full : ∀ x ∈ A, ∀ y ∈ B, E x y ∧ E y x) : Cotree E (A ∪ B)

lemma Palette.recolor {f : V → V} (h : Palette E T R f) (hle : R.card ≤ Q.card) :
    ∃ g, Palette E T Q g := by
  have hcard : Fintype.card R ≤ Fintype.card Q := by simpa using hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g x := if hx : f x ∈ R then (e ⟨f x,hx⟩).val else x
  have he (x : V) (hx : x ∈ T) : g x = (e ⟨f x,h.1 x hx⟩).val := by simp [g,h.1 x hx]
  refine ⟨g,?_,?_⟩
  · intro x hx
    rw [he x hx]
    exact Subtype.property _
  · intro x hx y hy hxy h'
    rw [he x hx,he y hy] at h'
    exact h.2 x hx y hy hxy (congrArg ((↑) : R → V) (e.injective (Subtype.ext h')))

lemma Cert.splitLT (hA : Cert E A) (hB : Cert E B) (hd : Disjoint A B)
    (hempty : ∀ x ∈ A, ∀ y ∈ B, ¬ E x y ∧ ¬ E y x) :
    Cert E (A ∪ B) := by
  obtain ⟨R,f,hR,hc,hf⟩ := hA
  obtain ⟨Q,g,hQ,hq,hg⟩ := hB
  have hcommon : ∃ (D : Finset V) (f' g' : V → V),
      D ⊆ A ∪ B ∧ Clique E D ∧ Palette E A D f' ∧ Palette E B D g' := by
    rcases le_total R.card Q.card with h|h
    · obtain ⟨f',hf'⟩ := hf.recolor h
      exact ⟨Q,f',g,hQ.trans subset_union_right,hq,hf',hg⟩
    · obtain ⟨g',hg'⟩ := hg.recolor h
      exact ⟨R,f,g',hR.trans subset_union_left,hc,hf,hg'⟩
  obtain ⟨D,f',g',hs,hcl,hf',hg'⟩ := hcommon
  let m x := if x ∈ A then f' x else g' x
  have ha x (hx : x ∈ A) : m x = f' x := by simp [m,hx]
  have hb x (hx : x ∈ B) : m x = g' x := by
    have hn : x ∉ A := fun h => disjoint_left.mp hd h hx
    simp [m,hn]
  refine ⟨D,m,hs,hcl,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · rw [ha x h];exact hf'.1 x h
    · rw [hb x h];exact hg'.1 x h
  · intro x hx y hy e
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · rw [ha x i,ha y j];exact hf'.2 x i y j e
    · exact False.elim ((hempty x i y j).1 e)
    · exact False.elim ((hempty y j x i).2 e)
    · rw [hb x i,hb y j];exact hg'.2 x i y j e

lemma Cert.join (hA : Cert E A) (hB : Cert E B) (hd : Disjoint A B)
    (hfull : ∀ x ∈ A, ∀ y ∈ B, E x y ∧ E y x) :
    Cert E (A ∪ B) := by
  obtain ⟨R,f,hR,hc,hf⟩ := hA
  obtain ⟨Q,g,hQ,hq,hg⟩ := hB
  let m x := if x ∈ A then f x else g x
  have ha x (hx : x ∈ A) : m x = f x := by simp [m,hx]
  have hb x (hx : x ∈ B) : m x = g x := by
    have hn : x ∉ A := fun h => disjoint_left.mp hd h hx
    simp [m,hn]
  have hne x (hx : x ∈ A) y (hy : y ∈ B) : m x ≠ m y := by
    rw [ha x hx,hb y hy]
    intro h
    exact disjoint_left.mp hd (hR (hf.1 x hx)) (h.symm ▸ hQ (hg.1 y hy))
  refine ⟨R ∪ Q,m,union_subset (hR.trans subset_union_left)
    (hQ.trans subset_union_right),?_,?_,?_⟩
  · intro x hx y hy ne
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · exact hc x i y j ne
    · exact (hfull x (hR i) y (hQ j)).1
    · exact (hfull y (hR j) x (hQ i)).2
    · exact hq x i y j ne
  · intro x hx
    rcases mem_union.mp hx with h|h
    · rw [ha x h];exact mem_union_left _ (hf.1 x h)
    · rw [hb x h];exact mem_union_right _ (hg.1 x h)
  · intro x hx y hy e
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · rw [ha x i,ha y j];exact hf.2 x i y j e
    · exact hne x i y j
    · exact Ne.symm (hne y j x i)
    · rw [hb x i,hb y j];exact hg.2 x i y j e

lemma Cotree.cert (h : Cotree E S) : ∀ T ⊆ S, Cert E T := by
  induction h with
  | block hc hl =>
    intro T ht
    exact ⟨T,id,Subset.rfl,
      fun x hx y hy => hc _ (ht hx) _ (ht hy),fun _ h => h,
      fun x hx y _ e h => hl _ (ht hx) (show E x x from by change x=y at h; subst y; exact e)⟩
  | @split A B _ _ hd he iha ihb =>
    intro T ht
    have h : T ∩ A ∪ T ∩ B = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
    rw [← h]
    exact Cert.splitLT (iha _ inter_subset_right) (ihb _ inter_subset_right)
      (hd.mono inter_subset_right inter_subset_right)
      (fun x hx y hy => he _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2)
  | @join A B _ _ hd he iha ihb =>
    intro T ht
    have h : T ∩ A ∪ T ∩ B = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
    rw [← h]
    exact Cert.join (iha _ inter_subset_right) (ihb _ inter_subset_right)
      (hd.mono inter_subset_right inter_subset_right)
      (fun x hx y hy => he _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2)

theorem Cotree.perfect [Fintype V] (h : Cotree E univ) : Perfect E :=
  fun T => h.cert T (subset_univ _)


lemma Cotree.image (h : Cotree E S) (e : V → W) (hi : Injective e)
    (he : ∀ x y, F (e x) (e y) ↔ E x y) : Cotree F (S.image e) := by
  have hd (A B : Finset V) (ha : Disjoint A B) : Disjoint (A.image e) (B.image e) := by
    rw [disjoint_left]
    intro z hz hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hy
    exact disjoint_left.mp ha hx (hi eq ▸ hy)
  induction h with
  | block hc hl =>
    constructor
    · intro x hx y hy hne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact (he a b).mpr (hc _ ha _ hb (fun q => hne (congrArg e q)))
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact fun q => hl _ ha ((he _ _).mp q)
  | split _ _ dis emp iha ihb =>
    rw [image_union]
    refine Cotree.split iha ihb (hd _ _ dis) ?_
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he,he]; exact emp _ ha _ hb
  | join _ _ dis full iha ihb =>
    rw [image_union]
    refine Cotree.join iha ihb (hd _ _ dis) ?_
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he,he]; exact full _ ha _ hb

namespace Four

def plane (a : Bool) := univ.filter (fun v : Vertex => v.1 = a)
def setting (a b : Bool) := (plane a).filter (fun v => v.2.1 = b)

lemma setting_block (a b : Bool) : Cotree adj (setting a b) := by
  apply Cotree.block
  · intro x hx y hy hn
    rcases mem_filter.mp hx with ⟨hx,he⟩
    rcases mem_filter.mp hy with ⟨hy,hf⟩
    have hu := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hv := he.trans hf.symm
    exact Or.inr ⟨hv,fun h => hn (Prod.ext hu (Prod.ext hv h))⟩
  · intro x _
    simp [adj]

lemma plane_split (a : Bool) : Cotree adj (plane a) := by
  have he : setting a false ∪ setting a true = plane a := by
    ext v
    cases hv : v.2.1 <;> simp [setting,hv]
  rw [←he]
  refine Cotree.split (setting_block a false) (setting_block a true) ?_ ?_
  · refine disjoint_left.mpr fun x hx hy => ?_
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction
  · intro x hx y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    simp [adj,(mem_filter.mp h1).2,(mem_filter.mp h3).2,h2,h4]

theorem cograph : Cotree adj univ := by
  have he : plane false ∪ plane true = univ := by
    ext v
    cases hv : v.1 <;> simp [plane,hv]
  rw [←he]
  refine Cotree.join (plane_split false) (plane_split true) ?_ ?_
  · refine disjoint_left.mpr fun x hx hy => ?_
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction
  · intro x hx y hy
    simp [adj,(mem_filter.mp hx).2,(mem_filter.mp hy).2]

theorem perfect : Perfect adj := cograph.perfect

end Four
end P11
