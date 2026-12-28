module

public import P11.Support

@[expose] public section

/-! Extension of perfectness by arbitrarily many simplicial vertices. -/

open Finset Function
noncomputable section
namespace P11
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {E : V → V → Prop} {F : W → W → Prop}
  {S : Finset V} {v : V}

/-- The neighbor set is a clique, including either orientation of an edge. -/
def Simplicial (E : V → V → Prop) (v : V) :=
  (¬ E v v) ∧ (∀ x, E x v ↔ E v x) ∧ ∀ x y, E v x ∨ E x v → E v y ∨ E y v → x ≠ y → E x y

omit [DecidableEq V] in
lemma Cert.image (h : Cert E S) {e : V → W} (he : Injective e)
    (heq : ∀ v w, F (e v) (e w) ↔ E v w) : Cert F (S.image e) := by
  obtain ⟨R,f,hR,hc,hf⟩ := h
  let g := Function.extend e (e ∘ f) id
  have hg x : g (e x) = e (f x) := he.extend_apply _ _ _
  refine ⟨R.image e, g, image_subset_image hR,?_,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (heq i j).mpr (hc i hi j hj (fun eq => hne (congrArg e eq)))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [hg]
    exact mem_image_of_mem _ (hf.1 i hi)
  · intro x hx y hy ew
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [hg,hg]
    exact fun hxy => hf.2 i hi j hj ((heq _ _).mp ew) (he hxy)

lemma Palette.add_vertex {R : Finset V} {f : V → V}
    (h : Palette E S R f) (hvl : ¬ E v v) (hvs : v ∉ S) {c : V} (hcr : c ∈ R)
    (hcolor : ∀ x ∈ S, E x v ∨ E v x → f x ≠ c) :
    Palette E (insert v S) R (fun x => if x = v then c else f x) := by
  have hn (x : V) (hx : x ∈ S) : x ≠ v := fun he => hvs (he ▸ hx)
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · simp [hcr]
    · simpa [hn _ hx] using h.1 _ hx
  · intro x hx0 y hy0 he
    rcases mem_insert.mp hx0 with rfl|hx
    · have hy' := (mem_insert.mp hy0).resolve_left (fun hh => hvl (hh ▸ he))
      simp [hn _ hy',Ne.symm (hcolor _ hy' (Or.inr he))]
    · rcases mem_insert.mp hy0 with rfl|hy
      · simp [hn _ hx,hcolor _ hx (Or.inl he)]
      · simp [hn _ hx,hn _ hy,h.2 _ hx _ hy he]

theorem Cert.add_simplicial (h : Cert E S) (hvs : v ∉ S)
    (hs : Simplicial E v) : Cert E (insert v S) := by
  classical
  obtain ⟨R,f,hR,hc,hf⟩ := h
  let N := S.filter (fun x => E x v ∨ E v x)
  by_cases hfree : ∃ c ∈ R, c ∉ N.image f
  · obtain ⟨c,hcr,hcn⟩ := hfree
    have hh x (hx : x ∈ S) (e : E x v ∨ E v x) : f x ≠ c :=
      fun heq => hcn (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩,heq⟩)
    exact ⟨R,_,hR.trans (subset_insert _ _), hc, hf.add_vertex hs.1 hvs hcr hh⟩
  · push Not at hfree
    have hsub : R ⊆ N.image f := fun _ hr => hfree _ hr
    have hsize : R.card ≤ N.card := (card_le_card hsub).trans card_image_le
    obtain ⟨g,hg⟩ := hf.recolor hsize
    have hN : N ⊆ S := filter_subset _ _
    have hcl : Clique E (insert v N) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx
      · have hy' := (mem_insert.mp hy).resolve_left (Ne.symm hxy)
        exact (mem_filter.mp hy').2.elim (hs.2.1 y).mp id
      · rcases mem_insert.mp hy with rfl|hy
        · exact (mem_filter.mp hx).2.elim id (hs.2.1 x).mpr
        · exact hs.2.2 x y (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm hxy
    have hg' : Palette E S (insert v N) g :=
      ⟨fun x hx => mem_insert_of_mem (hg.1 x hx),hg.2⟩
    have hv x (hx : x ∈ S) (_ : E x v ∨ E v x) : g x ≠ v :=
      fun he => hvs (he ▸ hN (hg.1 x hx))
    exact ⟨_,_,insert_subset_insert _ hN,hcl,hg'.add_vertex hs.1 hvs (mem_insert_self _ _) hv⟩


def graft {J : Type} (E : V → V → Prop) (A : J → Finset V) :
    V ⊕ J → V ⊕ J → Prop
  | Sum.inl x, Sum.inl y => E x y
  | Sum.inr i, Sum.inl x => x ∈ A i
  | Sum.inl x, Sum.inr i => x ∈ A i
  | Sum.inr i, Sum.inr j => A i = A j ∧ i ≠ j

omit [DecidableEq V] [DecidableEq W] in
lemma graft_simplicial {A : W → Finset V} (hA : ∀ i, Clique E (A i)) (i : W) :
    Simplicial (graft E A) (Sum.inr i) := by
  refine ⟨fun h => h.2 rfl,?_,?_⟩
  · rintro (x|j)
    · rfl
    · exact and_congr eq_comm ne_comm
  · rintro (x|j) (y|k) hx hy hn
    · exact hA i _ (hx.elim id id) _ (hy.elim id id) (fun e => hn (congrArg Sum.inl e))
    · have he : A i = A k := hy.elim (fun h => h.1) (fun h => h.1.symm)
      change x ∈ A k
      rw [←he]
      exact hx.elim id id
    · have he : A i = A j := hx.elim (fun h => h.1) (fun h => h.1.symm)
      change y ∈ A j
      rw [←he]
      exact hy.elim id id
    · have hj : A i = A j := hx.elim (fun h => h.1) (fun h => h.1.symm)
      have hk : A i = A k := hy.elim (fun h => h.1) (fun h => h.1.symm)
      exact ⟨hj.symm.trans hk,fun eq => hn (congrArg Sum.inr eq)⟩

theorem Perfect.graft [Fintype V] (h : Perfect E) {A : W → Finset V}
    (hA : ∀ i, Clique E (A i)) : Perfect (P11.graft E A) := by
  intro T
  induction T using Finset.strongInductionOn
  · rename_i T ih
    by_cases ha : ∃ i, Sum.inr i ∈ T
    · obtain ⟨i,hi⟩ := ha
      have ht := ih _ (erase_ssubset hi)
      have hh := ht.add_simplicial (notMem_erase _ _) (graft_simplicial hA i)
      rwa [insert_erase hi] at hh
    · push Not at ha
      let B := univ.filter (fun x : V => Sum.inl x ∈ T)
      have he : B.image Sum.inl = T := by
        ext z
        cases z with
        | inl x => simp [B]
        | inr i => simp [ha i]
      rw [← he]
      exact (h B).image Sum.inl_injective (fun _ _ => Iff.rfl)

end P11