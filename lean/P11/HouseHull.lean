module

public import P11.HouseBox
public import P11.House

@[expose] public section

/-! Exact convexification for perfect graphs with a unique oversized clique,
including every finite member of the subdivided-star complement family.
Distinguish the downward hull from the ordinary hull in a fixed dimension. -/
noncomputable section
open Finset
namespace P11.House

variable {W : Type} [Fintype W] [DecidableEq W] {G : W → W → Prop}
  {k : ℕ} {T : Finset W}

omit [Fintype W] [DecidableEq W] in
theorem Sole.bound_erase (hT : Sole G k T) {i : W} (hi : i ∈ T)
    (C : Finset W) (hm : i ∉ C) (hC : Clique G C) : C.card ≤ k := by
  by_contra! h
  exact hm ((hT.2.2 _ hC h).symm ▸ hi)

theorem raw_subset_cut (𝕜 : Type) [RCLike 𝕜] (hT : Clique G T) (k : ℕ) :
    raw 𝕜 G k ⊆ cut k T :=
  fun _ h => ⟨raw_box h,clique_bound h hT⟩

/-- The nonnegative downward closure of the hull is already closed.
No restriction on the size of the ambient complement is necessary. -/
theorem sole_lower_hull (𝕜 : Type) [RCLike 𝕜] (hG : Perfect G) (hT : Sole G k T)
    {B : Set (W → ℝ)} (hsub : projective 𝕜 G k ⊆ B) (hsup : B ⊆ raw 𝕜 G k) :
    lowerHull B = cut k T := by
  refine Set.Subset.antisymm (lowerHull_subset_cut (hsup.trans (raw_subset_cut 𝕜 hT.2.1 k)))
    (lowerHull_omissions hT.1 ?_)
  intro i hi
  have hn := card_le_univ T
  rw [hT.1] at hn
  apply hsub
  apply perfect_binary 𝕜 hG _ (by omega)
  · intro C hC hc
    exact hT.bound_erase hi C (fun h => (mem_erase.mp (hC h)).1 rfl) hc
  · intro D hD _
    have hds : D ⊆ ({i} : Finset W) := by
      intro v hv
      have h := (mem_sdiff.mp (hD hv)).2
      simpa using h
    have hd := card_le_card hds
    rw [card_singleton] at hd
    omega

/-- Once n ≥ 2k+1 the complement has room to color any omitted side by
k+1 unused coordinates. Then the ordinary hull equals the downward hull. -/
theorem sole_hull (𝕜 : Type) [RCLike 𝕜] (hG : Perfect G) (hT : Sole G k T)
    (hn : 2*k+1 ≤ Fintype.card W)
    {B : Set (W → ℝ)} (hsub : projective 𝕜 G k ⊆ B) (hsup : B ⊆ raw 𝕜 G k) :
    convexHull ℝ B = cut k T := by
  refine Set.Subset.antisymm
    (convexHull_min (hsup.trans (raw_subset_cut 𝕜 hT.2.1 k)) (cut_convex k T))
    (convexHull_omissions hT.1 ?_)
  intro i hi S hS
  apply hsub
  apply perfect_binary 𝕜 hG _ (by omega)
  · intro C hC hc
    exact hT.bound_erase hi C (fun h => (mem_erase.mp (hS (hC h))).1 rfl) hc
  · intro D _ hd
    rcases le_or_gt D.card k with h | h
    · omega
    · rw [hT.2.2 _ hd h,hT.1]
      omega

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- The clique of all tips, the anchor, and the universal axes. -/
def mainClique (f : L ↪ K) : Finset (V K L) := univ \ univ.image (fun l => axis (f l))

theorem mainClique_card (f : L ↪ K) : (mainClique f).card = Fintype.card K + 1 := by
  have hinj : Function.Injective (fun l => axis (L:=L) (f l)) :=
    fun _ _ h => f.injective (Sum.inl.inj h)
  unfold mainClique
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hinj,
    card_univ,card_univ]
  simp only [V,Fintype.card_sum,Fintype.card_option]
  omega

def label (f : L ↪ K) : V K L → Option K
  | .inl i => some i
  | .inr none => none
  | .inr (some l) => some (f l)

omit [Fintype L] in
theorem small_of_no_anchor (f : L ↪ K) {C : Finset (V K L)}
    (hC : Clique (Adj f) C) (ha : anchor ∉ C) : C.card ≤ Fintype.card K := by
  let T := (univ : Finset K).image some
  have hm : Set.MapsTo (label f) C T := by
    rintro (i | _ | l) h
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · exact False.elim (ha h)
    · exact mem_image.mpr ⟨f l,mem_univ _,rfl⟩
  have hi : Set.InjOn (label f) C := by
    intro u hu v hv h
    by_contra hne
    have he := hC u hu v hv hne
    rcases u with i | _ | l <;> rcases v with j | _ | m
    · exact he (Option.some.inj h)
    · exact ha hv
    · exact he (Option.some.inj h.symm)
    · exact ha hu
    · exact ha hu
    · exact ha hu
    · exact he (Option.some.inj h)
    · exact ha hv
    · exact he (congrArg some (f.injective (Option.some.inj h)))
  exact (card_le_card_of_injOn _ hm hi).trans (by simpa [T] using
    (Finset.card_image_le (s := (univ : Finset K)) (f := some)))

theorem sole (f : L ↪ K) : Sole (Adj f) (Fintype.card K) (mainClique f) := by
  have haxis (i : K) : axis i ∈ mainClique f ↔ ¬ ∃ l, f l = i := by
    simp [mainClique,axis]
  have hcross (i : K) (x : Option L) (hi : axis i ∈ mainClique f) : Cross f i x := by
    cases x with
    | none => exact (haxis i).mp hi
    | some l => exact fun h => (haxis i).mp hi ⟨l,h⟩
  refine ⟨mainClique_card f,?_,?_⟩
  · rintro (i | x) hi (j | y) hj hne
    · exact fun eq => hne (congrArg Sum.inl eq)
    · exact hcross i y hi
    · exact hcross j x hj
    · exact fun eq => hne (congrArg Sum.inr eq)
  · intro C hC hc
    have ha : anchor ∈ C := by
      by_contra h
      exact (not_lt_of_ge (small_of_no_anchor f hC h)) hc
    apply eq_of_subset_of_card_le
    · rintro (i | x) hi
      · exact (haxis i).mpr (hC _ hi _ ha (by simp [anchor]))
      · simp [mainClique,axis]
    · rw [mainClique_card]
      exact hc

theorem star_lower_hull (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) :
    lowerHull (raw 𝕜 (Adj f) (Fintype.card K)) = cut (Fintype.card K) (mainClique f) ∧
    lowerHull (projective 𝕜 (Adj f) (Fintype.card K)) = cut (Fintype.card K) (mainClique f) ∧
    IsClosed (cut (Fintype.card K) (mainClique f)) := by
  have h := projective_subset 𝕜 (Adj f) (Fintype.card K)
  exact ⟨sole_lower_hull 𝕜 (perfect f) (sole f) h (Set.Subset.refl _),
    sole_lower_hull 𝕜 (perfect f) (sole f) (Set.Subset.refl _) h, cut_closed _ _⟩

/-- When every axis has a tip there are 2k+1 vertices. This includes
the unpadded five-vertex house at k=2. -/
theorem star_hull (𝕜 : Type) [RCLike 𝕜] (f : K ↪ K) :
    convexHull ℝ (raw 𝕜 (Adj f) (Fintype.card K)) = cut (Fintype.card K) (mainClique f) ∧
    convexHull ℝ (projective 𝕜 (Adj f) (Fintype.card K)) = cut (Fintype.card K) (mainClique f) := by
  have hn : 2*Fintype.card K + 1 ≤ Fintype.card (V K K) := by
    simp only [V,Fintype.card_sum,Fintype.card_option]
    omega
  have h := projective_subset 𝕜 (Adj f) (Fintype.card K)
  exact ⟨sole_hull 𝕜 (perfect f) (sole f) hn h (Set.Subset.refl _),
    sole_hull 𝕜 (perfect f) (sole f) hn (Set.Subset.refl _) h⟩

end P11.House
#print axioms P11.House.sole_lower_hull
#print axioms P11.House.sole_hull
#print axioms P11.House.star_lower_hull
#print axioms P11.House.star_hull
