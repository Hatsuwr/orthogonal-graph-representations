module

public import P11.WedgePhase

@[expose] public section

/-!
# Full fixed-dimension capture hulls on every finite incomparability graph

The numerical rank is constructed from strict predecessor counts and
a tie-breaking enumeration of the vertices.
-/
open Matrix Finset Function
open scoped Classical
noncomputable section
namespace P11
namespace Wedge

variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [PartialOrder V]
  {𝕜 : Type} [RCLike 𝕜] {k : ℕ} {p : V → ℝ}

def prec (v : V) := univ.filter (fun x => x < v)

def orderIndex (v : V) : ℕ :=
  (prec v).card * Fintype.card V + (Fintype.equivFin V v).val

omit [DecidableEq V] in
lemma orderIndex_lt {v w : V} (h : (prec v).card < (prec w).card) :
    orderIndex v < orderIndex w := by
  have hi := (Fintype.equivFin V v).isLt
  have hm := Nat.mul_le_mul_right (Fintype.card V) h
  rw [Nat.succ_mul] at hm
  unfold orderIndex
  omega

omit [DecidableEq V] in
lemma orderIndex_inj : Injective (orderIndex (V:=V)) := by
  intro v w h
  rcases lt_trichotomy (prec v).card (prec w).card with hlt|he|hgt
  · exact False.elim ((orderIndex_lt hlt).ne h)
  · apply (Fintype.equivFin V).injective
    apply Fin.ext
    unfold orderIndex at h
    rw [he] at h
    exact Nat.add_left_cancel h
  · exact False.elim ((orderIndex_lt hgt).ne h.symm)

omit [DecidableEq V] in
lemma orderIndex_strict {v w : V} (h : v < w) : orderIndex v < orderIndex w := by
  apply orderIndex_lt
  apply card_lt_card
  have hs : prec v ⊆ prec w := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 h⟩
  exact (ssubset_iff_of_subset hs).mpr ⟨v, mem_filter.mpr ⟨mem_univ _,h⟩,
    fun hv => lt_irrefl _ (mem_filter.mp hv).2⟩

omit [DecidableEq V] in
theorem inco_ranked : Ranked (Poset.inco (V:=V)) orderIndex := by
  have hcomp (x y : V) (h : orderIndex x < orderIndex y) (he : ¬Poset.inco x y) :
      x ≤ y := by
    rcases not_not.mp he with hxy|hyx
    · exact hxy
    rcases hyx.eq_or_lt with h'|h'
    · exact h'.symm.le
    · exact False.elim (h.not_ge (orderIndex_strict h').le)
  refine ⟨orderIndex_inj,fun _ _ he h => he (Or.symm h),fun v h => h (Or.inl le_rfl),?_⟩
  intro x y z hxy hyz exy eyz he
  exact he (Or.inl ((hcomp _ _ hxy exy).trans (hcomp _ _ hyz eyz)))

theorem inco_law {U : Matrix I V ℂ} {P : Matrix I C ℂ}
    (hu : Rays Poset.inco U) (hp : Pᴴ * P = 1) :
    SubsetLaw (BiPaint Poset.inco (Fintype.card I) (Fintype.card C)) (captured (Uᴴ * P)) :=
  inco_ranked.projector_law hu hp

theorem inco_contraction (hp : p ∈ raw I 𝕜 Poset.inco k) :
    SubsetLaw (BiPaint Poset.inco (Fintype.card I) k) p :=
  inco_ranked.contraction_law hp

theorem inco_hulls (hk : k ≤ Fintype.card I) (𝕜 : Type) [RCLike 𝕜] :
    convexHull ℝ (projective I 𝕜 (Poset.inco (V:=V)) k) =
      Slice.hull (BiPaint Poset.inco (Fintype.card I) k) ∧
    convexHull ℝ (raw I 𝕜 (Poset.inco (V:=V)) k) =
      Slice.hull (BiPaint Poset.inco (Fintype.card I) k) :=
  inco_ranked.exact_hulls hk 𝕜

theorem inco_hulls_iff (hk : k ≤ Fintype.card I) (𝕜 : Type) [RCLike 𝕜] (p : V → ℝ) :
    (p ∈ convexHull ℝ (projective I 𝕜 Poset.inco k) ↔
      SubsetLaw (BiPaint Poset.inco (Fintype.card I) k) p) ∧
    (p ∈ convexHull ℝ (raw I 𝕜 Poset.inco k) ↔
      SubsetLaw (BiPaint Poset.inco (Fintype.card I) k) p) :=
  inco_ranked.exact_iff hk 𝕜 p

theorem inco_vertex (hk : k ≤ Fintype.card V) (𝕜 : Type) [RCLike 𝕜] :
    convexHull ℝ (House.projective 𝕜 (Poset.inco (V:=V)) k) =
      Slice.hull (BiPaint Poset.inco (Fintype.card V) k) ∧
    convexHull ℝ (House.raw 𝕜 (Poset.inco (V:=V)) k) =
      Slice.hull (BiPaint Poset.inco (Fintype.card V) k) :=
  inco_ranked.vertex_hulls hk 𝕜

end Wedge
end P11