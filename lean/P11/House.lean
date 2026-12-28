module

public import P11.HouseRealization

@[expose] public section

/-! A family of counterexamples for the convexity question about
M_k(G) in §7(iv) of Carli Silva, Coutinho, Oliveira and Tunçel.
Using two tips and k axes gives the house joined to K_(k-2).
Using k tips gives the complement of a subdivided k-leaf star. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- With every axis and the anchor saturated, the exact slice is the
union of the lower coordinate facets of the tips' unit cube. -/
theorem anchor_slice (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (p : V K L → ℝ)
    (hb : ∀ i, p (axis i) = 1) (ha : p anchor = 1) :
    (p ∈ raw 𝕜 (Adj f) (Fintype.card K) ↔
      (∀ l, 0 ≤ p (tip l) ∧ p (tip l) ≤ 1) ∧ ∃ l, p (tip l) = 0) ∧
    (p ∈ raw 𝕜 (Adj f) (Fintype.card K) ↔ p ∈ projective 𝕜 (Adj f) (Fintype.card K)) := by
  have nec (h : p ∈ raw 𝕜 (Adj f) (Fintype.card K)) :
      (∀ l, 0 ≤ p (tip l) ∧ p (tip l) ≤ 1) ∧ ∃ l, p (tip l) = 0 :=
    ⟨fun l => raw_box h (tip l), some_tip_zero h hb ha⟩
  have proj := tilted_projective 𝕜 f p hb ha
  have inc := projective_subset 𝕜 (Adj f) (Fintype.card K)
  exact ⟨⟨nec,fun h => inc (proj h.1 h.2)⟩,
    ⟨fun h => proj (nec h).1 (nec h).2,fun h => inc h⟩⟩

/-- All coordinates equal to one except for a single omitted tip. -/
def endpoint (z : L) (v : V K L) : ℝ := if v = tip z then 0 else 1

theorem endpoint_mem (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K) (z : L) :
    endpoint z ∈ projective 𝕜 (Adj f) (Fintype.card K) := by
  refine tilted_projective 𝕜 f _ (by simp [endpoint,axis,tip])
    (by simp [endpoint,anchor,tip]) ?_ ⟨z,by simp [endpoint]⟩
  intro l
  unfold endpoint
  split <;> norm_num

/-- The entire open chord between any two distinct witnesses misses the raw set. -/
theorem open_chord_missing (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K)
    {i j : L} (hij : i ≠ j) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1) :
    s • endpoint i + t • endpoint j ∉ raw 𝕜 (Adj f) (Fintype.card K) := by
  intro h
  obtain ⟨l,hl⟩ := some_tip_zero h
    (by simp [endpoint,axis,tip,hst]) (by simp [endpoint,anchor,tip,hst])
  by_cases hi : l=i
  · subst l
    simp [endpoint,tip,hij,ht.ne'] at hl
  · by_cases hj : l=j
    · subst l
      simp [endpoint,tip,hi,hs.ne'] at hl
    · simp [endpoint,tip,hi,hj,hst] at hl

/-- This also excludes convexity for *every* intermediate model containing
the projectors and contained in the trace-constrained contractions. -/
theorem nonconvex_between (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K)
    {i j : L} (hij : i ≠ j) (S : Set (V K L → ℝ))
    (hsub : projective 𝕜 (Adj f) (Fintype.card K) ⊆ S)
    (hsup : S ⊆ raw 𝕜 (Adj f) (Fintype.card K)) : ¬ Convex ℝ S := by
  intro h
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  exact open_chord_missing 𝕜 f hij hpos hpos hsum (hsup
    ((convex_iff_add_mem.mp h) (hsub (endpoint_mem 𝕜 f i))
      (hsub (endpoint_mem 𝕜 f j)) hpos.le hpos.le hsum))

theorem nonconvex (𝕜 : Type) [RCLike 𝕜] (f : L ↪ K)
    {i j : L} (hij : i ≠ j) :
    ¬ Convex ℝ (raw 𝕜 (Adj f) (Fintype.card K)) ∧
    ¬ Convex ℝ (projective 𝕜 (Adj f) (Fintype.card K)) := by
  have hsub := projective_subset 𝕜 (Adj f) (Fintype.card K)
  exact ⟨nonconvex_between 𝕜 f hij _ hsub (Set.Subset.refl _),
    nonconvex_between 𝕜 f hij _ (Set.Subset.refl _) hsub⟩

/-- The two-tip family has k+3 vertices. Its k=2 case is the house. -/
theorem joined_house (𝕜 : Type) [RCLike 𝕜] (k : ℕ) (hk : 2 ≤ k) :
    let G := Adj (Fin.castLEEmb hk)
    Fintype.card (V (Fin k) (Fin 2)) = k+3 ∧
    (∀ v w, G v w → G w v) ∧ (∀ v, ¬ G v v) ∧ Perfect G ∧
    ¬ Convex ℝ (raw 𝕜 G k) ∧ ¬ Convex ℝ (projective 𝕜 G k) := by
  intro G
  refine ⟨by simp [V,Fintype.card_sum], adj_symmetric _,adj_loopless _,perfect _, ?_⟩
  simpa only [Fintype.card_fin] using
    nonconvex 𝕜 (Fin.castLEEmb hk) (by decide : (0:Fin 2) ≠ 1)

/-- Exactly five vertices, over the real field, in ambient dimension five. -/
theorem five_vertex_house :
    let G := Adj (Fin.castLEEmb (le_refl 2))
    Fintype.card (V (Fin 2) (Fin 2)) = 5 ∧ Perfect G ∧ ¬ Convex ℝ (raw ℝ G 2) := by
  obtain ⟨hc,_,_,hp,hn,_⟩ := joined_house ℝ 2 (le_refl 2)
  exact ⟨hc,hp,hn⟩

end P11.House
#print axioms P11.House.anchor_slice
#print axioms P11.House.open_chord_missing
#print axioms P11.House.nonconvex
#print axioms P11.House.joined_house
#print axioms P11.House.five_vertex_house
