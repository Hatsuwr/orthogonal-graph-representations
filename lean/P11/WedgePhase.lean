module

public import P11.PhaseTheorem
public import P11.WedgeLaw

@[expose] public section

/-!
# Exact red and blue hulls for all ordered incomparability graphs

The phase-product signed support theorem and the two-sided coloring
and spectral arguments are linked here without an external hypothesis.
-/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace P11
namespace Wedge

variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] {E R : V → V → Prop} {r : V → ℕ}
  {𝕜 : Type} [RCLike 𝕜] {k : ℕ} {p : V → ℝ}

theorem ordered_envelope
    (ht : ∀ i j k, R i j → R j k → R i k) (he : ∀ i j, R i j → ¬ E i j)
    (s : List V) (ho : s.Pairwise (fun i j => E i j ∨ R i j)) (hn : s.Nodup)
    (ha : ∀ i, i ∈ s) : Envelope E I C :=
  fun _ _ hu hp w => Phase.ordered_support ht he s ho hn ha hu hp w

omit [DecidableEq V] in
lemma Ranked.sorted (hr : Ranked E r) :
    ∃ s : List V, s.Pairwise (fun i j => E i j ∨ r i < r j ∧ ¬ E i j) ∧
      s.Nodup ∧ ∀ i, i ∈ s := by
  let : LinearOrder V := LinearOrder.lift' r hr.inj
  refine ⟨univ.sort,?_,sort_nodup _ _,fun _ => (mem_sort _).mpr (mem_univ _)⟩
  refine (sortedLT_sort univ).pairwise.imp ?_
  intro i j hij
  exact or_iff_not_imp_left.mpr fun hn => ⟨hij,hn⟩

theorem Ranked.envelope (hr : Ranked E r) : Envelope E I C := by
  obtain ⟨s,ho,hn,ha⟩ := hr.sorted
  apply ordered_envelope (R:=fun i j => r i < r j ∧ ¬ E i j) _ _ s ho hn ha
  · exact fun i j k hx hy => ⟨hx.1.trans hy.1,hr.trans _ _ _ hx.1 hy.1 hx.2 hy.2⟩
  · exact fun _ _ h => h.2

theorem Ranked.projector_law (hr : Ranked E r) {U : Matrix I V ℂ} {P : Matrix I C ℂ}
    (hu : Rays E U) (hp : Pᴴ * P = 1) :
    SubsetLaw (BiPaint E (Fintype.card I) (Fintype.card C)) (captured (Uᴴ * P)) :=
  hr.envelope.coloring hr hu hp

theorem Ranked.contraction_law (hr : Ranked E r) (hp : p ∈ raw I 𝕜 E k) :
    SubsetLaw (BiPaint E (Fintype.card I) k) p := by
  have h : Envelope E I (Fin k) := hr.envelope
  have ht := h.joint (𝕜:=𝕜) hr (p:=p) (by simpa using hp)
  simpa using ht

theorem Ranked.exact_between (hr : Ranked E r) (hk : k ≤ Fintype.card I)
    {D : Set (V → ℝ)} (hL : projective I 𝕜 E k ⊆ D) (hU : D ⊆ raw I 𝕜 E k) :
    convexHull ℝ D = Slice.hull (BiPaint E (Fintype.card I) k) := by
  have h : Envelope E I (Fin k) := hr.envelope
  simpa only [Fintype.card_fin] using h.full (𝕜:=𝕜) hr
    (by simpa using hk) (D:=D) (by simpa using hL) (by simpa using hU)

theorem Ranked.exact_hulls (hr : Ranked E r) (hk : k ≤ Fintype.card I)
    (𝕜 : Type) [RCLike 𝕜] :
    convexHull ℝ (projective I 𝕜 E k) = Slice.hull (BiPaint E (Fintype.card I) k) ∧
    convexHull ℝ (raw I 𝕜 E k) = Slice.hull (BiPaint E (Fintype.card I) k) :=
  ⟨hr.exact_between hk (Set.Subset.refl _) projective_sub,
    hr.exact_between hk projective_sub (Set.Subset.refl _)⟩

theorem Ranked.exact_iff (hr : Ranked E r) (hk : k ≤ Fintype.card I)
    (𝕜 : Type) [RCLike 𝕜] (p : V → ℝ) :
    (p ∈ convexHull ℝ (projective I 𝕜 E k) ↔ SubsetLaw (BiPaint E (Fintype.card I) k) p) ∧
    (p ∈ convexHull ℝ (raw I 𝕜 E k) ↔ SubsetLaw (BiPaint E (Fintype.card I) k) p) := by
  rw [(hr.exact_hulls hk 𝕜).1,(hr.exact_hulls hk 𝕜).2]
  exact ⟨hull_law _,hull_law _⟩

theorem Ranked.vertex_between (hr : Ranked E r) (hk : k ≤ Fintype.card V)
    {D : Set (V → ℝ)} (hL : House.projective 𝕜 E k ⊆ D) (hU : D ⊆ House.raw 𝕜 E k) :
    convexHull ℝ D = {p | p ∈ Slice.hull (Slice.Paint E k) ∧
      1 - p ∈ Slice.hull (Slice.Paint E (Fintype.card V-k))} := by
  have h : Envelope E V (Fin k) := hr.envelope
  simpa only [Fintype.card_fin] using h.vertex_between (𝕜:=𝕜) hr
    (by simpa using hk) (D:=D) (by simpa using hL) (by simpa using hU)

theorem Ranked.vertex_hulls (hr : Ranked E r) (hk : k ≤ Fintype.card V)
    (𝕜 : Type) [RCLike 𝕜] :
    convexHull ℝ (House.projective 𝕜 E k) = Slice.hull (BiPaint E (Fintype.card V) k) ∧
    convexHull ℝ (House.raw 𝕜 E k) = Slice.hull (BiPaint E (Fintype.card V) k) :=
  hr.exact_hulls hk 𝕜

end Wedge
end P11