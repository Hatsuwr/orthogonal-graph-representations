module

public import P11.Paint

@[expose] public section
open Matrix Finset Function
noncomputable section
namespace P11
variable {V I X Y Ω C : Type}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype C] [DecidableEq C] [Fintype Ω]

/-- The tuple has the DPP distribution associated with the specified clique.
A permutation chosen on each outcome assigns its positions to colors. -/
structure Trace (P : Matrix I C ℂ) (U : Matrix I X ℂ)
    (μ : Ω → ℝ) (s : Ω → C → X ⊕ I) (π : Ω → Equiv.Perm C) (σ : Ω → X → Option C) : Prop where
  dist : Push μ s (sample (pad U * P))
  agree : ∀ o, 0 < μ o → ∀ x, σ o x = paint (s o) (π o) (Sum.inl x)

/-- A marked clique carries its own projection law, with exact slot-to-color
matching. Marks for different cliques share the ambient random outcome. -/
def Mark (P : Matrix I C ℂ) (U : Matrix I X ℂ)
    (μ : Ω → ℝ) (σ : Ω → X → Option C) :=
  ∃ s π, Trace P U μ s π σ

variable {P : Matrix I C ℂ} {U : Matrix I X ℂ} {μ : Ω → ℝ}
  {s : Ω → C → X ⊕ I} {π : Ω → Equiv.Perm C} {σ : Ω → X → Option C}

omit [DecidableEq X] in
lemma Trace.inj (ht : Trace P U μ s π σ) (hμ : ∀ i, 0 ≤ μ i)
    {o : Ω} (ho : 0 < μ o) : Injective (s o) :=
  sample_injective _ _ (ht.dist.positive hμ ho)

lemma Trace.marg (ht : Trace P U μ s π σ) (hμ : ∀ i, 0 ≤ μ i)
    (hU : Uᴴ * U = 1) (hP : Pᴴ * P = 1) (x : X) :
    ∑ o, μ o * select (σ o x) = captured (Uᴴ * P) x := by
  let k (a : C → X ⊕ I) : ℝ := if Sum.inl x ∈ Set.range a then 1 else 0
  have he (o : Ω) : μ o * select (σ o x) = μ o * k (s o) := by
    rcases (hμ o).eq_or_lt with h|h
    · simp [← h]
    rw [ht.agree o h, selected_paint (ht.inj hμ h)]
  have h0 := sample_marginal (pad U * P) (iso_composite (pad_iso U hU) hP) (Sum.inl x)
  simp_rw [he]
  rw [ht.dist k]
  simpa [k,mul_ite,captured,pad_row] using h0

omit [DecidableEq X] in
lemma Trace.oneColor (ht : Trace P U μ s π σ) (hμ : ∀ i, 0 ≤ μ i)
    {o : Ω} (ho : 0 < μ o) {x x' : X} {a : C}
    (hx : σ o x = some a) (hx' : σ o x' = some a) : x=x' := by
  rw [ht.agree _ ho] at hx hx'
  exact Sum.inl.inj (paint_inj (ht.inj hμ ho) _ hx hx')

lemma Mark.marg (h : Mark P U μ σ) (hμ : ∀ i, 0 ≤ μ i)
    (hU : Uᴴ * U = 1) (hP : Pᴴ * P = 1) (x : X) :
    ∑ o, μ o * select (σ o x) = captured (Uᴴ * P) x :=
  let ⟨_,_,ht⟩ := h; ht.marg hμ hU hP x

omit [DecidableEq X] in
lemma Mark.oneColor (h : Mark P U μ σ) (hμ : ∀ i, 0 ≤ μ i)
    {o : Ω} (ho : 0 < μ o) {x x' : X} {a : C}
    (hx : σ o x = some a) (hx' : σ o x' = some a) : x=x' :=
  let ⟨_,_,ht⟩ := h; ht.oneColor hμ ho hx hx'

omit [DecidableEq X] in
lemma Mark.comp {Ω' : Type} [Fintype Ω'] (h : Mark P U μ σ)
    {w : Ω' → ℝ} {g : Ω' → Ω} (hw : ∀ z, 0 ≤ w z) (hg : Push w g μ)
    {τ : Ω' → X → Option C} (ha : ∀ z, 0 < w z → ∀ x, τ z x = σ (g z) x) :
    Mark P U w τ := by
  obtain ⟨s,π,ht⟩ := h
  refine ⟨s ∘ g, π ∘ g, ht.dist.comp hg, ?_⟩
  intro z hz x
  exact (ha z hz x).trans (ht.agree _ (hg.positive hw hz) x)

/-- Attach a second orthonormal family. Every equal physical ray has the
same color or absence. Shared colors occur only along nonorthogonal pairs.
No restrictions are imposed on any other old marks. -/
theorem Mark.attach (h : Mark P U μ σ) (hμ : ∀ o, 0 ≤ μ o)
    (W : Matrix I Y ℂ) (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hP : Pᴴ * P = 1) :
    ∃ (w : Ω × (C → Y ⊕ I) → ℝ) (τ : Ω × (C → Y ⊕ I) → Y → Option C),
      (∀ z, 0 ≤ w z) ∧ Push w Prod.fst μ ∧ Mark P W w τ ∧
      ∀ z, 0 < w z → ∀ x y,
        ((∀ i, U i x = W i y) → σ z.1 x = τ z y) ∧
        (∀ a, σ z.1 x = some a → τ z y = some a → (Uᴴ * W) x y ≠ 0) := by
  classical
  obtain ⟨s,π,ht⟩ := h
  obtain ⟨f,hf⟩ := couple_cliques U W P hU hW hP
  obtain ⟨w,hw,hfirst,hsecond,hminor⟩ := hf.extend hμ ht.dist
  have hm (z : Ω × (C → Y ⊕ I)) :
      ∃ ρ : Equiv.Perm C, 0 < w z → ∀ i,
        (pad U * (pad W)ᴴ) (s z.1 (ρ i)) (z.2 i) ≠ 0 := by
    by_cases hz : 0 < w z
    · obtain ⟨ρ,hρ⟩ := support_perm (hminor z hz)
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨1, fun h => False.elim (hz h)⟩
  choose ρ hρ using hm
  let π' z := Equiv.trans (ρ z) (π z.1)
  let τ (z : Ω × (C → Y ⊕ I)) y := paint z.2 (π' z) (Sum.inl y)
  refine ⟨w,τ,hw,hfirst,⟨Prod.snd,π',hsecond,by intros; rfl⟩,?_⟩
  intro z hz x y
  have hfirst' : 0 < μ z.1 := hfirst.positive hw hz
  have hs := ht.inj hμ hfirst'
  have hu : Injective z.2 := sample_injective _ _ (hsecond.positive hw hz)
  rw [ht.agree _ hfirst' x]
  constructor
  · intro he
    exact paint_eq hs hu (π z.1) (ρ z) _ _ (fun i =>
      overlap_match U W hU hW x y he (hρ z hz i))
  · intro a hx hy
    obtain ⟨i,hi,hj⟩ := paint_cross hs hu (π z.1) (ρ z) hx hy
    have hn := hρ z hz i
    rw [hi,hj,pad_overlap] at hn
    exact hn

end P11
