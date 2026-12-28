module

public import P11.Track

@[expose] public section

/-!
# Clique growth under arbitrary old-to-new cross edges

An initial clique supports one projection sample. Attach a clique Y to a
previously marked clique X. Require Y ∩ S ⊆ X, where S is the old vertex set,
and that all edges from S to the fresh vertices go through X. No restriction
is placed on the X-to-Y edges. In particular, clique trees and partitions
into cliques indexed by a forest with arbitrary cross edges on links are
included. A global law preserves the prescribed samples on the marked bags.
-/
open Matrix Finset Function
noncomputable section
namespace P11
variable {V I C Ω : Type}

def Clique (E : V → V → Prop) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → E x y

/-- Every previously placed vertex shared with, or linked to a new vertex
of, the new clique must belong to the designated old clique. -/
structure Link (E : V → V → Prop) (S X Y : Finset V) : Prop where
  overlap : ∀ x ∈ S, x ∈ Y → x ∈ X
  cross : ∀ x ∈ S, ∀ y ∈ Y, y ∉ S → E x y ∨ E y x → x ∈ X

inductive Growth [DecidableEq V] (E : V → V → Prop) :
    Finset V → Finset (Finset V) → Prop
  | start (X : Finset V) (hX : Clique E X) : Growth E X {X}
  | attach {S B X Y} (old : Growth E S B) (mem : X ∈ B) (clique : Clique E Y)
      (link : Link E S X Y) : Growth E (S ∪ Y) (insert Y B)

def ProperOn (E : V → V → Prop) (S : Finset V) (σ : V → Option C) :=
  ∀ v ∈ S, ∀ u ∈ S, E v u → ∀ a, σ v = some a → σ u = some a → False

variable [Fintype I] {E : V → V → Prop} {U : Matrix I V ℂ}

lemma Rays.noLoops (h : Rays E U) (v : V) : ¬ E v v := by
  intro hloop
  exact one_ne_zero ((h.unit v).symm.trans (h.orth v v hloop))

lemma Rays.edge (h : Rays E U) {v w : V} (he : E v w ∨ E w v) :
    (Uᴴ * U) v w = 0 := by
  rcases he with he|he
  · exact h.orth _ _ he
  · have hg : (Uᴴ * U)ᴴ = Uᴴ * U := by simp
    rw [← hg, Matrix.conjTranspose_apply, h.orth _ _ he,star_zero]

def restrictCols (U : Matrix I V ℂ) (X : Finset V) := cols U ((↑) : X → V)

variable [DecidableEq V]

lemma Rays.on_clique (h : Rays E U) {X : Finset V} (hX : Clique E X) :
    (restrictCols U X)ᴴ * restrictCols U X = 1 := by
  ext x y
  change (Uᴴ * U) x.val y.val = _
  rw [Matrix.one_apply]
  split
  · next he => subst y; exact h.unit _
  · next hn => exact h.orth _ _ (hX _ x.property _ y.property (fun he => hn (Subtype.ext he)))

variable [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype Ω]

def subcolor (X : Finset V) (σ : Ω → V → Option C) (o : Ω) (x : X) := σ o x.val

structure Good (E : V → V → Prop) (U : Matrix I V ℂ) (P : Matrix I C ℂ)
    (S : Finset V) (B : Finset (Finset V))
    (μ : Ω → ℝ) (σ : Ω → V → Option C) : Prop where
  nonneg : ∀ o, 0 ≤ μ o
  one : ∑ o, μ o = 1
  proper : ∀ o, 0 < μ o → ProperOn E S (σ o)
  marg : ∀ v ∈ S, ∑ o, μ o * select (σ o v) = captured (Uᴴ * P) v
  marks : ∀ X ∈ B, X ⊆ S ∧ Clique E X ∧ Mark P (restrictCols U X) μ (subcolor X σ)

def Grown (E : V → V → Prop) (U : Matrix I V ℂ) (P : Matrix I C ℂ)
    (S : Finset V) (B : Finset (Finset V)) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → V → Option C), Good E U P S B μ σ

variable {P : Matrix I C ℂ} {S X Y : Finset V} {B : Finset (Finset V)}

lemma Grown.start (hU : Rays E U) (hP : Pᴴ * P = 1) (hX : Clique E X) :
    Grown E U P X {X} := by
  let A := restrictCols U X
  let T := C → X ⊕ I
  let μ (s : T) := sample (pad A * P) s
  let σ (s : T) (v : V) := if h : v ∈ X then
      paint s (Equiv.refl C) (Sum.inl (⟨v,h⟩ : X)) else none
  have hA : Aᴴ * A = 1 := hU.on_clique hX
  have hμ : ∀ s, 0 ≤ μ s := sample_nonneg _
  have hm : Mark P A μ (subcolor X σ) := by
    refine ⟨id,fun _ => Equiv.refl C,Push.id _,?_⟩
    intro s _ x
    simp [subcolor,σ,x.property]
  refine ⟨T,inferInstance,μ,σ,hμ,sample_one _ (iso_composite (pad_iso _ hA) hP),?_,?_,?_⟩
  · intro s hs x hx y hy he a ax ay
    have hxy := hm.oneColor hμ hs (x := ⟨x,hx⟩) (x' := ⟨y,hy⟩) ax ay
    have h : x = y := congrArg Subtype.val hxy
    exact hU.noLoops _ (h ▸ he)
  · intro v hv
    exact hm.marg hμ hA hP ⟨v,hv⟩
  · intro Z hZ
    obtain rfl := mem_singleton.mp hZ
    exact ⟨Subset.rfl,hX,hm⟩

theorem Grown.attach (hU : Rays E U) (hP : Pᴴ * P = 1)
    (old : Grown E U P S B) (mem : X ∈ B) (clique : Clique E Y)
    (link : Link E S X Y) : Grown E U P (S ∪ Y) (insert Y B) := by
  obtain ⟨Ω, _, μ, σ, hg⟩ := old
  obtain ⟨_,hX,hm⟩ := hg.marks X mem
  have hY := hU.on_clique clique
  obtain ⟨w,τ,hw,hfirst,hmark,hcross⟩ := hm.attach hg.nonneg _ (hU.on_clique hX) hY hP
  let Z := Ω × (C → Y ⊕ I)
  let γ (z : Z) (v : V) := if hv : v ∈ Y then τ z ⟨v,hv⟩ else σ z.1 v
  have hnew (z : Z) (v : V) (hv : v ∈ Y) : γ z v = τ z ⟨v,hv⟩ :=
    by simp [γ,hv]
  have hold (z : Z) (hz : 0 < w z) (v : V) (hv : v ∈ S) : γ z v = σ z.1 v := by
    by_cases hy : v ∈ Y
    · rw [hnew z v hy]
      exact ((hcross z hz ⟨v,link.overlap _ hv hy⟩ ⟨v,hy⟩).1 (fun _ => rfl)).symm
    · simp [γ,hy]
  refine ⟨Z,inferInstance,w,γ,hw,hfirst.total.trans hg.one,?_,?_,?_⟩
  · intro z hz u hu v hv he a au av
    have contra (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ Y) (hn : j ∉ S)
        (hij : E i j ∨ E j i) (ai : γ z i = some a) (aj : γ z j = some a) : False := by
      have hiX := link.cross _ hi _ hj hn hij
      rw [hold _ hz i hi] at ai
      rw [hnew _ _ hj] at aj
      exact (hcross z hz ⟨i,hiX⟩ ⟨j,hj⟩).2 a ai aj (hU.edge hij)
    by_cases h1 : u ∈ S
    · by_cases h2 : v ∈ S
      · rw [hold _ hz _ h1] at au
        rw [hold _ hz _ h2] at av
        exact hg.proper _ (hfirst.positive hw hz) _ h1 _ h2 he _ au av
      · exact contra _ h1 _ ((mem_union.mp hv).resolve_left h2) h2 (Or.inl he) au av
    · have h1' := (mem_union.mp hu).resolve_left h1
      by_cases h2 : v ∈ S
      · exact contra _ h2 _ h1' h1 (Or.inr he) av au
      · have h2' := (mem_union.mp hv).resolve_left h2
        rw [hnew _ _ h1'] at au
        rw [hnew _ _ h2'] at av
        have huv : u = v := congrArg Subtype.val (hmark.oneColor hw hz au av)
        exact hU.noLoops _ (huv ▸ he)
  · intro v hv
    rcases mem_union.mp hv with hs | hy
    · rw [← hg.marg v hs, ← hfirst (fun o => select (σ o v))]
      refine sum_congr rfl fun z _ => ?_
      rcases (hw z).eq_or_lt with h|h
      · simp [← h]
      · rw [hold _ h _ hs]
    · have he := hmark.marg hw hY hP ⟨v,hy⟩
      simp_rw [hnew _ _ hy]
      exact he
  · intro D hD
    rcases mem_insert.mp hD with h|h
    · subst D
      refine ⟨subset_union_right,clique,hmark.comp hw (Push.id w) ?_⟩
      intro z _ y
      exact hnew _ _ y.property
    · obtain ⟨hD,hC,hMD⟩ := hg.marks D h
      refine ⟨hD.trans subset_union_left,hC,hMD.comp hw hfirst ?_⟩
      intro z hz x
      exact hold _ hz _ (hD x.property)

theorem Growth.grown (g : Growth E S B) (hU : Rays E U) (hP : Pᴴ * P = 1) :
    Grown E U P S B := by
  induction g with
  | start _ h => exact Grown.start hU hP h
  | attach _ mem clique link ih => exact Grown.attach hU hP ih mem clique link

variable [Fintype V]

omit [DecidableEq V] in
theorem Grown.rounded (g : Grown E U P univ B) :
    Rounded C E (captured (Uᴴ * P)) := by
  obtain ⟨Ω, _, μ, σ, h⟩ := g
  refine ⟨Ω,inferInstance,μ,σ,h.nonneg,h.one,?_,fun v => h.marg _ (mem_univ v)⟩
  intro o ho v w
  exact h.proper o ho v (mem_univ _) w (mem_univ _)

/-- The resulting law rounds true complex captures for every handle rank. -/
theorem Growth.rounds (g : Growth E univ B) (C : Type) [Fintype C] [DecidableEq C] :
    Rounds C E := by
  intro I _ U P hU hP
  classical
  exact (g.grown hU hP).rounded

/-- The ordinary upper bound for every partial coloring agrees with the
dimension-free upper bound for every projection and every orthogonal
representation. The optimum itself is attained by coordinate representations. -/
theorem Growth.equality (g : Growth E univ B) (hl : ∀ v, ¬ E v v)
    (d : V → ℝ) (b : ℝ) : CaptureUpper C E d b ↔ Upper C E d b :=
  (g.rounds C).iff_upper hl d b

end P11