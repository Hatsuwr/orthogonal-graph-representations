module

public import P11.Bounds

@[expose] public section

/-!
# Coupling many orthonormal families to a common basis

Each selected vertex comes with an occupied basis coordinate, which is
its color. Adjacent vertices within one bag are handled jointly. Adjacent
vertices in different bags are required to have disjoint coordinate support.
Every bag has its prescribed joint determinantal law.
-/
open Matrix Finset Function
noncomputable section
namespace P11

variable {V I C Ω : Type} [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype Ω]
  {E : V → V → Prop} {U : Matrix I V ℂ} {P : Matrix I C ℂ}
  {μ : Ω → ℝ} {ξ : Ω → I → Option C} {σ : Ω → V → Option C}

lemma Mark.basis (h : Mark P 1 μ ξ) (hμ : ∀ o, 0 ≤ μ o) {o : Ω} (ho : 0 < μ o) (a : C) :
    ∃ i, ξ o i = some a := by
  obtain ⟨s,π,ht⟩ := h
  let b := (π o).symm a
  cases he : s o b with
  | inl i =>
    exact ⟨i,(ht.agree o ho i).trans ((paint_some (ht.inj hμ ho) _ _ _).mpr he)⟩
  | inr i =>
    have hz : amplitude (pad (1 : Matrix I I ℂ) * P) (s o) = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero b
      intro j
      rw [submatrix_apply,he]
      simp [pad,fromRows_mul]
    have hh := ht.dist.positive hμ ho
    simp [sample,hz] at hh

def Apart (U : Matrix I V ℂ) (v w : V) := ∀ i, U i v ≠ 0 → U i w = 0

omit [Fintype I] [DecidableEq I] in
lemma Apart.symm {x y : V} (h : Apart U x y) : Apart U y x := by
  intro i hi
  exact Classical.byContradiction fun hn => hi (h _ hn)

def Across (E : V → V → Prop) (U : Matrix I V ℂ) (S T : Finset V) :=
  ∀ v ∈ S, ∀ w ∈ T, E v w ∨ E w v → Apart U v w

inductive Clusters [DecidableEq V] (E : V → V → Prop) (U : Matrix I V ℂ) :
    Finset V → Finset (Finset V) → Prop
  | empty : Clusters E U ∅ ∅
  | bag {S B T} (h : Clusters E U S B) (ht : Clique E T)
      (hd : Disjoint S T) (ha : Across E U S T) :
      Clusters E U (S ∪ T) (insert T B)

structure Anchored (E : V → V → Prop) (U : Matrix I V ℂ) (P : Matrix I C ℂ)
    (S : Finset V) (B : Finset (Finset V))
    (μ : Ω → ℝ) (ξ : Ω → I → Option C) (σ : Ω → V → Option C) : Prop where
  law : Good E U P S B μ σ
  fixed : Mark P 1 μ ξ
  witness : ∀ o, 0 < μ o → ∀ v ∈ S, ∀ a, σ o v = some a →
    ∀ i, ξ o i = some a → U i v ≠ 0

def HasBasisLaw (E : V → V → Prop) (U : Matrix I V ℂ) (P : Matrix I C ℂ)
    (S : Finset V) (B : Finset (Finset V)) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (ξ : Ω → I → Option C)
    (σ : Ω → V → Option C), Anchored E U P S B μ ξ σ

lemma HasBasisLaw.empty (hP : Pᴴ * P = 1) :
    HasBasisLaw E U P ∅ ∅ := by
  let A := pad (1 : Matrix I I ℂ) * P
  have hA : Aᴴ * A = 1 := iso_composite (pad_iso _ (by simp)) hP
  let ξ (s : C → I ⊕ I) (i : I) := paint s (Equiv.refl C) (Sum.inl i)
  refine ⟨C → I ⊕ I,inferInstance,sample A,ξ,fun _ _ => none,
    ⟨sample_nonneg _,sample_one _ hA,?_,?_,?_⟩,
    ⟨id,fun _ => Equiv.refl C,Push.id _,by intros; rfl⟩,?_⟩ <;> simp [ProperOn]

variable [DecidableEq V] {S T : Finset V} {B : Finset (Finset V)}

lemma HasBasisLaw.bag (h : HasBasisLaw E U P S B) (hU : Rays E U) (hP : Pᴴ * P = 1)
    (ht : Clique E T) (hd : Disjoint S T) (ha : Across E U S T) :
    HasBasisLaw E U P (S ∪ T) (insert T B) := by
  obtain ⟨Ω,_,μ,ξ,σ,h⟩ := h
  have hT := hU.on_clique ht
  obtain ⟨w,τ,hw,hfirst,hmark,hcross⟩ :=
    h.fixed.attach h.law.nonneg _ (by simp) hT hP
  let Z := Ω × (C → T ⊕ I)
  let γ (z : Z) (v : V) := if hv : v ∈ T then τ z ⟨v,hv⟩ else σ z.1 v
  have hnew (z : Z) (v : V) (hv : v ∈ T) : γ z v = τ z ⟨v,hv⟩ := by simp [γ,hv]
  have hold (z : Z) (v : V) (hv : v ∈ S) : γ z v = σ z.1 v := by
    simp [γ,show v ∉ T from (fun h' => disjoint_left.mp hd hv h')]
  have hfix : Mark P 1 w (ξ ∘ Prod.fst) :=
    h.fixed.comp hw hfirst (fun _ _ _ => rfl)
  have hit (z : Z) (hz : 0 < w z) (v : V) (hv : v ∈ S ∪ T)
      (a : C) (he : γ z v = some a) (i : I) (hi : ξ z.1 i = some a) : U i v ≠ 0 := by
    rcases mem_union.mp hv with hs|ht
    · rw [hold _ _ hs] at he
      exact h.witness _ (hfirst.positive hw hz) v hs a he i hi
    · rw [hnew _ _ ht] at he
      have hx := (hcross _ hz i ⟨v,ht⟩).2 _ hi he
      rw [conjTranspose_one,Matrix.one_mul] at hx
      exact hx
  refine ⟨Z,inferInstance,w,_,γ,
    ⟨hw,hfirst.total.trans h.law.one,?_,?_,?_⟩,hfix,hit⟩
  · intro z hz x hx y hy he a ax ay
    obtain ⟨i,hi⟩ := hfix.basis hw hz a
    have dx := hit _ hz x hx a ax i hi
    have dy := hit _ hz y hy a ay i hi
    rcases mem_union.mp hx with hs|ht <;> rcases mem_union.mp hy with hs'|ht'
    · rw [hold _ _ hs] at ax
      rw [hold _ _ hs'] at ay
      exact h.law.proper _ (hfirst.positive hw hz) _ hs _ hs' he _ ax ay
    · exact dy (ha x hs y ht' (Or.inl he) i dx)
    · exact dx (ha y hs' x ht (Or.inr he) i dy)
    · rw [hnew _ _ ht] at ax
      rw [hnew _ _ ht'] at ay
      have heq : x = y := congrArg Subtype.val (hmark.oneColor hw hz ax ay)
      exact hU.noLoops _ (heq ▸ he)
  · intro v hv
    rcases mem_union.mp hv with hs|ht
    · simp_rw [hold _ _ hs]
      exact (hfirst (fun o => select (σ o v))).trans (h.law.marg v hs)
    · simp_rw [hnew _ _ ht]
      exact hmark.marg hw hT hP ⟨v,ht⟩
  · intro D hD
    rcases mem_insert.mp hD with he|he
    · subst D
      exact ⟨subset_union_right,ht,hmark.comp hw (Push.id w) (fun z _ x => hnew z _ x.property)⟩
    · obtain ⟨hD,hC,hMD⟩ := h.law.marks D he
      exact ⟨hD.trans subset_union_left,hC,
        hMD.comp hw hfirst (fun z _ x => hold z _ (hD x.property))⟩

theorem Clusters.anchored (h : Clusters E U S B) (hU : Rays E U) (hP : Pᴴ * P = 1) :
    HasBasisLaw E U P S B := by
  induction h with
  | empty => exact HasBasisLaw.empty hP
  | bag _ ht hd ha ih => exact ih.bag hU hP ht hd ha

theorem Clusters.rounded [Fintype V] (h : Clusters E U univ B)
    (hU : Rays E U) (hP : Pᴴ * P = 1) : Rounded C E (captured (Uᴴ * P)) := by
  obtain ⟨Ω,_,μ,ξ,σ,hg⟩ := h.anchored hU hP
  have h0 : Grown E U P univ B := ⟨Ω,inferInstance,μ,σ,hg.law⟩
  exact h0.rounded

def IndependentRows (E : V → V → Prop) (U : Matrix I V ℂ) :=
  ∀ v w, E v w → Apart U v w

omit [Fintype I] [DecidableEq I] in
lemma IndependentRows.singletons (h : IndependentRows E U) (S : Finset V) :
    ∃ B, Clusters E U S B := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,Clusters.empty⟩
  | @insert x S hx ih =>
    obtain ⟨B,hB⟩ := ih
    have hc : Clique E {x} := by
      intro i hi j hj ne
      exact False.elim (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm))
    have hd : Disjoint S {x} := by simp [hx]
    have ha : Across E U S {x} := by
      rintro v _ w _ (he|he)
      · exact h _ _ he
      · exact (h _ _ he).symm
    exact ⟨_,by simpa using hB.bag hc hd ha⟩

omit [DecidableEq V] [DecidableEq I] in
theorem IndependentRows.rounded [Fintype V] (h : IndependentRows E U)
    (hU : Rays E U) (hP : Pᴴ * P = 1) : Rounded C E (captured (Uᴴ * P)) := by
  classical
  obtain ⟨B,hB⟩ := h.singletons univ
  exact hB.rounded hU hP

end P11