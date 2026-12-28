module

public import P11.Avoid
public import P11.Growth

@[expose] public section

/-!
# Which determinantal distributions are preserved by clique growth

Every marked bag of a growth construction has its exact inclusion
probabilities. In particular, when every clique is contained in a bag this
is a strong rounding. Cross edges between two bags can form new cliques,
in which case the general marginal rounding theorem does not claim a global
clique law.
-/
open Matrix Finset Function
noncomputable section
namespace P11

variable {X C Ω I V : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [Fintype I] [DecidableEq I] [Fintype Ω]

def kernel (U : Matrix I V ℂ) (P : Matrix I C ℂ) :=
  (Uᴴ * P) * (Uᴴ * P)ᴴ

lemma Mark.inclusion {P : Matrix I C ℂ} {U : Matrix I X ℂ} {μ : Ω → ℝ}
    {σ : Ω → X → Option C} (hm : Mark P U μ σ) (hμ : ∀ o, 0 ≤ μ o)
    (hU : Uᴴ * U = 1) (hP : Pᴴ * P = 1) :
    Determinantal μ (fun o x => select (σ o x)) (kernel U P) := by
  obtain ⟨s, π, ht⟩ := hm
  let W := pad U * P
  have hW : Wᴴ * W = 1 := iso_composite (pad_iso U hU) hP
  intro B _ _ e he
  let b := fun j => (Sum.inl (e j) : X ⊕ I)
  have hb : Injective b := fun _ _ eq => he (Sum.inl.inj eq)
  let k (t : C → X ⊕ I) := ∏ j, hit t (b j)
  have htest : (∑ o, μ o * ∏ j, select (σ o (e j))) = ∑ t, sample W t * k t := by
    rw [← show ∑ o, μ o * k (s o) = ∑ t, sample W t * k t from ht.dist k]
    refine sum_congr rfl fun o _ => ?_
    rcases (hμ o).eq_or_lt with ho|ho
    · simp [←ho]
    · simp only [ht.agree o ho,selected_paint (ht.inj hμ ho)]
      rfl
  rw [htest]
  exact sample_dpp _ hW B b hb

def Strong (E : V → V → Prop) (K : Matrix V V ℂ)
    (μ : Ω → ℝ) (σ : Ω → V → Option C) : Prop :=
  ∀ X : Finset V, Clique E X →
    Determinantal μ (fun o (x : X) => select (σ o x.val))
      (K.submatrix ((↑) : X → V) ((↑) : X → V))

variable [DecidableEq V] {E : V → V → Prop} {U : Matrix I V ℂ} {P : Matrix I C ℂ}
  {B : Finset (Finset V)} {S : Finset V}

theorem Good.bag {μ : Ω → ℝ} {σ : Ω → V → Option C}
    (g : Good E U P S B μ σ) (hU : Rays E U) (hP : Pᴴ * P = 1) {Y : Finset V} (hy : Y ∈ B) :
    Determinantal μ (fun o (y : Y) => select (σ o y.val))
      ((kernel U P).submatrix ((↑) : Y → V) ((↑) : Y → V)) := by
  obtain ⟨_,hc,hm⟩ := g.marks Y hy
  exact hm.inclusion g.nonneg (hU.on_clique hc) hP

theorem Good.strong {μ : Ω → ℝ} {σ : Ω → V → Option C}
    (g : Good E U P S B μ σ) (hU : Rays E U) (hP : Pᴴ * P = 1)
    (hc : ∀ X : Finset V, Clique E X → ∃ Y ∈ B, X ⊆ Y) :
    Strong E (kernel U P) μ σ := by
  intro X hX
  obtain ⟨Y,hY,hXY⟩ := hc _ hX
  let e : X → Y := fun x => ⟨x.val,hXY x.property⟩
  have he : Injective e := fun _ _ h => Subtype.ext (congrArg ((↑) : Y → V) h)
  exact (g.bag hU hP hY).restrict he

theorem Growth.strong [Fintype V] (g : Growth E univ B)
    (hU : Rays E U) (hP : Pᴴ * P = 1)
    (hc : ∀ X : Finset V, Clique E X → ∃ Y ∈ B, X ⊆ Y) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → V → Option C),
      Law E (captured (Uᴴ * P)) μ σ ∧ Strong E (kernel U P) μ σ := by
  obtain ⟨Ω, _, μ, σ, h⟩ := g.grown hU hP
  refine ⟨Ω,inferInstance,μ,σ,⟨h.nonneg,h.one,?_,fun v => h.marg _ (mem_univ v)⟩,
    h.strong hU hP hc⟩
  intro o ho v w
  exact h.proper o ho v (mem_univ _) w (mem_univ _)

end P11