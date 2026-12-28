module

public import P11.GapCoordinates
public import P11.GapOut
public import P11.WedgePhase

@[expose] public section

/-!
# Failure of rounding and strong clique laws on the same instances

A witness profile separates the exact frame formulation as well.
Any compatible law on all cliques would entail an ordinary proper
partial coloring law, by perfectness.
-/
open Matrix Finset Function
noncomputable section
namespace P11
open Wedge

variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] {E : V → V → Prop} {k b : ℕ}
  {p : V → ℝ} {w : V → ℕ} {g : ℝ}

omit [DecidableEq C] in
theorem Proper.paint {σ : V → Option C} (h : Proper E σ) (hc : Fintype.card C = k) :
    ∃ S, Slice.Paint E k S ∧ (fun i => select (σ i)) = House.binary S := by
  let S := univ.filter (fun i => (σ i).isSome)
  let x (i : S) := (σ i).get (mem_filter.mp i.property).2
  let f := Fintype.equivFinOfCardEq hc
  refine ⟨S,⟨f ∘ x,?_⟩,?_⟩
  · intro i j he hij
    have hx (v : S) : σ v = some (x v) := (Option.some_get _).symm
    exact h _ _ he (x i) (hx i) ((hx j).trans (congrArg some (f.injective hij).symm))
  · ext i
    cases he : σ i <;> simp [S,House.binary,select,he]

namespace GapWitness

variable (h : GapWitness E k p w b g)
include h

omit [DecidableEq C] in
theorem partial_upper (hc : Fintype.card C = k) :
    Upper C E (fun i => (w i : ℝ)) b := by
  intro σ hσ
  obtain ⟨S,hS,hs⟩ := hσ.paint hc
  change score (fun i => (w i : ℝ)) (fun i => select (σ i)) ≤ _
  rw [hs,score_binary]
  exact_mod_cast h.upper S hS

omit [DecidableEq C] in
theorem no_rounding (hc : Fintype.card C = k) : ¬ Rounded C E p := by
  intro hp
  have hb := hp.bound (h.partial_upper hc)
  change score (fun i => (w i : ℝ)) p ≤ _ at hb
  linarith only [hb,h.evaluation,h.strict]

theorem no_frame_bound (hc : Fintype.card C = k) :
    ¬ CaptureUpper C E (fun i => (w i : ℝ)) b := by
  intro hu
  have hp := h.actual (Fin (k+2)) ℂ (by simp)
  rw [←hc] at hp
  obtain ⟨U,P,hU,hP,he⟩ := projective_frame hp
  have hb := hu _ _ _ hU hP
  rw [he] at hb
  change score (fun i => (w i : ℝ)) p ≤ _ at hb
  linarith only [hb,h.evaluation,h.strict]

theorem no_rounds (hc : Fintype.card C = k) : ¬ Rounds C E :=
  fun hs => h.no_frame_bound hc (Upper.of_rounding hs (h.partial_upper hc))

theorem exact_frames (hc : Fintype.card C = k) (hd : k+2 ≤ Fintype.card I) :
    ∃ (U : Matrix I V ℂ) (P : Matrix I C ℂ), Rays E U ∧ Pᴴ * P = 1 ∧
      captured (Uᴴ * P) = p ∧ ¬ Compatible E (kernel U P) := by
  have hp := h.actual I ℂ hd
  rw [←hc] at hp
  obtain ⟨U,P,hU,hP,he⟩ := projective_frame hp
  refine ⟨U,P,hU,hP,he,?_⟩
  rintro ⟨Ω,_,μ,σ,hn,hm,hσ⟩
  obtain ⟨τ,ht,_⟩ := hσ.rounding h.perfect hn hm
  rw [he] at ht
  exact h.no_rounding hc ⟨Ω,inferInstance,μ,τ,ht⟩

theorem not_ranked (r : V → ℕ) : ¬ Ranked E r := by
  intro hr
  have hp := h.actual (Fin (k+2)) ℂ (by simp)
  exact h.no_law.2.1 _ (hr.contraction_law (projective_sub hp))

end GapWitness
end P11
