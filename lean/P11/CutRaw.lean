module

public import P11.CutWedge

@[expose] public section

/-! Linear inequalities for actual projective profiles and contractions
in either field, with no assumption on the dimension of the ambient space. -/
noncomputable section
open Matrix Finset
namespace P11.Cut
open Phase Wedge

variable {I V 𝕜 : Type} [Fintype I] [DecidableEq I] [RCLike 𝕜]
  {E : V → V → Prop} {k : ℕ} {p : V → ℝ}

theorem transfer {D : Set (V → ℝ)} (hc : Convex ℝ D)
    (h : ∀ (Q : V → Mat (Fin k → I)) (v : Vec (Fin k → I)) (q : V → ℝ),
      Model E k q Q v → q ∈ D)
    (hp : p ∈ raw I 𝕜 E k) : p ∈ D := by
  obtain ⟨Y,q,hY,rfl,hq,ht⟩ := raw_occupancy hp
  let U := {x | occupancy Y x ∈ D}
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change occupancy Y (a • x + b • y) ∈ D
    rw [occupancy_mix]
    exact hc hx hy ha hb hab
  apply Transport.hypersimplex hq ht U hu
  intro T hT
  obtain ⟨P,hP,he⟩ := coordinate_occupancy (C:=Fin k) Y (by simpa using hT)
  change occupancy Y (House.binary T) ∈ D
  rw [←he]
  apply h (observables (Fin k) Y) (state P)
  simpa only [Fintype.card_fin] using frame_model hY hP

lemma accum_mix (L : List V) (a b : ℝ) (x y : V → ℝ) :
    accum L (a • x + b • y) = a*accum L x + b*accum L y := by
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [accum_cons,accum_cons,accum_cons,ih]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem raw_five (hp : p ∈ raw I 𝕜 E k)
    {a b c d z : V} {L₁ L₂ L₃ L₄ L₅ : List V}
    (e₁ : Pack E k L₁ a b) (e₂ : Pack E k L₂ b c) (e₃ : Pack E k L₃ c d)
    (e₄ : Pack E k L₄ d z) (e₅ : Pack E k L₅ a z) (chord : E a d) :
    p a + p b + p c + p d + p z + accum L₁ p + accum L₂ p +
      accum L₃ p + accum L₄ p + accum L₅ p ≤ 5*(k:ℝ) - 7/2 + Real.sqrt 2/2 := by
  let D := {q : V → ℝ | q a + q b + q c + q d + q z + accum L₁ q + accum L₂ q +
    accum L₃ q + accum L₄ q + accum L₅ q ≤ 5*(k:ℝ) - 7/2 + Real.sqrt 2/2}
  have hc : Convex ℝ D := by
    intro x hx y hy α β hα hβ hh
    simp only [D,Set.mem_ofPred_eq,accum_mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx hy ⊢
    linarith only [mul_le_mul_of_nonneg_left hx hα,mul_le_mul_of_nonneg_left hy hβ,
      congrArg (fun t => t * (5*(k:ℝ) - 7/2 + Real.sqrt 2/2)) hh]
  exact transfer hc (fun _ _ _ h => h.five e₁ e₂ e₃ e₄ e₅ chord) hp

#print axioms transfer
#print axioms raw_five
end P11.Cut
