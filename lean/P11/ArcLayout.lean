module

public import P11.ArcFour

@[expose] public section

/-! The two-sided clique-box certificate for every proper deletion of the
eleven-vertex graph. The K₄ order is chosen according to the absent tip. -/
open Finset Function
noncomputable section
namespace P11.Gap
open Arc Slice

variable {A : Finset V} {p : V → ℝ} {s u : ℝ} {r₄ r₅ r₉ r₁₀ : Location}

lemma arrange (hp : ∀ i, p i ∈ UnitInterval)
    (hs : s ∈ UnitInterval) (hu : u ∈ UnitInterval)
    (h₄ : r₄.1 ∈ UnitInterval) (h₅ : r₅.1 ∈ UnitInterval)
    (h₉ : r₉.1 ∈ UnitInterval) (h₁₀ : r₁₀.1 ∈ UnitInterval)
    (hlink : F₀ ⊆ A → F₁ ⊆ A → F₂ ⊆ A → s = u)
    (ht : ∀ x ∈ Time, Arc.Balanced (charge (s,false) (p 1) x +
      charge (u,true) (p 3) x + charge r₄ (p 4) x + charge r₅ (p 5) x))
    (hl : F₃ ⊆ A → ∀ x ∈ Time, Arc.Balanced (charge (s,false) (p 1) x +
      charge r₄ (p 4) x + charge r₉ (p 9) x))
    (hr : F₄ ⊆ A → ∀ x ∈ Time, Arc.Balanced (charge (s,false) (p 1) x +
      charge r₅ (p 5) x + charge r₁₀ (p 10) x)) :
    ∃ z, Covers E A p z := by
  let t := if F₂ ⊆ A then s else u
  let v := if F₁ ⊆ A then u else t
  have ht' : t ∈ UnitInterval := by unfold t; split <;> assumption
  have hv : v ∈ UnitInterval := by unfold v; split <;> assumption
  let z : V → Location := ![(v,false),(s,false),(t,true),(u,true),r₄,r₅,
    (back v (p 0),false),(back v (p 0),false),(back s (p 1),false),r₉,r₁₀]
  refine ⟨z,six ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    have hv' := back_unit hv (hp 0)
    have hs' := back_unit hs (hp 1)
    fin_cases i <;> simp only [z] <;> assumption
  · intro x hx
    simpa [T,z,add_assoc] using ht x hx
  · intro h x hx
    have he : v = t := by
      by_cases h₁ : F₁ ⊆ A
      · by_cases h₂ : F₂ ⊆ A
        · simp [v,t,h₁,h₂,hlink h h₁ h₂]
        · simp [v,t,h₁,h₂]
      · simp [v,h₁]
    simpa [F₀,z,add_assoc,he] using triple hv (hp 0) (hp 2) (hp 6) hx
  · intro h x hx
    have he : v = u := by simp [v,h]
    simpa [F₁,z,add_assoc,he] using triple hv (hp 0) (hp 3) (hp 7) hx
  · intro h x hx
    have he : t = s := by simp [t,h]
    simpa [F₂,z,add_assoc,he] using triple hs (hp 1) (hp 2) (hp 8) hx
  · intro h x hx
    simpa [F₃,z,add_assoc] using hl h x hx
  · intro h x hx
    simpa [F₄,z,add_assoc] using hr h x hx

lemma axis0 : (0 : ℝ) ∈ UnitInterval := ⟨le_rfl,zero_le_one⟩

theorem right_broken (hp : ∀ i, p i ∈ UnitInterval) (hh : ¬ F₄ ⊆ A) :
    ∃ z, Covers E A p z := by
  let s := back 0 (p 3)
  let t := back s (p 1)
  let v := back t (p 4)
  let u := back v (p 5)
  have hs : s ∈ UnitInterval := back_unit axis0 (hp _)
  have ht : t ∈ UnitInterval := back_unit hs (hp _)
  have hv : v ∈ UnitInterval := back_unit ht (hp _)
  have hu : u ∈ UnitInterval := back_unit hv (hp _)
  refine arrange (r₄:=(t,false)) (r₅:=(u,true)) (r₉:=(v,false)) (r₁₀:=(0,false))
    hp hs hs ht hu hv axis0 (fun _ _ _ => rfl) ?_ ?_ (fun h => (hh h).elim)
  · intro x hx
    exact four_chain (hp 1) (hp 3) (hp 4) (hp 5) hx
  · intro _ x hx
    exact successive hs (hp 1) (hp 4) (hp 9) hx

theorem left_broken (hp : ∀ i, p i ∈ UnitInterval) (hh : ¬ F₃ ⊆ A) :
    ∃ z, Covers E A p z := by
  let s := back 0 (p 3)
  let t := back s (p 1)
  let v := back t (p 5)
  let u := back v (p 4)
  have hs : s ∈ UnitInterval := back_unit axis0 (hp _)
  have ht : t ∈ UnitInterval := back_unit hs (hp _)
  have hv : v ∈ UnitInterval := back_unit ht (hp _)
  have hu : u ∈ UnitInterval := back_unit hv (hp _)

  refine arrange (r₄:=(u,true)) (r₅:=(t,false)) (r₉:=(0,false)) (r₁₀:=(v,false))
    hp hs hs hu ht axis0 hv (fun _ _ _ => rfl) ?_ (fun h => (hh h).elim) ?_
  · intro x hx
    rw [add_right_comm]
    exact four_chain (hp 1) (hp 3) (hp 5) (hp 4) hx
  · intro _ x hx
    exact successive hs (hp 1) (hp 5) (hp 10) hx

theorem short_broken (hp : ∀ i, p i ∈ UnitInterval) (ha : A ≠ univ)
    (h₃ : F₃ ⊆ A) (h₄ : F₄ ⊆ A) :
    ∃ z, Covers E A p z := by
  let s := back 0 (p 4)
  let t := back s (p 1)
  let v := back t (p 5)
  let u := back v (p 3)
  have hs : s ∈ UnitInterval := back_unit axis0 (hp _)
  have ht : t ∈ UnitInterval := back_unit hs (hp _)
  have hv : v ∈ UnitInterval := back_unit ht (hp _)
  have hu : u ∈ UnitInterval := back_unit hv (hp _)
  refine arrange (r₄:=(s,true)) (r₅:=(t,false)) (r₉:=(t,false)) (r₁₀:=(v,false))
    hp hs hu hs ht ht hv ?_ ?_ ?_ ?_
  · intro h₀ h₁ h₂
    have he : F₀ ∪ F₁ ∪ F₂ ∪ F₃ ∪ F₄ = univ := by decide +kernel
    have hh : univ ⊆ A := by
      rw [←he]
      exact union_subset (union_subset (union_subset (union_subset h₀ h₁) h₂) h₃) h₄
    exact (ha (Subset.antisymm (subset_univ _) hh)).elim
  · intro x hx
    rw [add_right_comm (charge (s,false) _ _),add_right_comm]
    exact four_chain (hp 1) (hp 4) (hp 5) (hp 3) hx
  · intro _ x hx
    exact triple hs (hp 1) (hp 4) (hp 9) hx
  · intro _ x hx
    exact successive hs (hp 1) (hp 5) (hp 10) hx

theorem placements (hp : ∀ i, p i ∈ UnitInterval) (ha : A ≠ univ) :
    ∃ z, Covers E A p z := by
  by_cases h₃ : F₃ ⊆ A
  · by_cases h₄ : F₄ ⊆ A
    · exact short_broken hp ha h₃ h₄
    · exact right_broken hp h₄
  · exact left_broken hp h₃

theorem induced_box {W : Type} [Fintype W] [DecidableEq W]
    (f : W → V) (hf : Injective f) (hn : ¬ Surjective f) :
    IntegralBoxes (twins E f) := by
  apply integral_of_covers perfect hf
  intro q hq _
  apply placements hq
  intro h
  apply hn
  intro i
  obtain ⟨j,_,hj⟩ := mem_image.mp (h.symm ▸ mem_univ i : i ∈ univ.image f)
  exact ⟨j,hj⟩

theorem proper_integral (A : Finset V) (ha : A ≠ univ) :
    IntegralBoxes (fun i j : A => E i.val j.val) := by
  apply induced_box (f:=@Subtype.val _ (· ∈ A)) Subtype.val_injective
  intro h
  apply ha
  apply eq_univ_of_forall
  intro i
  obtain ⟨j,rfl⟩ := h i
  exact j.property

theorem minimal (𝕜 : Type) [RCLike 𝕜] :
    ¬ OneExact 𝕜 E ∧ ¬ BothExact 𝕜 E ∧ ¬ IntegralBoxes E ∧
    (∀ A : Finset V, A ≠ univ →
      let G := fun i j : A => E i.val j.val
      IntegralBoxes G ∧ OneExact 𝕜 G ∧ BothExact 𝕜 G) := by
  have hp := projector 𝕜
  have h1 : ¬ OneExact 𝕜 E := fun h =>
    verified.outside.1 (h (Fin 4) 2 (Wedge.projective_sub hp))
  refine ⟨h1,?_,fun h => h1 (h.one _),?_⟩
  · intro h
    have hh := (h (Fin 4) 2 (by simp)).1
    exact verified.outside.2.1 _ (hh ▸ subset_convexHull ℝ _ hp)
  · intro A ha
    have hg := proper_integral A ha
    exact ⟨hg,hg.one 𝕜,hg.both 𝕜⟩

end P11.Gap