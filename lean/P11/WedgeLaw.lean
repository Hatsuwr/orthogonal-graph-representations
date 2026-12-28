module

public import P11.WedgeHull

@[expose] public section

/-! A finite simultaneous red and blue law with exact inclusion marginals. -/
open Matrix Finset Function
noncomputable section
namespace P11
namespace Wedge

variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] {E : V → V → Prop} {r : V → ℕ}
  {𝕜 : Type} [RCLike 𝕜] {d k : ℕ} {p : V → ℝ}

def SubsetLaw (F : Finset V → Prop) (p : V → ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (S : Ω → Finset V),
    (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧ (∀ o, F (S o)) ∧
    ∀ v, ∑ o, (if v ∈ S o then μ o else 0) = p v

omit [Fintype V] in
theorem hull_law (F : Finset V → Prop) :
    p ∈ Slice.hull F ↔ SubsetLaw F p := by
  constructor
  · intro h
    unfold Slice.hull at h
    obtain ⟨Ω,_,μ,x,hp,hm,hx,he⟩ := mem_convexHull_iff_exists_fintype.mp h
    have hs (o : Ω) : ∃ S, F S ∧ House.binary S = x o := hx o
    choose S hS h0 using hs
    refine ⟨Ω,inferInstance,μ,S,hp,hm,hS,?_⟩
    intro v
    have hv := congrFun he v
    simpa [←h0,House.binary] using hv
  · rintro ⟨Ω,_,μ,S,hp,hm,hS,he⟩
    exact mem_convexHull_of_exists_fintype μ (fun o => House.binary (S o)) hp hm
      (fun o => ⟨S o,hS o,rfl⟩) (by ext v; simpa [House.binary] using he v)

theorem Ranked.law_iff (h : Ranked E r) (hk : k ≤ d) :
    Weighted E d k p ↔ SubsetLaw (BiPaint E d k) p :=
  (h.bipaint_iff hk).trans (hull_law _)

theorem Envelope.joint (h : Envelope E I C) (hr : Ranked E r)
    (hp : p ∈ raw I 𝕜 E (Fintype.card C)) :
    SubsetLaw (BiPaint E (Fintype.card I) (Fintype.card C)) p :=
  (hr.law_iff (raw_dim hp)).mp (weighted_iff.mpr (h.raw_upper 𝕜 hp))

omit [DecidableEq I] in
theorem Envelope.coloring (h : Envelope E I C) (hr : Ranked E r)
    {U : Matrix I V ℂ} {P : Matrix I C ℂ}
    (hU : Rays E U) (hP : Pᴴ * P = 1) :
    SubsetLaw (BiPaint E (Fintype.card I) (Fintype.card C)) (captured (Uᴴ * P)) :=
  (hr.law_iff (columns_size hP)).mp (h U P hU hP)

end Wedge
end P11