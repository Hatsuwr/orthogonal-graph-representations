module

public import P11.CutCHSH
public import P11.WedgeWord
public import P11.WedgeSpectral

@[expose] public section

/-! Every orthogonal representation and k-frame give a valid
commuting-on-edges model on alternating tensors. -/
noncomputable section
open Matrix Finset
namespace P11.Cut
open Phase Wedge
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  {P : Matrix I C ℂ} {U : Matrix I V ℂ} {E : V → V → Prop}

def observables (C : Type) [Fintype C] [DecidableEq C] (U : Matrix I V ℂ) (i : V) :=
  yes C (oneColumn U i)

omit [DecidableEq I] in
lemma axis_one (hu : Rays E U) (i : V) : (oneColumn U i)ᴴ * oneColumn U i = 1 := by
  ext a b
  cases a; cases b
  rw [Matrix.one_apply_eq]
  exact hu.unit i

omit [DecidableEq I] in
lemma axis_zero (hu : Rays E U) (i j : V) (hij : E i j) :
    (oneColumn U i)ᴴ * oneColumn U j = 0 := by
  ext a b
  cases a; cases b
  exact hu.orth i j hij

lemma axis_comm (hu : Rays E U) {i j : V} (hij : E i j) :
    observables C U i * observables C U j = observables C U j * observables C U i := by
  let x := oneColumn U i
  let y := oneColumn U j
  have hR : (reflect x)ᴴ * reflect x = 1 := by
    rw [reflect_adj,reflect_sq (axis_one hu i)]
  have hr : reflect x * y = y := by
    have hz : xᴴ*y = 0 := axis_zero hu i j hij
    simp only [reflect,Matrix.sub_mul,Matrix.mul_assoc,hz,Matrix.mul_zero,sub_zero,Matrix.one_mul]
  have hc := gate_lift (C:=C) hR y true
  rw [hr] at hc
  change yes C y * lift C (reflect x) = lift C (reflect x) * yes C y at hc
  change yes C x * yes C y = yes C y * yes C x
  rw [show yes C x = (2:ℂ)⁻¹ • (1 - lift C (reflect x)) from rfl,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,hc]

lemma killed (hu : Rays E U) (P : Matrix I C ℂ) (L : List V) (hc : L.Pairwise E)
    (hk : Fintype.card C < L.length) : (L.map (observables C U)).prod *ᵥ state P = 0 := by
  let l := L.map fun i => (oneColumn U i,true)
  have hp : l.Pairwise (fun a b => a.1ᴴ * b.1 = (0 : Matrix Unit Unit ℂ)) :=
    List.pairwise_map.mpr (hc.imp (fun {i j} hij => axis_zero hu i j hij))
  have hn : ∀ a ∈ l, a.1ᴴ * a.1 = 1 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact axis_one hu i
  have h : (l.filter Prod.snd).length = L.length := by
    simp [l,List.filter_map,Function.comp_def]
  have he := word_zero (C:=C) hp hn (Or.inl (hk.trans_eq h.symm))
  simp only [l,List.map_map,Function.comp_def,gate,↓reduceIte] at he
  rw [← anti_state P,mulVec_mulVec]
  change ((L.map (fun i => yes C (oneColumn U i))).prod * anti C I) *ᵥ state P = _
  rw [he,zero_mulVec]

theorem frame_model (hu : Rays E U) (hp : Pᴴ * P = 1) :
    Model E (Fintype.card C) (captured (Uᴴ * P)) (observables C U) (state P) := by
  refine ⟨fun _ => yes_adj _,fun i => yes_sq (axis_one hu i),
    fun _ _ hij => axis_comm hu hij,state_energy hp,?_,killed hu P⟩
  intro i
  rw [ip,observables,ray_marginal hp,Complex.ofReal_re]

#print axioms frame_model
end P11.Cut
