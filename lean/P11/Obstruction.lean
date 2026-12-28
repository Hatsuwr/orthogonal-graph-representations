module

public import P11.Laws

@[expose] public section
open Finset Matrix Function
noncomputable section
namespace P11

variable {I J C Ω V X : Type} [Fintype Ω] {μ : Ω → ℝ}
  {E : V → V → Prop} {K : Matrix V V ℂ} {σ : Ω → V → Option C}

lemma Strong.test (h : Strong E K μ σ) [Fintype X] {e : X → V} (hi : Injective e)
    (hc : ∀ x y, x ≠ y → E (e x) (e y)) :
    Determinantal μ (fun o x => select (σ o (e x))) (K.submatrix e e) := by
  classical
  let T := univ.image e
  have ht : Clique E T := by
    intro i h1 j h2 hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp h1
    obtain ⟨y,_,rfl⟩ := mem_image.mp h2
    exact hc x y (fun he => hn (he ▸ rfl))
  let a : X → T := fun x => ⟨e x, mem_image_of_mem e (mem_univ x)⟩
  have ha : Injective a := fun x y he => hi (congrArg ((↑) : T → V) he)
  exact (h T ht).restrict ha

lemma Strong.induce (h : Strong E K μ σ) {e : X → V} (hi : Injective e)
    {F : X → X → Prop} (he : ∀ x y, F x y → E (e x) (e y)) :
    Strong F (K.submatrix e e) μ (fun o x => σ o (e x)) := by
  intro S hS
  have hc (i j : S) (hn : i ≠ j) : E (e i.val) (e j.val) :=
    he _ _ (hS _ i.property _ j.property (fun eq => hn (Subtype.ext eq)))
  exact h.test (e := e ∘ ((↑) : S → X)) (hi.comp Subtype.val_injective) hc

namespace Four

lemma target_nonneg (c : Setting) (u : Pair) : 0 ≤ target eta c u := by
  unfold target
  split_ifs <;> linarith [eta_lt_one,eta_gt_half]

def record (a : Vertex → Option C) : Plan :=
  (fun x => ((a (false,x,false)).isSome,(a (false,x,true)).isSome),
   fun y => ((a (true,y,false)).isSome,(a (true,y,true)).isSome))

lemma recorded (a : Vertex → Option C) (c : Setting) (p : Point) :
    bit (restrict (record a) c) p.1 p.2 = select (a (context c p)) := by
  have h (v : Vertex) : (if (a v).isSome then (1:ℝ) else 0) = select (a v) := by
    cases a v <;> rfl
  obtain ⟨x,j⟩ := p
  cases x <;> cases j <;> exact h _

/-- No support constraint is needed on σ. In particular, choosing C = Unit
represents arbitrary global subsets. -/
theorem no_strong {σ : Ω → Vertex → Option C}
    (hp : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1)
    (hd : Strong adj Four.K μ σ) : False := by
  refine no_global_law hp hm (fun o => record (σ o)) (fun c => ?_)
  apply unique_dpp hp hm
  have hh := hd.test (context_inj c) (context_adj c)
  unfold witnesses
  simp only [recorded]
  exact hh

def wholeSide (b : Bool) (v : Vertex) : Option Bool :=
  if v.1=b then some v.2.2 else none

lemma wholeSide_proper : ∀ b, Proper adj (wholeSide b) := by
  unfold Proper
  decide +kernel

theorem ordinary : Law adj (captured ((cpx rays)ᴴ * cpx handle))
    (fun _ : Bool => (1:ℝ)/2) wholeSide := by
  refine ⟨fun _ => by norm_num,by norm_num,fun b _ => wholeSide_proper b,?_⟩
  intro v
  rw [all_halves]
  cases hv : v.1 <;> norm_num [wholeSide,hv,select]

/-- Every one of the ten scenarios yielding optimal TV admits a proper
two-coloring. For one selected side use the output label. For two active
sides use the side itself. -/
def color (z : Scenario) (v : Vertex) : Option Bool :=
  if status ((strategy z).1 v.2.1, (strategy z).2 v.2.1) v.1 v.2.2 then
    some (if z.2.isSome then v.1 else v.2.2) else none

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem colorable : ∀ z, Proper adj (color z) := by
  unfold Proper
  decide +kernel

lemma color_record (z : Scenario) : record (color z) = strategy z := by
  have h (v : Vertex) :
      (color z v).isSome =
        status ((strategy z).1 v.2.1,(strategy z).2 v.2.1) v.1 v.2.2 := by
    unfold color;split <;> simp_all
  simp only [record,h,status, Bool.false_eq_true,ite_true,ite_false,Prod.mk.eta]

theorem color_law : Law adj (captured ((cpx rays)ᴴ * cpx handle)) law color := by
  refine ⟨law_nonneg,law_one,fun z _ => colorable z,?_⟩
  rintro ⟨a,b,i⟩
  rw [all_halves]
  cases a <;> cases b <;> cases i <;>
    norm_num [law,mult,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_option,color,
      strategy,status,pairSign,single,both,select]

theorem color_sharp (c : Setting) :
    tv (target eta c) (localLaw law (fun z => record (color z)) c) = delta := by
  simp_rw [color_record]
  exact attain_tv c

end Four
end P11
