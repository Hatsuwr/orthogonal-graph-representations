module

public import P11.Cotree

@[expose] public section

/-! Extending the rank and ambient dimension by a universal clique. -/
open Matrix Finset Function
noncomputable section
namespace P11

variable {I V C Ω X Y : Type}

def plus (D : Type) (E : V → V → Prop) : V ⊕ D → V ⊕ D → Prop
  | Sum.inl v, Sum.inl w => E v w
  | Sum.inr i, Sum.inr j => i ≠ j
  | _, _ => True

variable (D : Type) [Fintype D] [DecidableEq D]

theorem Cotree.plus [Fintype V] [DecidableEq V] {E : V → V → Prop}
    (g : Cotree E univ) : Cotree (P11.plus D E) univ := by
  let f := (Sum.inl : V → V ⊕ D)
  let t := (Sum.inr : D → V ⊕ D)
  have hf : Cotree (P11.plus D E) (univ.image f) :=
    g.image _ Sum.inl_injective (fun _ _ => Iff.rfl)
  have ht : Cotree (P11.plus D E) (univ.image t) := by
    apply Cotree.block
    · intro i hi j hj hn
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      exact fun h => hn (congrArg t h)
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact fun h => h rfl
  have he : univ.image f ∪ univ.image t = univ := by
    ext i
    cases i <;> simp [f,t]
  rw [←he]
  refine Cotree.join hf ht ?_ ?_
  · refine disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    obtain ⟨j,_,hj⟩ := mem_image.mp h2
    simp [f,t] at hj
  · intro i hi j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact ⟨trivial,trivial⟩

def extendM {α : Type} [Zero α] [One α] (U : Matrix I V α) :
    Matrix (I ⊕ D) (V ⊕ D) α := Matrix.fromBlocks U 0 0 1

lemma extend_product [Fintype V] (A : Matrix I V ℂ) (B : Matrix V X ℂ) :
    extendM D A * extendM D B = extendM D (A * B) := by
  simp [extendM,Matrix.fromBlocks_multiply]

omit [Fintype D] in
lemma extend_adjoint (A : Matrix I V ℂ) : (extendM D A)ᴴ = extendM D Aᴴ := by
  simp [extendM,Matrix.fromBlocks_conjTranspose]

omit [Fintype D] in
lemma extend_cpx (A : Matrix I V ℝ) : cpx (extendM D A) = extendM D (cpx A) := by
  ext i j
  cases i <;> cases j <;> simp [extendM, cpx_apply, Matrix.one_apply, apply_ite]

lemma extend_gram [Fintype I] (A : Matrix I V ℝ) :
    (extendM D A)ᵀ * extendM D A = extendM D (Aᵀ * A) := by
  simp [extendM,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]

lemma RealRays.extend [Fintype I] {E : V → V → Prop} {U : Matrix I V ℝ}
    (hU : RealRays E U) : RealRays (plus D E) (extendM D U) := by
  constructor
  · intro v
    rw [extend_gram]
    cases v <;> simp [extendM,hU.unit]
  · intro v w e
    rw [extend_gram]
    cases v <;> cases w
    · exact hU.orth _ _ e
    · rfl
    · rfl
    · exact Matrix.one_apply_ne e

lemma extend_handle [Fintype I] [DecidableEq C] {P : Matrix I C ℝ}
    (hP : Pᵀ * P = 1) : (extendM D P)ᵀ * extendM D P = 1 := by
  rw [extend_gram,hP,extendM,fromBlocks_one]

lemma extend_kernel [Fintype I] [Fintype C] (U : Matrix I V ℂ) (P : Matrix I C ℂ) :
    kernel (extendM D U) (extendM D P) = extendM D (kernel U P) := by
  rw [kernel,extend_adjoint,extend_product,extend_adjoint,extend_product]
  rfl

def extraColors (σ : Ω → V → Option C) (o : Ω) : V ⊕ D → Option (C ⊕ D)
  | Sum.inl v => (σ o v).map Sum.inl
  | Sum.inr i => some (Sum.inr i)

theorem Law.plus [Fintype I] [Fintype C] [Fintype Ω] {E : V → V → Prop}
    {U : Matrix I V ℂ} {P : Matrix I C ℂ} {μ : Ω → ℝ} {σ : Ω → V → Option C}
    (h : Law E (captured (Uᴴ * P)) μ σ) :
    Law (P11.plus D E) (captured ((extendM D U)ᴴ * extendM D P)) μ (extraColors D σ) := by
  rw [extend_adjoint,extend_product]
  refine ⟨h.nonneg,h.one,?_,?_⟩
  · intro o ho v w e a hv hw
    cases v with
    | inl v =>
      cases w with
      | inl w =>
        cases a with
        | inl a =>
          simp [extraColors] at hv hw
          exact h.proper _ ho _ _ e a hv hw
        | inr a => simp [extraColors] at hv
      | inr w =>
        simp [extraColors] at hw
        subst a
        simp [extraColors] at hv
    | inr v =>
      simp [extraColors] at hv
      subst a
      cases w with
      | inl w => simp [extraColors] at hw
      | inr w =>
        simp [extraColors] at hw
        exact e hw.symm
  · intro v
    cases v with
    | inl v =>
      have he (o : Ω) : select (extraColors D σ o (Sum.inl v)) = select (σ o v) :=
        by cases h1 : σ o v <;> simp [extraColors,h1,select]
      simp_rw [he,h.marg]
      simp [captured,extendM,Fintype.sum_sum_type]
    | inr i =>
      simp [captured,extendM,extraColors,select,Fintype.sum_sum_type,Matrix.one_apply,
        apply_ite,h.one]

namespace Four

theorem higher_obstruction {Ω Z : Type} [Fintype Ω] {μ : Ω → ℝ}
    {σ : Ω → Vertex ⊕ D → Option Z} (hp : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1)
    (h : Strong (plus D adj)
      (kernel (cpx (extendM D rays)) (cpx (extendM D handle))) μ σ) : False := by
  rw [extend_cpx,extend_cpx,extend_kernel] at h
  exact no_strong hp hm (σ := fun o v => σ o (Sum.inl v))
    (h.induce (e := Sum.inl) Sum.inl_injective (F := adj) (fun _ _ h => h))

/-- For every finite set of new axes the graph is perfect, the rays and
orthonormal handle are real, the single-site captures have an ordinary law,
and no joint law realizes all the clique DPPs, even without properness. -/
theorem every_rank :
    Fintype.card (Bool ⊕ D) = 2 + Fintype.card D ∧
    Fintype.card (Point ⊕ D) = 4 + Fintype.card D ∧
    Cotree (plus D adj) univ ∧ Perfect (plus D adj) ∧
    RealRays (plus D adj) (extendM D rays) ∧
    (extendM D handle)ᵀ * extendM D handle = 1 ∧
    Law (plus D adj)
      (captured ((cpx (extendM D rays))ᴴ * cpx (extendM D handle))) law (extraColors D color) ∧
    ¬ (∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → Vertex ⊕ D → Option Unit),
      (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧
      Strong (plus D adj) (kernel (cpx (extendM D rays)) (cpx (extendM D handle))) μ σ) := by
  refine ⟨by simp,by simp [Point],cograph.plus D,(cograph.plus D).perfect,
    real_rays.extend D,extend_handle D real_handle,?_,?_⟩
  · rw [extend_cpx,extend_cpx]
    exact Law.plus D color_law
  · rintro ⟨Ω, _, μ, σ, hp, hm, hs⟩
    exact higher_obstruction D hp hm hs

end Four
end P11