module

public import P11.Complement

@[expose] public section
open Matrix Finset Function
noncomputable section
namespace P11

variable {I V C D Ω B : Type} [Fintype I] [Fintype C] [Fintype B]

lemma det_short_factor [DecidableEq B] (A : Matrix B C ℂ) (W : Matrix C B ℂ)
    (hn : Fintype.card C < Fintype.card B) : (A * W).det = 0 := by
  apply mul_left_cancel₀ (mult_ne (C := B))
  rw [← binet,mul_zero]
  refine sum_eq_zero fun f _ => ?_
  have h : ¬ Injective f := fun hi => (not_le.mpr hn) (Fintype.card_le_of_injective f hi)
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  have hr : (W.submatrix f id) i = (W.submatrix f id) j := by
    funext k
    simp [hij]
  rw [Matrix.det_zero_of_row_eq hne hr, mul_zero]

/-- A deterministic selection meets every clique in at most |C| vertices. -/
def Obeys (C : Type) [Fintype C] (E : V → V → Prop) (z : V → Option D) :=
  ∀ S : Finset V, Clique E S → (∀ v ∈ S, select (z v) = 1) → S.card ≤ Fintype.card C

variable [Fintype Ω] {μ : Ω → ℝ} {σ : Ω → V → Option D}
  {E : V → V → Prop} {U : Matrix I V ℂ} {P : Matrix I C ℂ}

lemma Strong.obeys (h : Strong E (kernel U P) μ σ) (hp : ∀ o, 0 ≤ μ o)
    {o : Ω} (ho : 0 < μ o) : Obeys C E (σ o) := by
  classical
  intro S hc hx
  by_contra! hn
  have hz : ((kernel U P).submatrix ((↑) : S → V) ((↑) : S → V)).det = 0 := by
    let A := (Uᴴ * P).submatrix ((↑) : S → V) id
    exact det_short_factor A Aᴴ (by simpa using hn)
  have he := h S hc S id injective_id
  rw [Matrix.submatrix_id_id,hz] at he
  let f (i : Ω) := μ i * ∏ x : S, select (σ i x.val)
  have hzero : ∑ i, f i = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    exact he
  have hpos : 0 < f o := by
    unfold f
    simp [hx _ (Subtype.property _),ho]
  have hl : f o ≤ ∑ i, f i :=
    single_le_sum (f := f) (fun i _ => mul_nonneg (hp i)
      (prod_nonneg (fun _ _ => select_nonneg _))) (mem_univ o)
  exact (not_lt.mpr (hl.trans_eq hzero)) hpos

lemma Strong.marginal (h : Strong E (kernel U P) μ σ) (v : V) :
    ∑ o, μ o * select (σ o v) = captured (Uᴴ * P) v := by
  have h1 : Injective (fun _ : Unit => v) := fun _ _ _ => Subsingleton.elim _ _
  have hc (x y : Unit) (hne : x ≠ y) : E v v := False.elim (hne (Subsingleton.elim _ _))
  have he := (h.test h1 hc).single ()
  apply Complex.ofReal_injective
  exact he.trans (kernel_diag _ _ _)

omit [Fintype C] in
lemma Strong.congr {K : Matrix V V ℂ} (h : Strong E K μ σ) (hp : ∀ o, 0 ≤ μ o)
    {τ : Ω → V → Option C} (he : ∀ o, 0 < μ o → ∀ v, select (τ o v) = select (σ o v)) :
    Strong E K μ τ := by
  intro S hc B _ _ e hi
  rw [← h S hc B e hi]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  rcases (hp o).eq_or_lt with ho|ho
  · simp [←ho]
  · simp only [he o ho]

variable [Fintype V]

lemma Perfect.color (h : Perfect E) {z : V → Option D} (hs : Obeys C E z) :
    ∃ τ : V → Option C, Proper E τ ∧ ∀ v, select (τ v) = select (z v) := by
  classical
  let T := univ.filter (fun v => select (z v) = 1)
  obtain ⟨R, f,hR,hc,hf⟩ := h T
  have hcard : Fintype.card R ≤ Fintype.card C := by
    rw [Fintype.card_coe]
    exact hs R hc (fun v hv => (mem_filter.mp (hR hv)).2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let τ v := if hv : v ∈ T then some (e ⟨f v,hf.1 v hv⟩) else none
  refine ⟨τ,?_,?_⟩
  · intro v w he a hv hw
    unfold τ at hv hw
    split at hv <;> try contradiction
    split at hw <;> try contradiction
    rename_i hx hy
    exact hf.2 _ hx _ hy he (congrArg ((↑) : R → V)
      (e.injective (Option.some.inj (hv.trans hw.symm))))
  · intro v
    by_cases h : v ∈ T
    · rw [(mem_filter.mp h).2]
      simp [τ,h,select]
    · have h0 : select (z v) ≠ 1 := fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
      cases hz : z v <;> simp [τ,h,hz,select] at *

theorem Perfect.realize (h : Perfect E) (hp : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1)
    (hs : ∀ o, 0 < μ o → Obeys C E (σ o)) :
    ∃ τ : Ω → V → Option C,
      Law E (fun v => ∑ o, μ o * select (σ o v)) μ τ ∧
      ∀ o, 0 < μ o → ∀ v, select (τ o v) = select (σ o v) := by
  classical
  have hc (o : Ω) : ∃ τ : V → Option C, 0 < μ o →
      Proper E τ ∧ ∀ v, select (τ v) = select (σ o v) := by
    by_cases ho : 0 < μ o
    · obtain ⟨τ,hτ⟩ := h.color (hs o ho)
      exact ⟨τ,fun _ => hτ⟩
    · exact ⟨fun _ => none,fun h1 => False.elim (ho h1)⟩
  choose τ ht using hc
  refine ⟨τ,⟨hp,hm,fun _ ho => (ht _ ho).1,?_⟩,fun _ ho => (ht _ ho).2⟩
  intro v
  refine sum_congr rfl fun o _ => ?_
  rcases (hp o).eq_or_lt with ho|ho
  · simp [←ho]
  · rw [(ht _ ho).2 v]

theorem Strong.rounding (h : Strong E (kernel U P) μ σ) (hg : Perfect E)
    (hp : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1) :
    ∃ τ : Ω → V → Option C,
      Law E (captured (Uᴴ * P)) μ τ ∧ Strong E (kernel U P) μ τ := by
  obtain ⟨τ,ht,he⟩ := hg.realize hp hm (fun _ ho => h.obeys hp ho)
  have hz : (fun v => ∑ o, μ o * select (σ o v)) = captured (Uᴴ * P) := funext h.marginal
  rw [hz] at ht
  exact ⟨τ,ht,h.congr hp he⟩

end P11