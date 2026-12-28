module

public import P11.Compact
public import P11.Ambient

@[expose] public section

/-! Strong rounding in rank or corank at most one. -/
open Matrix Finset Function
noncomputable section
namespace P11
variable {V I C Ω : Type} [Fintype I] [Fintype C]
  {E : V → V → Prop} {U : Matrix I V ℂ} {P : Matrix I C ℂ}

theorem Law.rank_one [Fintype Ω] {μ : Ω → ℝ} {σ : Ω → V → Option Unit}
    (h : Law E (captured (Uᴴ * P)) μ σ) (hr : Fintype.card C ≤ 1) :
    Strong E (kernel U P) μ σ := by
  intro X hc B _ _ e he
  by_cases hn : 1 < Fintype.card B
  · have hz : (((kernel U P).submatrix ((↑) : X → V) ((↑) : X → V)).submatrix e e).det = 0 := by
      let M := (Uᴴ * P).submatrix (fun i => (e i).val) id
      exact det_short_factor M Mᴴ (hr.trans_lt hn)
    rw [hz,←Complex.ofReal_zero]
    congr 1
    refine sum_eq_zero fun o _ => ?_
    rcases (h.nonneg o).eq_or_lt with ho|ho
    · simp [←ho]
    obtain ⟨i,j,hne⟩ := Fintype.one_lt_card_iff.mp hn
    have hxy := hc _ (e i).property _ (e j).property
      (fun heq => hne (he (Subtype.ext heq)))
    by_cases hi : σ o (e i).val = none
    · exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [hi,select]))
    by_cases hj : σ o (e j).val = none
    · exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [hj,select]))
    have hx : σ o (e i).val = some () := by cases hi' : σ o (e i).val <;> first | contradiction | rfl
    have hy : σ o (e j).val = some () := by cases hj' : σ o (e j).val <;> first | contradiction | rfl
    exact False.elim (h.proper o ho _ _ hxy () hx hy)
  · have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (le_of_not_gt hn)
    rcases isEmpty_or_nonempty B with hB|hB
    · simp only [Fintype.prod_empty,mul_one,h.one,Complex.ofReal_one,Matrix.det_isEmpty]
    · obtain ⟨u⟩ := nonempty_unique B
      simp only [Fintype.prod_unique,h.marg,Matrix.det_unique,
        Matrix.submatrix_apply,kernel_diag]

variable [Fintype V] [DecidableEq C]

theorem Perfect.unit_compatible (h : Perfect E)
    (hU : Rays E U) (hP : Pᴴ * P = 1) (hr : Fintype.card C ≤ 1) :
    Compatible E (kernel U P) := by
  have hs := h.stable (p:=captured (Uᴴ * P)) (fun v => (hU.box hP v).1)
    (fun _ hc => (hU.bessel hP hc).trans (by exact_mod_cast hr))
  obtain ⟨Ω,_,μ,σ,hl⟩ := hs
  exact ⟨Ω,inferInstance,μ,σ,hl.nonneg,hl.one,hl.rank_one hr⟩

theorem Perfect.rank_or_corank (h : Perfect E)
    (hU : Rays E U) (hP : Pᴴ * P = 1)
    (hr : Fintype.card C ≤ 1 ∨ Fintype.card I ≤ Fintype.card C + 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → V → Option C),
      Law E (captured (Uᴴ * P)) μ σ ∧ Strong E (kernel U P) μ σ := by
  classical
  have hc : Compatible E (kernel U P) := by
    rcases hr with h1|h1
    · exact h.unit_compatible hU hP h1
    let D := Fin (Fintype.card I - Fintype.card C)
    have hn : Fintype.card C + Fintype.card D = Fintype.card I := by
      rw [Fintype.card_fin]
      exact Nat.add_sub_of_le (columns_size hP)
    obtain ⟨Q,hq,he⟩ := strong_ambient hU hP hn
    exact he.mpr (h.unit_compatible hU hq.right (by omega))
  obtain ⟨Ω,_,μ,σ,hp,hm,hs⟩ := hc
  obtain ⟨τ,ht⟩ := hs.rounding h hp hm
  exact ⟨Ω,inferInstance,μ,τ,ht⟩

theorem Perfect.rank_one (h : Perfect E) (hr : Fintype.card C ≤ 1) : Rounds C E := by
  intro I _ U P hU hP
  obtain ⟨Ω,_,μ,σ,hl,_⟩ := h.rank_or_corank hU hP (Or.inl hr)
  exact ⟨Ω,inferInstance,μ,σ,hl⟩

end P11