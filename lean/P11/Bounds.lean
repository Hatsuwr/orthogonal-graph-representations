module

public import P11.Strong

@[expose] public section
open Matrix Finset Function
noncomputable section
namespace P11
variable {I V C Ω : Type}

lemma select_nonneg (a : Option C) : 0 ≤ select a := by
  cases a <;> norm_num [select]

lemma select_le_one (a : Option C) : select a ≤ 1 := by
  cases a <;> norm_num [select]

lemma select_sq (a : Option C) : select a ^ 2 = select a := by
  cases a <;> norm_num [select]

lemma color_count [Fintype V] [Fintype C] (σ : V → Option C)
    (hs : ∀ v w a, σ v = some a → σ w = some a → v=w) :
    ∑ v, select (σ v) ≤ (Fintype.card C : ℝ) := by
  classical
  have he (v : V) : select (σ v) = ∑ a, (if σ v = some a then 1 else 0 : ℝ) := by
    cases hx : σ v <;> simp [select]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _a : C, (1 : ℝ) := by
      refine sum_le_sum fun a _ => ?_
      by_cases h : ∃ v, σ v = some a
      · obtain ⟨v,hv⟩ := h
        rw [sum_eq_single_of_mem v (mem_univ _)]
        · simp [hv]
        · intro w _ hw
          simp [show σ w ≠ some a from fun hh => hw (hs _ _ _ hh hv)]
      · push Not at h
        simp [h]
    _ = _ := by simp

lemma Proper.clique_bound [Fintype C] {E : V → V → Prop} {σ : V → Option C}
    (hs : Proper E σ) {X : Finset V} (hc : Clique E X) :
    ∑ v ∈ X, select (σ v) ≤ (Fintype.card C : ℝ) := by
  rw [← sum_coe_sort X (fun v => select (σ v))]
  exact color_count _ (fun v w a hv hw => Subtype.ext (by
    by_contra hn
    exact hs _ _ (hc _ v.property _ w.property hn) _ hv hw))

variable [Fintype Ω] {E : V → V → Prop} {p : V → ℝ} {μ : Ω → ℝ} {σ : Ω → V → Option C}

lemma Law.box (h : Law E p μ σ) (v : V) : 0 ≤ p v ∧ p v ≤ 1 := by
  rw [← h.marg]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (select_nonneg _), ?_⟩
  exact (sum_le_sum (fun i _ => mul_le_of_le_one_right (h.nonneg i)
    (select_le_one _))).trans_eq h.one

lemma Law.bessel [Fintype C] (h : Law E p μ σ) {X : Finset V} (hc : Clique E X) :
    ∑ v ∈ X, p v ≤ (Fintype.card C : ℝ) := by
  simp_rw [← h.marg]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, μ i * Fintype.card C := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      rcases (h.nonneg i).eq_or_lt with ha|ha
      · simp [←ha]
      · exact mul_le_mul_of_nonneg_left ((h.proper i ha).clique_bound hc) ha.le
    _ = _ := by rw [← sum_mul,h.one,one_mul]

variable [Fintype I] [Fintype C] [DecidableEq C] {U : Matrix I V ℂ} {P : Matrix I C ℂ}

lemma Rays.restrict {X : Type} {e : X → V} (hU : Rays E U) :
    Rays (fun x y => E (e x) (e y)) (cols U e) :=
  ⟨fun _ => hU.unit _,fun _ _ h => hU.orth _ _ h⟩

/-- All orthogonal captures respect the standard box and clique constraints. -/
theorem Rays.bessel (hU : Rays E U) (hP : Pᴴ * P = 1) {X : Finset V} (hX : Clique E X) :
    ∑ v ∈ X, captured (Uᴴ * P) v ≤ (Fintype.card C : ℝ) := by
  classical
  let F : X → X → Prop := fun x y => E x.val y.val
  have hf : Clique F univ := fun x _ y _ h => hX _ x.property _ y.property
    (fun he => h (Subtype.ext he))
  obtain ⟨Ω, _, ν, τ, h⟩ := (Growth.start _ hf).rounds C I (restrictCols U X) P hU.restrict hP
  rw [← sum_coe_sort X (captured (Uᴴ * P))]
  exact h.bessel hf

theorem Rays.box (hU : Rays E U) (hP : Pᴴ * P = 1) (v : V) :
    0 ≤ captured (Uᴴ * P) v ∧ captured (Uᴴ * P) v ≤ 1 := by
  let a (_ : Unit) := v
  let F : Unit → Unit → Prop := fun i j => E (a i) (a j)
  have hf : Clique F univ := fun _ _ _ _ h => False.elim (h (Subsingleton.elim _ _))
  obtain ⟨Ω, _, ν, τ, h⟩ := (Growth.start _ hf).rounds C I (cols U a) P hU.restrict hP
  exact h.box ()

end P11
