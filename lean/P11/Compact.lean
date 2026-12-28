module

public import P11.Multicolor

@[expose] public section

/-!
# Compactness and exact fractional stable-set rounding
-/
open Finset Function
open scoped Classical
noncomputable section
namespace P11

variable {C V : Type} [Fintype C] [Fintype V]
  {E : V → V → Prop} {p : V → ℝ}

/-- A law written with one variable per partial coloring. -/
def Weights (E : V → V → Prop) (f : (V → Option C) → ℝ) :=
  (∀ s, 0 ≤ f s) ∧ (∀ s, ¬ Proper E s → f s = 0) ∧ ∑ s, f s = 1

def profile (f : (V → Option C) → ℝ) (v : V) := ∑ s, f s * select (s v)

lemma fixed_weights (C : Type) [Fintype C] (E : V → V → Prop) (p : V → ℝ) :
    Rounded C E p ↔ p ∈ profile '' {f : (V → Option C) → ℝ | Weights E f} := by
  constructor
  · rintro ⟨Ω,_,μ,σ,h⟩
    let f s := ∑ o, if σ o = s then μ o else 0
    refine ⟨f,⟨?_,?_,?_⟩,?_⟩
    · exact fun s => sum_nonneg (fun o _ => ite_nonneg (h.nonneg o) le_rfl)
    · intro s hs
      refine sum_eq_zero (fun o _ => ?_)
      split
      · rename_i he
        exact le_antisymm (le_of_not_gt (fun ho => hs (he ▸ h.proper o ho))) (h.nonneg o)
      · rfl
    · unfold f
      rw [sum_comm]
      simp [h.one]
    · ext v
      unfold profile f
      simp_rw [sum_mul]
      rw [sum_comm]
      simp [ite_mul,h.marg]
  · rintro ⟨f,hf,rfl⟩
    refine ⟨V → Option C,inferInstance,f,id,hf.1,hf.2.2,?_,fun _ => rfl⟩
    intro s hs
    exact Classical.byContradiction fun h => hs.ne' (hf.2.1 _ h)

theorem rounded_compact (C : Type) [Fintype C] (E : V → V → Prop) :
    IsCompact {p | Rounded C E p} := by
  have he : {p | Rounded C E p} = profile '' {f : (V → Option C) → ℝ | Weights E f} :=
    Set.ext fun p => fixed_weights C E p
  have hc : IsClosed {f : (V → Option C) → ℝ | Weights E f} := by
    unfold Weights
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun s => ?_) (IsClosed.inter
      (isClosed_iInter fun s => isClosed_iInter fun _ => ?_) ?_)
    · exact isClosed_le continuous_const (continuous_apply s)
    · exact isClosed_eq (continuous_apply s) continuous_const
    · apply isClosed_eq _ continuous_const
      fun_prop
  have hb : {f : (V → Option C) → ℝ | Weights E f} ⊆ Set.Icc 0 1 := by
    intro f hf
    exact ⟨hf.1, fun s =>
      (single_le_sum (f := f) (fun _ _ => hf.1 _) (mem_univ s)).trans_eq hf.2.2⟩
  rw [he]
  apply (isCompact_Icc.of_isClosed_subset hc hb).image
  unfold profile
  fun_prop

def FeasibleBox (C : Type) [Fintype C] (E : V → V → Prop) (p : V → ℝ) :=
  (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧
  ∀ T : Finset V, Clique E T → ∑ v ∈ T, p v ≤ (Fintype.card C : ℝ)

def BoxExact (C : Type) [Fintype C] (E : V → V → Prop) : Prop :=
  ∀ p, FeasibleBox C E p → Rounded C E p

def BoxInteger (C : Type) [Fintype C] (E : V → V → Prop) : Prop :=
  ∀ (n : ℕ) (m : V → ℕ), 0 < n → (∀ v, m v ≤ n) →
    (∀ T : Finset V, Clique E T → ∑ v ∈ T, m v ≤ n * Fintype.card C) →
    Rounded C E (fun v => (m v : ℝ) / n)

omit [Fintype V] in
theorem BoxExact.iff (h : BoxExact C E) (p : V → ℝ) :
    Rounded C E p ↔ FeasibleBox C E p := by
  refine ⟨?_,h p⟩
  rintro ⟨Ω,_,μ,σ,hl⟩
  exact ⟨hl.box,fun _ hc => hl.bessel hc⟩

omit [Fintype V] in
theorem BoxExact.rounds [DecidableEq C] (h : BoxExact C E) : Rounds C E := by
  intro I _ U P hU hP
  exact h _ ⟨hU.box hP,fun _ hc => hU.bessel hP hc⟩

theorem BoxInteger.exact_box (h : BoxInteger C E) : BoxExact C E := by
  rintro p ⟨hp,hs⟩
  suffices p ∈ closure {q | Rounded C E q} by
    rwa [(rounded_compact C E).isClosed.closure_eq] at this
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hel : 1 < (n:ℝ) * ε := (div_lt_iff₀ hε).mp hn
  let m (v : V) := ⌊(n:ℝ) * p v⌋₊
  have hlo (v : V) : (m v : ℝ) ≤ n * p v := Nat.floor_le (mul_nonneg hn'.le (hp v).1)
  have hhi (v : V) : (n:ℝ) * p v < m v + 1 := Nat.lt_floor_add_one _
  have hb (v : V) : m v ≤ n := by
    exact_mod_cast (hlo v).trans (mul_le_of_le_one_right hn'.le (hp v).2)
  have hm (T : Finset V) (hc : Clique E T) : ∑ v ∈ T, m v ≤ n * Fintype.card C := by
    have he : ∑ v ∈ T, (m v : ℝ) ≤ n * Fintype.card C := calc
      _ ≤ ∑ v ∈ T, (n:ℝ) * p v := sum_le_sum (fun v _ => hlo v)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (hs _ hc) hn'.le
    exact_mod_cast he
  refine ⟨_,h n m (by exact_mod_cast hn') hb hm,?_⟩
  rw [dist_pi_lt_iff hε]
  intro v
  rw [Real.dist_eq,abs_lt]
  have ha : (m v:ℝ) / n ≤ p v :=
    (div_le_iff₀ hn').mpr (by rw [mul_comm]; exact hlo _)
  have hb : p v - ε < (m v:ℝ) / n := by
    rw [lt_div_iff₀ hn']
    nlinarith only [hhi v,hel]
  constructor <;> linarith

/-- The stable-set polytope of a finite perfect graph is described by
nonnegativity and the clique bounds. -/
theorem Perfect.stable (h : Perfect E) (hp : ∀ v, 0 ≤ p v)
    (hs : ∀ T : Finset V, Clique E T → ∑ v ∈ T, p v ≤ 1) :
    Rounded Unit E p := by
  have hi : BoxInteger Unit E := by
    intro n m hn _ hc
    exact h.integer_round m n hn (fun T hT => by simpa using hc T hT)
  refine hi.exact_box p ⟨fun v => ⟨hp _,?_⟩,fun T hT => by simpa using hs _ hT⟩
  have hv : Clique E {v} := by
    intro x hx y hy hne
    exact False.elim (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
  simpa using hs _ hv

theorem Perfect.stable_iff (h : Perfect E) :
    Rounded Unit E p ↔ (∀ v, 0 ≤ p v) ∧
      ∀ T : Finset V, Clique E T → ∑ v ∈ T, p v ≤ 1 := by
  constructor
  · rintro ⟨Ω,_,μ,σ,hl⟩
    exact ⟨fun v => (hl.box v).1,fun _ hc => by simpa using hl.bessel hc⟩
  · exact fun ⟨hp,hs⟩ => h.stable hp hs

end P11