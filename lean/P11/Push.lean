module

public import P11.Hall

@[expose] public section

/-!
# Conditional extension along a finite coupling
-/
open Finset
noncomputable section
namespace P11

variable {Ω Ω' X Y : Type} [Fintype Ω] [Fintype Ω'] [Fintype X] [Fintype Y]

def Push (μ : Ω → ℝ) (s : Ω → X) (p : X → ℝ) :=
  ∀ f : X → ℝ, ∑ i, μ i * f (s i) = ∑ x, p x * f x

omit [Fintype Y] in
lemma Push.at_point {μ : Ω → ℝ} {s : Ω → X} {p : X → ℝ}
    (h : Push μ s p) (x : X) [DecidableEq X] :
    ∑ i, (if s i = x then μ i else 0) = p x := by
  simpa [mul_ite] using h (fun j => if j=x then 1 else 0)

lemma Push.positive {μ : Ω → ℝ} {s : Ω → X} {p : X → ℝ}
    (h : Push μ s p) (hμ : ∀ i, 0 ≤ μ i) {i : Ω} (hi : 0 < μ i) :
    0 < p (s i) := by
  classical
  rw [← h.at_point (s i)]
  have ha (j : Ω) (_ : j ∈ univ) : 0 ≤ (if s j = s i then μ j else 0) := by
    split
    · exact hμ _
    · exact le_rfl
  exact lt_of_lt_of_le (by simpa using hi : 0 < (if s i=s i then μ i else 0))
    (single_le_sum ha (mem_univ i))

lemma Push.total {μ : Ω → ℝ} {s : Ω → X} {p : X → ℝ}
    (h : Push μ s p) : ∑ i, μ i = ∑ x, p x := by
  simpa using h (fun _ => 1)

lemma Push.comp {μ : Ω → ℝ} {s : Ω → X} {p : X → ℝ}
    {ν : Ω' → ℝ} {g : Ω' → Ω}
    (h : Push μ s p) (k : Push ν g μ) : Push ν (s ∘ g) p := by
  intro f
  exact (k (f ∘ s)).trans (h f)

lemma Push.id (μ : Ω → ℝ) : Push μ id μ := fun _ => rfl

variable {E : X → Y → Prop} {p : X → ℝ} {q : Y → ℝ} {f : X → Y → ℝ}

lemma Coupling.pos {x : X} {y : Y} (hf : Coupling E p q f) (h : 0 < f x y) :
    E x y := by
  by_contra hn
  exact h.ne' (hf.support x y hn)

lemma Coupling.extend {μ : Ω → ℝ} {s : Ω → X} (hf : Coupling E p q f)
    (hμ : ∀ i, 0 ≤ μ i) (hs : Push μ s p) :
    ∃ w : Ω × Y → ℝ, (∀ z, 0 ≤ w z) ∧ Push w Prod.fst μ ∧ Push w Prod.snd q ∧
      ∀ z, 0 < w z → E (s z.1) z.2 := by
  let k x y := f x y / p x
  have hp (x : X) : 0 ≤ p x := by
    rw [← hf.rows x]
    exact sum_nonneg (fun j _ => hf.nonneg x j)
  have hk (x : X) (y : Y) : p x * k x y = f x y := by
    by_cases hx : p x = 0
    · have hy : f x y = 0 := le_antisymm (by
        rw [← hx,← hf.rows x]
        exact single_le_sum (f := f x) (fun j _ => hf.nonneg x j) (mem_univ y))
        (hf.nonneg x y)
      rw [hx,zero_mul,hy]
    · unfold k
      field_simp
  let w (z : Ω × Y) := μ z.1 * k (s z.1) z.2
  have hw1 (i : Ω) : ∑ y, w (i,y) = μ i := by
    simp only [w, ← mul_sum]
    by_cases hi : μ i = 0
    · simp [hi]
    · have ha := (hs.positive hμ ((hμ i).lt_of_ne (Ne.symm hi))).ne'
      unfold k
      rw [← sum_div, show ∑ y, f (s i) y = p (s i) from hf.rows _, div_self ha, mul_one]
  have hw2 (y : Y) : ∑ i, w (i,y) = q y := by
    simp only [w]
    rw [hs (fun x => k x y)]
    simp_rw [hk]
    exact hf.cols y
  refine ⟨w, fun z => mul_nonneg (hμ _) (div_nonneg (hf.nonneg _ _) (hp _)),?_,?_,?_⟩
  · intro g
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul, hw1]
  · intro g
    rw [Fintype.sum_prod_type_right]
    simp only [← sum_mul, hw2]
  · intro z hz
    by_contra hn
    simp [w,k,hf.support _ _ hn] at hz

end P11