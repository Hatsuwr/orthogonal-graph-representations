module

public import P11.Factor

@[expose] public section

/-!
# Independent-support factors from scaled diagonal dominance

For each ordered off-diagonal pair, form a phase-correct rank-one term.
Both orientations are used with weight one half. The remaining nonnegative
diagonal and the inverse coordinate scaling preserve row independence.
-/
open Finset Matrix Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace SDD

variable {V : Type} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {M : Matrix V V ℂ}

def root (z : ℂ) : ℂ := (Real.sqrt ‖z‖ : ℂ)
def tail (z : ℂ) : ℂ := z / root z

lemma root_sq (z : ℂ) : root z * root z = ↑‖z‖ := by
  rw [root,←Complex.ofReal_mul,Real.mul_self_sqrt (norm_nonneg _)]

lemma root_real (z : ℂ) : conj (root z) = root z := by simp [root]

lemma root_tail (z : ℂ) : root z * tail z = z := by
  by_cases hz : z = 0
  · simp [tail,hz]
  · exact mul_div_cancel₀ z (show root z ≠ 0 from by unfold root;positivity)

lemma tail_eq (z : ℂ) : conj (tail z) * root z = conj z := by
  simpa [root_real,mul_comm] using congrArg conj (root_tail z)

lemma tail_sq (z : ℂ) : conj (tail z) * tail z = ↑‖z‖ := by
  by_cases hz : z = 0
  · simp [tail,hz]
  have hr : root z ≠ 0 := by unfold root; positivity
  apply mul_left_cancel₀ (mul_ne_zero hr hr)
  calc
    _ = conj (root z * tail z) * (root z * tail z) := by
      rw [map_mul,root_real]
      ring
    _ = _ := by
      rw [root_tail,root_sq,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
        sq,Complex.ofReal_mul]

def pair (M : Matrix V V ℂ) (i j : V) (v : V) :=
  (if i = v then root (M i j) else 0) + if j = v then tail (M i j) else 0

def cell (i j : V) (z : ℂ) : Matrix V V ℂ :=
  Matrix.of fun v w => if i = v then if j = w then z else 0 else 0

lemma conditional (p q : Prop) [Decidable p] [Decidable q] (a b : ℂ) :
    conj (if p then a else 0) * (if q then b else 0) =
      if p then (if q then conj a * b else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

omit [Fintype V] in
lemma pair_decomp (h : M.IsHermitian) (i j : V) :
    rankTerm (pair M i j) =
      (cell i i ↑‖M i j‖ + cell i j (M i j)) +
      (cell j i (M j i) + cell j j ↑‖M j i‖) := by
  ext v w
  have he : conj (M i j) = M j i := h.apply j i
  have hs : ‖M i j‖ = ‖M j i‖ := (Complex.norm_conj _).symm.trans (congrArg norm he)
  rw [rank_apply,pair,pair,map_add,add_mul,mul_add,mul_add]
  simp only [Matrix.add_apply,cell,Matrix.of_apply]
  simp only [conditional,root_real,root_sq,root_tail,tail_eq,tail_sq,he,hs]

omit [Fintype V] in
lemma pair_support (h : M.IsHermitian) (hl : ∀ i, ¬ E i i)
    (hz : ∀ i j, E i j → M i j = 0) (i j : V) :
    Factors E (rankTerm (pair M i j)) := by
  apply Factors.term
  intro v w he hv
  by_contra hw
  have hne : v ≠ w := fun e => hl _ (e ▸ he)
  have hv' : i = v ∨ j = v := Classical.byContradiction fun h =>
    hv (by simp [pair,(not_or.mp h).1,(not_or.mp h).2])
  have hw' : i = w ∨ j = w := Classical.byContradiction fun h =>
    hw (by simp [pair,(not_or.mp h).1,(not_or.mp h).2])
  have hzero : M i j = 0 := by
    rcases hv' with e|e <;> rcases hw' with f|f
    · exact False.elim (hne (e.symm.trans f))
    · rw [e,f,hz _ _ he]
    · rw [f,e,←h.apply,hz _ _ he,star_zero]
    · exact False.elim (hne (e.symm.trans f))
  exact hv (by simp [pair,hzero,root,tail])

lemma cells (M : Matrix V V ℂ) : ∑ i, ∑ j, cell i j (M i j) = M := by
  ext v w
  rw [sum_comm]
  simp [Matrix.sum_apply,cell]

lemma diag_cells (M : Matrix V V ℂ) :
    ∑ i, ∑ j, cell i i ↑‖M i j‖ =
      Matrix.diagonal (fun v => (↑(∑ j, ‖M v j‖) : ℂ)) := by
  ext v w
  rw [sum_comm]
  by_cases h : v = w
  · subst w
    simp [Matrix.sum_apply,cell,Complex.ofReal_sum]
  · simp [Matrix.sum_apply,cell,h]

omit [DecidableEq V] [Fintype V] in
lemma scale {t : ℝ} (h : Factors E M) (ht : 0 ≤ t) : Factors E ((t:ℂ) • M) := by
  obtain ⟨I,_,U,rfl,hi⟩ := h
  let c : ℂ := Real.sqrt t
  have he : star c * c = (t:ℂ) := by
    simp [c,←Complex.ofReal_mul,Real.mul_self_sqrt ht]
  refine ⟨I,inferInstance,c • U,?_,?_⟩
  · rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]
  · intro v w h i hv
    have hn : U i v ≠ 0 := fun hz => hv (by simp [hz])
    simp [hi v w h i hn]

lemma paired (h : M.IsHermitian) (hl : ∀ i, ¬ E i i)
    (hz : ∀ i j, E i j → M i j = 0) :
    Factors E (M + Matrix.diagonal (fun v => (↑(∑ j, ‖M v j‖) : ℂ))) := by
  have hs : Factors E (∑ i, ∑ j, rankTerm (pair M i j)) :=
    Factors.finite_sum _ (fun i _ => Factors.finite_sum _ (fun j _ =>
      pair_support h hl hz i j))
  let D := Matrix.diagonal (fun v => (↑(∑ j, ‖M v j‖) : ℂ))
  have h₁ := cells M
  have h₂ := diag_cells M
  have h₃ : ∑ i, ∑ j, cell j i (M j i) = M := sum_comm.trans h₁
  have h₄ : ∑ i, ∑ j, cell j j ↑‖M j i‖ = D := sum_comm.trans h₂
  have he : (↑(1/2:ℝ):ℂ) • (∑ i, ∑ j, rankTerm (pair M i j)) = M + D := by
    simp only [pair_decomp h,sum_add_distrib,h₁,h₂,h₃,h₄]
    ext v w
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,D]
    push_cast
    ring
  rw [←he]
  exact scale hs (by norm_num)

lemma diag_nonneg (hl : ∀ i, ¬ E i i) {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Factors E (Matrix.diagonal (fun i => (d i:ℂ))) := by
  let B : Matrix V V ℂ := Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))
  refine ⟨V,inferInstance,B,?_,?_⟩
  · ext i j
    rw [show B = Matrix.diagonal _ from rfl,Matrix.mul_diagonal,conjTranspose_apply]
    by_cases he : i = j
    · subst j
      simp [←Complex.ofReal_mul,Real.mul_self_sqrt (hd i)]
    · simp [he,Ne.symm he]
  · intro v w he i hi
    by_cases hn : i = w
    · subst i
      have hne : w ≠ v := fun e => hl _ (e ▸ he)
      exact False.elim (hi (by simp [B,hne]))
    · simp [B,hn]

def scaledOff (M : Matrix V V ℂ) (s : V → ℝ) : Matrix V V ℂ :=
  Matrix.of fun i j => if i = j then 0 else (s i:ℂ) * M i j * s j

omit [Fintype V] in
lemma scaled_hermitian (h : M.IsHermitian) (s : V → ℝ) : (scaledOff M s).IsHermitian := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [scaledOff]
  · simp [scaledOff,he,Ne.symm he,h.apply]
    ring

lemma scaled_sum {s : V → ℝ} (hs : ∀ i, 0 < s i) (i : V) :
    ∑ j, ‖scaledOff M s i j‖ = s i * ∑ j ∈ univ.erase i, ‖M i j‖ * s j := by
  rw [← filter_ne',sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [scaledOff]
  · simp [scaledOff,h,Ne.symm h,Real.norm_eq_abs,abs_of_pos (hs _),mul_assoc]

omit [Fintype V] in
lemma diagonal_scale (s : V → ℝ) :
    (Matrix.diagonal (fun i => (s i:ℂ)))ᴴ = Matrix.diagonal (fun i => (s i:ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [h,eq_comm]

lemma inverse_congruence {s : V → ℝ} (hs : ∀ i, 0 < s i)
    (hf : Factors E (Matrix.diagonal (fun i => (s i:ℂ)) * M *
      Matrix.diagonal (fun i => (s i:ℂ)))) : Factors E M := by
  obtain ⟨I,_,U,he,hU⟩ := hf
  let D := Matrix.diagonal (fun i => (s i:ℂ))
  let A := Matrix.diagonal (fun i => (↑((s i)⁻¹):ℂ))
  have h₁ : D * A = 1 := by
    unfold D A
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [(hs i).ne']
    · simp [h]
  have h₂ : A * D = 1 := mul_eq_one_comm.mp h₁
  have ha : Aᴴ = A := diagonal_scale _
  refine ⟨I,inferInstance,U * A,?_,?_⟩
  · rw [conjTranspose_mul,ha,←Matrix.mul_assoc,Matrix.mul_assoc A Uᴴ,←he]
    change M = A * (D * M * D) * A
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h₂,Matrix.one_mul,
      Matrix.mul_assoc,h₁,Matrix.mul_one]
  · intro v w hv i hi
    have hx : U i v ≠ 0 := fun hz => hi (by simp [A,mul_diagonal,hz])
    simp [A,mul_diagonal,hU _ _ hv i hx]

def Dominant (M : Matrix V V ℂ) (s : V → ℝ) :=
  (∀ v, 0 < s v) ∧ ∀ v, ∑ w ∈ univ.erase v, ‖M v w‖ * s w ≤ s v

theorem factor (h : M.IsHermitian) (hl : ∀ i, ¬ E i i)
    (hz : ∀ i j, E i j → M i j = 0) (hu : ∀ i, M i i = 1) {s : V → ℝ}
    (hs : Dominant M s) : Factors E M := by
  let A := scaledOff M s
  let d (i : V) := ∑ j, ‖A i j‖
  have he (i j : V) (hij : E i j) : A i j = 0 := by
    simp [A,scaledOff,hz i j hij]
  have hd (i : V) : 0 ≤ s i * s i - d i := by
    apply sub_nonneg.mpr
    unfold d A
    rw [scaled_sum hs.1]
    exact mul_le_mul_of_nonneg_left (hs.2 i) (hs.1 i).le
  have hf := (paired (scaled_hermitian h s) hl he).add (diag_nonneg hl hd)
  apply inverse_congruence hs.1
  have hid : Matrix.diagonal (fun i => (s i:ℂ)) * M * Matrix.diagonal (fun i => (s i:ℂ)) =
      (A + Matrix.diagonal (fun v => (d v:ℂ))) +
       Matrix.diagonal (fun v => (↑(s v * s v - d v) : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.add_apply]
    by_cases hij : i = j
    · subst j; simp [A,scaledOff,hu]
    · simp [A,scaledOff,hij]
  rw [hid]
  exact hf

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
  {U : Matrix I V ℂ} {P : Matrix I C ℂ}

theorem rounded (hU : Rays E U) (hP : Pᴴ * P = 1) {s : V → ℝ}
    (h : Dominant (Uᴴ * U) s) : Rounded C E (captured (Uᴴ * P)) := by
  have hg : (Uᴴ * U).IsHermitian := by unfold Matrix.IsHermitian; simp
  exact (factor hg hU.noLoops hU.orth hU.unit h).rounded hU hP

end SDD
end P11