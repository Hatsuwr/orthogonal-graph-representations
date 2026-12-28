module

public import P11.Sample

@[expose] public section

/-!
# The weighted packing problem and its orthogonal relaxation

A discarded label receives none. A retained label receives one of C colors.
We work with arbitrary loopless adjacency relations. Symmetric relations
recover undirected graphs. U has one column per label, P one column per
orthonormal direction in the handle. The actual projector is PP*.
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11

variable {I V C Ω : Type}

def select : Option C → ℝ
  | none => 0
  | some _ => 1

def Proper (E : V → V → Prop) (σ : V → Option C) : Prop :=
  ∀ v w, E v w → ∀ a, σ v = some a → σ w = some a → False

def value [Fintype V] (d : V → ℝ) (σ : V → Option C) : ℝ :=
  ∑ v, d v * select (σ v)

def Upper (C : Type) [Fintype V] (E : V → V → Prop) (d : V → ℝ) (b : ℝ) : Prop :=
  ∀ σ : V → Option C, Proper E σ → value d σ ≤ b

structure Rays [Fintype I] (E : V → V → Prop) (U : Matrix I V ℂ) : Prop where
  unit : ∀ v, (Uᴴ * U) v v = 1
  orth : ∀ v w, E v w → (Uᴴ * U) v w = 0

def CaptureUpper (C : Type) [Fintype C] [DecidableEq C] [Fintype V]
    (E : V → V → Prop) (d : V → ℝ) (b : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (U : Matrix I V ℂ) (P : Matrix I C ℂ),
    Rays E U → Pᴴ * P = 1 → ∑ v, d v * captured (Uᴴ * P) v ≤ b

structure Law [Fintype Ω] (E : V → V → Prop) (p : V → ℝ)
    (μ : Ω → ℝ) (σ : Ω → V → Option C) : Prop where
  nonneg : ∀ a, 0 ≤ μ a
  one : ∑ a, μ a = 1
  proper : ∀ a, 0 < μ a → Proper E (σ a)
  marg : ∀ v, ∑ a, μ a * select (σ a v) = p v

/-- Existence of a finite probability space supporting a proper partial
coloring with exactly the prescribed one-coordinate marginals. -/
def Rounded (C : Type) (E : V → V → Prop) (p : V → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → V → Option C), Law E p μ σ

def Rounds (C : Type) [Fintype C] [DecidableEq C] (E : V → V → Prop) : Prop :=
  ∀ (I : Type) [Fintype I] (U : Matrix I V ℂ) (P : Matrix I C ℂ),
    Rays E U → Pᴴ * P = 1 → Rounded C E (captured (Uᴴ * P))

lemma Rounded.bound [Fintype V] {E : V → V → Prop} {p d : V → ℝ} {b : ℝ}
    (h : Rounded C E p) (hu : Upper C E d b) :
    ∑ v, d v * p v ≤ b := by
  obtain ⟨Ω, _, μ, σ, hL⟩ := h
  have he : ∑ v, d v * p v = ∑ a, μ a * value d (σ a) := by
    simp_rw [← hL.marg, value, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
    ring
  rw [he]
  calc
    _ ≤ ∑ a, μ a * b := by
      refine sum_le_sum fun a _ => ?_
      rcases (hL.nonneg a).eq_or_lt with ha|ha
      · simp [← ha]
      · exact mul_le_mul_of_nonneg_left (hu _ (hL.proper a ha)) ha.le
    _ = b := by rw [← Finset.sum_mul, hL.one, one_mul]

lemma Upper.of_rounding [Fintype V] [Fintype C] [DecidableEq C]
    {E : V → V → Prop} {d : V → ℝ} {b : ℝ} (h : Rounds C E)
    (hu : Upper C E d b) : CaptureUpper C E d b := by
  intro I _ U P hU hP
  exact (h I U P hU hP).bound hu

/-- A single unit coordinate for each column. -/
def atoms [DecidableEq I] (a : V → I) : Matrix I V ℂ :=
  Matrix.of fun i v => if i = a v then 1 else 0

lemma atoms_dot [Fintype I] [DecidableEq I] {X : Type} (a : V → I) (b : X → I)
    (v : V) (x : X) : ((atoms a)ᴴ * atoms b) v x = if a v = b x then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (a v) (mem_univ _)]
  · simp [atoms]
  · intro i _ h
    simp [atoms,h]

def vertexCoord (σ : V → Option C) (v : V) : C ⊕ V :=
  match σ v with
  | none => Sum.inr v
  | some a => Sum.inl a

lemma coloring_witness [Fintype V] [Fintype C] [DecidableEq C]
    {E : V → V → Prop} (hl : ∀ v, ¬ E v v)
    (σ : V → Option C) (hs : Proper E σ) :
    ∃ (U : Matrix (C ⊕ V) V ℂ) (P : Matrix (C ⊕ V) C ℂ),
      Rays E U ∧ Pᴴ * P = 1 ∧ ∀ v, captured (Uᴴ * P) v = select (σ v) := by
  classical
  refine ⟨atoms (vertexCoord σ), atoms Sum.inl, ⟨?_,?_⟩, ?_, ?_⟩
  · intro v
    simp [atoms_dot]
  · intro v w hvw
    have hn : vertexCoord σ v ≠ vertexCoord σ w := by
      unfold vertexCoord
      cases hx : σ v <;> cases hy : σ w <;> simp
      · exact fun h => hl _ (h ▸ hvw)
      · intro h
        subst_vars
        exact hs _ _ hvw _ hx hy
    simp [atoms_dot, hn]
  · ext i j
    simp [atoms_dot, Matrix.one_apply]
  · intro v
    cases hx : σ v with
    | none => simp [captured, atoms_dot, vertexCoord, hx, select]
    | some a =>
      unfold captured
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp [atoms_dot,vertexCoord,hx,select]
      · intro i _ h
        simp [atoms_dot,vertexCoord,hx,Ne.symm h]

theorem CaptureUpper.to_upper [Fintype V] [Fintype C] [DecidableEq C]
    {E : V → V → Prop} {d : V → ℝ} {b : ℝ}
    (hu : CaptureUpper C E d b) (hl : ∀ v, ¬ E v v) :
    Upper C E d b := by
  intro σ hs
  obtain ⟨U,P,hU,hP,hc⟩ := coloring_witness hl σ hs
  simpa only [hc,value] using hu _ U P hU hP

/-- Equality of all supporting bounds, valid for signed weights as well. -/
theorem Rounds.iff_upper [Fintype V] [Fintype C] [DecidableEq C]
    {E : V → V → Prop} (h : Rounds C E) (hl : ∀ v, ¬ E v v)
    (d : V → ℝ) (b : ℝ) :
    CaptureUpper C E d b ↔ Upper C E d b :=
  ⟨fun hu => hu.to_upper hl,fun hu => hu.of_rounding h⟩

theorem Rounds.common_max [Fintype V] [Fintype C] [DecidableEq C]
    {E : V → V → Prop} (h : Rounds C E) (hl : ∀ v, ¬ E v v) (d : V → ℝ) :
    ∃ (σ : V → Option C) (U : Matrix (C ⊕ V) V ℂ) (P : Matrix (C ⊕ V) C ℂ),
      Proper E σ ∧ Rays E U ∧ Pᴴ * P = 1 ∧
      value d σ = ∑ v, d v * captured (Uᴴ * P) v ∧
      Upper C E d (value d σ) ∧ CaptureUpper C E d (value d σ) := by
  classical
  let s := univ.filter (fun σ : V → Option C => Proper E σ)
  have hn : s.Nonempty :=
    ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _,by simp [Proper]⟩⟩
  obtain ⟨σ,hσ,hm⟩ := exists_max_image s (value d) hn
  have hp := (mem_filter.mp hσ).2
  have hu : Upper C E d (value d σ) := fun τ hτ => hm τ (mem_filter.mpr ⟨mem_univ _,hτ⟩)
  obtain ⟨U,P,hU,hP,hc⟩ := coloring_witness hl σ hp
  refine ⟨σ,U,P,hp,hU,hP,?_,hu,hu.of_rounding h⟩
  simp only [hc,value]

end P11