module

public import P11.Eliminate

@[expose] public section
open Matrix Finset
noncomputable section
namespace P11

variable {I V C J : Type}

def cpx (U : Matrix I V ℝ) : Matrix I V ℂ := U.map Complex.ofReal
lemma cpx_apply (U : Matrix I V ℝ) (i : I) (v : V) : cpx U i v = U i v := rfl

lemma cpx_mul [Fintype V] (U : Matrix I V ℝ) (P : Matrix V C ℝ) :
    cpx U * cpx P = cpx (U * P) := by
  ext i j
  simp only [Matrix.mul_apply,cpx_apply,Complex.ofReal_sum,Complex.ofReal_mul]

lemma cpx_adj (U : Matrix I V ℝ) : (cpx U)ᴴ = cpx (Uᵀ) := by
  ext i j
  simp [cpx_apply]

lemma cpx_one [DecidableEq I] : cpx (1 : Matrix I I ℝ) = 1 := by
  ext i j
  simp [cpx_apply,Matrix.one_apply,apply_ite]

structure RealRays [Fintype I] (E : V → V → Prop) (A : Matrix I V ℝ) : Prop where
  unit : ∀ v, (Aᵀ * A) v v = 1
  orth : ∀ v w, E v w → (Aᵀ * A) v w = 0

lemma RealRays.lift [Fintype I] {E : V → V → Prop} {U : Matrix I V ℝ}
    (hU : RealRays E U) : Rays E (cpx U) := by
  constructor
  · intro v
    rw [cpx_adj,cpx_mul,cpx_apply,hU.unit,Complex.ofReal_one]
  · intro v w hvw
    rw [cpx_adj,cpx_mul,cpx_apply,hU.orth v w hvw,Complex.ofReal_zero]

def capturedR [Fintype C] (W : Matrix V C ℝ) (v : V) : ℝ := ∑ i, (W v i)^2

lemma cpx_captured [Fintype C] (W : Matrix V C ℝ) (v : V) :
    captured (cpx W) v = capturedR W v := by
  simp [captured,capturedR,cpx_apply,Complex.normSq_ofReal,sq]

lemma cpx_handle [Fintype I] [DecidableEq C] {P : Matrix I C ℝ} (hP : Pᵀ * P = 1) :
    (cpx P)ᴴ * cpx P = 1 := by rw [cpx_adj,cpx_mul,hP,cpx_one]

lemma cpx_kernel [Fintype I] [Fintype C] (U : Matrix I V ℝ) (P : Matrix I C ℝ) :
    kernel (cpx U) (cpx P) = cpx ((Uᵀ * P) * (Uᵀ * P)ᵀ) := by
  rw [kernel,cpx_adj,cpx_mul,cpx_adj,cpx_mul]

def RealUpper (C : Type) [Fintype C] [DecidableEq C] [Fintype V]
    (E : V → V → Prop) (d : V → ℝ) (b : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (U : Matrix I V ℝ) (P : Matrix I C ℝ),
    RealRays E U → Pᵀ * P = 1 → ∑ v, d v * capturedR (Uᵀ * P) v ≤ b

variable [Fintype V] [Fintype C] [DecidableEq C] {E : V → V → Prop} {d : V → ℝ} {b : ℝ}

theorem CaptureUpper.real (h : CaptureUpper C E d b) : RealUpper C E d b := by
  intro I _ U P hU hP
  have hu := h I _ _ (RealRays.lift hU) (cpx_handle hP)
  simp_rw [cpx_adj,cpx_mul,cpx_captured] at hu
  exact hu

def realAtoms [DecidableEq I] (a : V → I) : Matrix I V ℝ :=
  Matrix.of fun i v => if i = a v then 1 else 0

omit [Fintype V] in
lemma realAtoms_dot [Fintype I] [DecidableEq I] {X : Type} (a : V → I) (b : X → I)
    (v : V) (x : X) : ((realAtoms a)ᵀ * realAtoms b) v x = if a v = b x then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (a v) (mem_univ _)]
  · simp [realAtoms]
  · intro i _ h
    simp [realAtoms,h]

lemma coloring_witness_real (hl : ∀ v, ¬ E v v)
    (σ : V → Option C) (hs : Proper E σ) :
    ∃ (U : Matrix (C ⊕ V) V ℝ) (P : Matrix (C ⊕ V) C ℝ),
      RealRays E U ∧ Pᵀ * P = 1 ∧ ∀ v, capturedR (Uᵀ * P) v = select (σ v) := by
  classical
  refine ⟨realAtoms (vertexCoord σ), realAtoms Sum.inl, ⟨?_,?_⟩, ?_, ?_⟩
  · intro v
    simp [realAtoms_dot]
  · intro v w hvw
    have hn : vertexCoord σ v ≠ vertexCoord σ w := by
      unfold vertexCoord
      cases hx : σ v <;> cases hy : σ w <;> simp
      · exact fun h => hl _ (h ▸ hvw)
      · intro h
        subst_vars
        exact hs _ _ hvw _ hx hy
    simp [realAtoms_dot, hn]
  · ext i j
    simp [realAtoms_dot, Matrix.one_apply]
  · intro v
    cases hx : σ v with
    | none => simp [capturedR,realAtoms_dot,vertexCoord,hx,select]
    | some a =>
      unfold capturedR
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp [realAtoms_dot,vertexCoord,hx,select]
      · intro i _ h
        simp [realAtoms_dot,vertexCoord,hx,Ne.symm h]

theorem RealUpper.to_upper (h : RealUpper C E d b) (hl : ∀ v, ¬ E v v) :
    Upper C E d b := by
  intro σ hs
  obtain ⟨U,P,hU,hP,hc⟩ := coloring_witness_real hl σ hs
  simpa only [hc,value] using h _ U P hU hP

theorem Rounds.iff_real (h : Rounds C E) (hl : ∀ v, ¬ E v v)
    (d : V → ℝ) (b : ℝ) : RealUpper C E d b ↔ Upper C E d b :=
  ⟨fun hu => hu.to_upper hl,fun hu => (hu.of_rounding h).real⟩

end P11
