module

public import P11.WedgeOrder
public import P11.WedgeState

@[expose] public section

/-!
# Fixed ambient dimension without a vertex-count restriction

The definitions specialize definitionally to the existing raw and projective
sets when the ambient index type is the vertex type. Coordinate colorings
realize every two-sided binary pattern in precisely the given dimension.
-/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace P11
namespace Wedge

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {𝕜 : Type} [RCLike 𝕜] {E : V → V → Prop}
  {k : ℕ} {S : Finset V} {p : V → ℝ}

def feasible (E : V → V → Prop) (k : ℕ) (p : V → ℝ)
    (M : Matrix I I 𝕜) (u : V → I → 𝕜) : Prop :=
  M.PosSemidef ∧ (1-M).PosSemidef ∧ M.trace = (k : 𝕜) ∧
  (∀ v, star (u v) ⬝ᵥ u v = 1) ∧
  (∀ v w, E v w → star (u v) ⬝ᵥ u w = 0) ∧
  (∀ v, 0 ≤ p v) ∧ ∀ v, star (u v) ⬝ᵥ M *ᵥ u v = (p v : 𝕜)

def raw (I 𝕜 : Type) [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (E : V → V → Prop) (k : ℕ) : Set (V → ℝ) :=
  {p | ∃ (M : Matrix I I 𝕜) (u : V → I → 𝕜), feasible E k p M u}

def projective (I 𝕜 : Type) [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (E : V → V → Prop) (k : ℕ) : Set (V → ℝ) :=
  {p | ∃ (M : Matrix I I 𝕜) (u : V → I → 𝕜), feasible E k p M u ∧ M*M=M}

omit [Fintype V] [DecidableEq V] in
theorem projective_sub : projective I 𝕜 E k ⊆ raw I 𝕜 E k := by
  rintro p ⟨M,u,h,_⟩
  exact ⟨M,u,h⟩

omit [Fintype V] in
lemma coordinate (A : Finset I) (c : V → I)
    (hc : ∀ i j, E i j → c i ≠ c j) (hA : A.card = k)
    (hm : ∀ v, c v ∈ A ↔ v ∈ S) :
    House.binary S ∈ projective I 𝕜 E k := by
  let d : I → 𝕜 := fun i => if i ∈ A then 1 else 0
  let u : V → I → 𝕜 := fun i => Pi.single (c i) 1
  let M := Matrix.diagonal d
  have hp : M.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ if i ∈ A then (1 : 𝕜) else 0
    split <;> simp
  have hi : M*M=M := by
    unfold M
    rw [diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    unfold d
    split <;> simp
  have hn : (1-M).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1-M)
    rw [conjTranspose_sub,conjTranspose_one,hp.isHermitian.eq,Matrix.sub_mul,one_mul,
      Matrix.mul_sub,mul_one,hi,sub_self,sub_zero] at h
    exact h
  refine ⟨M,u,⟨hp,hn,?_,?_,?_,?_,?_⟩,hi⟩
  · simp [M,trace_diagonal,d,hA]
  · intro v
    simp [u,Pi.star_single]
  · intro i j h
    simp [u,Pi.star_single,hc i j h]
  · intro v
    unfold House.binary
    split <;> norm_num
  · intro v
    by_cases h : v ∈ S
    · simp [u,Pi.star_single,M,d,House.binary,(hm v).mpr h,h]
    · simp [u,Pi.star_single,M,d,House.binary,mt (hm v).mp h,h]

theorem BiPaint.realize (h : BiPaint E (Fintype.card I) k S)
    (hk : k ≤ Fintype.card I) : House.binary S ∈ projective I 𝕜 E k := by
  obtain ⟨h,hc⟩ := h
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,hb⟩ := h
  let A := Fin k
  let B := Fin (Fintype.card I - k)
  let e : (A ⊕ B) ≃ I := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
  let f : V → I := fun v => if h : v ∈ S then e (.inl (b ⟨v,h⟩))
    else e (.inr (c ⟨v,mem_compl.mpr h⟩))
  let T := (univ : Finset A).image (fun i => e (.inl i))
  apply coordinate T f
  · intro i j hij he
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · exact hb ⟨i,hi⟩ ⟨j,hj⟩ hij (by simpa [f,hi,hj] using he)
    · simp [f,hi,hj] at he
    · simp [f,hi,hj] at he
    · exact hc ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩ hij (by simpa [f,hi,hj] using he)
  · unfold T
    have hι : Function.Injective (fun i : A => e (.inl i)) := e.injective.comp Sum.inl_injective
    rw [card_image_of_injective _ hι,card_univ,Fintype.card_fin]
  · intro v
    by_cases hv : v ∈ S <;> simp [f,T,hv]

/-- Signature of the phase-product upper bound. The predicate is used as
an input to a transfer theorem, not as a premise in any graph result
after application of that bound. -/
def Envelope (E : V → V → Prop) (I C : Type) [Fintype I] [Fintype C] [DecidableEq C] :=
  ∀ (U : Matrix I V ℂ) (P : Matrix I C ℂ), Rays E U → Pᴴ * P = 1 →
    Weighted E (Fintype.card I) (Fintype.card C) (captured (Uᴴ * P))

def occupancy (U : Matrix I V ℂ) (q : I → ℝ) (v : V) :=
  ∑ i, q i * Complex.normSq (U i v)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
lemma occupancy_mix (U : Matrix I V ℂ) (p q : I → ℝ) (a b : ℝ) :
    occupancy U (a • p + b • q) = a • occupancy U p + b • occupancy U q := by
  ext v
  simp [occupancy,add_mul,mul_assoc,sum_add_distrib,mul_sum]

omit [Fintype V] [DecidableEq V] in
lemma occupancy_binary (U : Matrix I V ℂ) (T : Finset I) (v : V) :
    occupancy U (House.binary T) v = ∑ i ∈ T, Complex.normSq (U i v) := by
  simp [occupancy,House.binary]


end Wedge
end P11