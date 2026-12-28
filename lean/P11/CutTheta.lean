module

public import Mathlib.Algebra.Order.Star.Real
public import P11.ChainBox

@[expose] public section

/-!
The real handle definition of the ordinary theta body, with edges
requiring orthogonality. Its scaled coordinate cap is constructed here
directly from a finite stable set law. No theta-body identification is
assumed.
-/
noncomputable section
open Matrix Finset
namespace P11.Handle
variable {V : Type} {G : V → V → Prop} {p : V → ℝ} {k : ℕ}

def theta (G : V → V → Prop) : Set (V → ℝ) :=
  {p | ∃ (I : Type) (_ : Fintype I) (h : I → ℝ) (u : V → I → ℝ),
    h ⬝ᵥ h = 1 ∧ (∀ i, u i ⬝ᵥ u i = 1) ∧
    (∀ i j, G i j → u i ⬝ᵥ u j = 0) ∧ ∀ i, p i = (h ⬝ᵥ u i)^2}

def capped (G : V → V → Prop) (k : ℕ) : Set (V → ℝ) :=
  {p | (∀ i, p i ≤ 1) ∧ ∃ q ∈ theta G, ∀ i, p i = k*q i}

lemma upper (hp : p ∈ theta G) : p ∈ Slice.cliqueBox G 1 := by
  classical
  obtain ⟨I,_,h,u,hh,hu,he,hp⟩ := hp
  let M := vecMulVec h h
  have hM : M.PosSemidef := by simpa [M] using posSemidef_vecMulVec_self_star h
  have hid : M*M = M := by simp [M,vecMulVec_mul_vecMulVec,hh]
  have hc : (1-M).PosSemidef := by
    have hx := posSemidef_conjTranspose_mul_self (1-M)
    rw [conjTranspose_sub,conjTranspose_one,hM.isHermitian.eq,Matrix.sub_mul,one_mul,
      Matrix.mul_sub,mul_one,hid,sub_self,sub_zero] at hx
    exact hx
  have ht : M.trace = (1:ℝ) := by simpa [M,trace,vecMulVec,dotProduct] using hh
  refine Slice.raw_in_box (J:=I) (𝕜:=ℝ) ⟨M,u,hM,hc,by simpa using ht,?_,?_,?_,?_⟩
  · simpa using hu
  · simpa using he
  · intro i; rw [hp]; exact sq_nonneg _
  · intro i
    rw [hp]
    simp [M,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm (u i) h,pow_two]

#print axioms upper
end P11.Handle
