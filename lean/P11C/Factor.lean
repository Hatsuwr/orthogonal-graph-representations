module

public import P11C.Even
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-! A finite positive contraction gives the two complementary families
used by the cycle inequality. -/
noncomputable section
namespace P11C
open Real Finset Matrix
open scoped InnerProductSpace ComplexOrder
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]


theorem factor {P : Matrix ι ι 𝕜} (hp : P.PosSemidef) :
   ∃ A : Matrix ι ι 𝕜, Aᴴ * A = P := by
  let h := hp.isHermitian
  let U : Matrix ι ι 𝕜 := h.eigenvectorUnitary
  let f (i : ι) : 𝕜 := ↑(√(h.eigenvalues i))
  let d := diagonal f
  have hs : dᴴ = d := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [d,f,RCLike.star_def]
    · simp [d,hij,Ne.symm hij]
  have sq : d*d = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    unfold d
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [f,Function.comp_apply,←RCLike.ofReal_mul,Real.mul_self_sqrt (hp.eigenvalues_nonneg i)]
  refine ⟨d*Uᴴ,?_⟩
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hs,←Matrix.mul_assoc, Matrix.mul_assoc U d d,sq]
  have hh := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hh
  exact hh.symm

abbrev Vec (ι 𝕜 : Type*) [Fintype ι] [RCLike 𝕜] := EuclideanSpace 𝕜 ι

def act (P : Matrix ι ι 𝕜) (x : Vec ι 𝕜) : Vec ι 𝕜 := WithLp.toLp 2 (P *ᵥ x.ofLp)

omit [DecidableEq ι] in
theorem ip_factor {P A : Matrix ι ι 𝕜} (ha : Aᴴ * A = P) (x y : Vec ι 𝕜) :
    ⟪act A x,act A y⟫_𝕜 = ⟪x,act P y⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,act]
  rw [dotProduct_comm,dotProduct_comm (P *ᵥ y.ofLp),star_mulVec,←dotProduct_mulVec,mulVec_mulVec,ha]

end P11C
