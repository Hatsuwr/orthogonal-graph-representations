module

public import P11.Complement

@[expose] public section
open Matrix Function
noncomputable section
namespace P11
variable {𝕜 I C V D : Type} [RCLike 𝕜] {ι : 𝕜 →+* ℂ}

def RespectsStar (ι : 𝕜 →+* ℂ) := ∀ z : 𝕜, ι (star z) = star (ι z)

lemma real_star : RespectsStar Complex.ofRealHom := by
  intro z
  simp

lemma complex_star : RespectsStar (RingHom.id ℂ) := by intro z; rfl

lemma RespectsStar.adj (hι : RespectsStar ι) (A : Matrix I V 𝕜) :
    (Aᴴ).map ι = (A.map ι)ᴴ := by
  ext i j
  exact hι _

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D]

omit [DecidableEq I] [Fintype C] in
lemma RespectsStar.iso (hι : RespectsStar ι) {A : Matrix I C 𝕜} (hA : Aᴴ * A = 1) :
    (A.map ι)ᴴ * A.map ι = 1 := by
  rw [← hι.adj,← Matrix.map_mul,hA,Matrix.map_one _ (map_zero ι) (map_one ι)]

omit [DecidableEq I] [Fintype C] in
lemma RespectsStar.of_iso (hι : RespectsStar ι) {A : Matrix I C 𝕜}
    (hA : (A.map ι)ᴴ * A.map ι = 1) : Aᴴ * A = 1 := by
  rw [← hι.adj,← Matrix.map_mul,← Matrix.map_one _ (map_zero ι) (map_one ι)] at hA
  ext i j
  exact ι.injective (congrArg (fun M : Matrix C C ℂ => M i j) hA)

lemma FramePair.map {A : Matrix I C 𝕜} {B : Matrix I D 𝕜}
    (h : FramePair A B) (hι : RespectsStar ι) : FramePair (A.map ι) (B.map ι) := by
  refine ⟨hι.iso h.left,hι.iso h.right,?_,?_⟩
  · rw [← hι.adj,← Matrix.map_mul,h.orth,Matrix.map_zero _ (map_zero ι)]
  · rw [← hι.adj,← hι.adj,← Matrix.map_mul,← Matrix.map_mul,
      ← Matrix.map_add _ (map_add ι),h.sum,Matrix.map_one _ (map_zero ι) (map_one ι)]

theorem RespectsStar.strong_ambient {U : Matrix I V 𝕜} {A : Matrix I C 𝕜}
    {E : V → V → Prop} (hι : RespectsStar ι) (hU : Rays E (U.map ι)) (hA : Aᴴ * A = 1)
    (hsize : Fintype.card C + Fintype.card D = Fintype.card I) :
    ∃ B : Matrix I D 𝕜, FramePair A B ∧
      (Compatible E (kernel (U.map ι) (A.map ι)) ↔
       Compatible E (kernel (U.map ι) (B.map ι))) := by
  obtain ⟨B,h⟩ := complete_frame hA hsize
  exact ⟨B,h,(h.map hι).strong_iff hU⟩

end P11
