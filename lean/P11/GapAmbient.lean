module

public import P11.GapRay
public import P11.GapPrefix

@[expose] public section

/-!
# Complete joins and ambient isometries of orthogonal profiles

All operations apply to the actual orthogonal-projector definition.
The number of vertices need not agree with the dimension.
-/
open Matrix Function Finset
open scoped ComplexOrder
noncomputable section
namespace P11

variable {V W I J 𝕜 : Type} {E : V → V → Prop} {G : W → W → Prop}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]
    {k l : ℕ} {p : V → ℝ} {q : W → ℝ}

def completeJoin (E : V → V → Prop) (G : W → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | Sum.inl i, Sum.inl j => E i j
  | Sum.inr i, Sum.inr j => G i j
  | _,_ => True

namespace Wedge

theorem pull_projective (hp : p ∈ projective I 𝕜 E k) (f : W → V)
    (hf : ∀ x y, G x y → E (f x) (f y)) :
    p ∘ f ∈ projective I 𝕜 G k := by
  obtain ⟨M,u,⟨hM,hc,ht,hn,he,hpos,hv⟩,hid⟩ := hp
  exact ⟨M,u ∘ f,⟨hM,hc,ht,fun _ => hn _,fun x y e => he _ _ (hf x y e),
    fun _ => hpos _,fun _ => hv _⟩,hid⟩

theorem equiv_projective (hp : p ∈ projective I 𝕜 E k) (e : J ≃ I) :
    p ∈ projective J 𝕜 E k := by
  obtain ⟨M,u,⟨hM,_,ht,hn,he,hpos,hv⟩,hid⟩ := hp
  have hm : M.submatrix e e * M.submatrix e e = M.submatrix e e := by
    rw [submatrix_mul_equiv,hid]
  obtain ⟨hA,hB⟩ := psd_of_projection (hM.isHermitian.submatrix _) hm
  have hd (x y : I → 𝕜) :
      star (x ∘ e) ⬝ᵥ (y ∘ e) = star x ⬝ᵥ y :=
    e.sum_comp (fun i => star (x i) * y i)
  refine ⟨M.submatrix e e,fun v => u v ∘ e,⟨hA,hB,?_,?_,?_,hpos,?_⟩,hm⟩
  · exact (e.sum_comp (fun i => M i i)).trans ht
  · intro v
    rw [hd,hn]
  · intro v w h
    rw [hd,he v w h]
  · intro v
    rw [submatrix_mulVec_equiv,hd,←hv]
    simp [Function.comp_assoc]

omit [DecidableEq I] [DecidableEq J] in
lemma split_dot (x y : I ⊕ J → 𝕜) :
    star x ⬝ᵥ y =
      star (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) :=
  Fintype.sum_sum_type (fun i => star (x i) * y i)

theorem join_projective (hp : p ∈ projective I 𝕜 E k)
    (hq : q ∈ projective J 𝕜 G l) :
    Sum.elim p q ∈ projective (I ⊕ J) 𝕜 (completeJoin E G) (k+l) := by
  obtain ⟨M,u,⟨hM,_,ht,hn,he,hpos,hv⟩,hid⟩ := hp
  obtain ⟨N,v,⟨hN,_,ht',hn',he',hpos',hv'⟩,hid'⟩ := hq
  let A := Matrix.fromBlocks M 0 0 N
  have ha : A.IsHermitian := by
    simp [A,IsHermitian,fromBlocks_conjTranspose,hM.isHermitian.eq,hN.isHermitian.eq]
  have hi : A * A = A := by
    simp [A,fromBlocks_multiply,hid,hid']
  obtain ⟨hA,hB⟩ := psd_of_projection ha hi
  let x : V ⊕ W → I ⊕ J → 𝕜 :=
    Sum.elim (fun i => Sum.elim (u i) 0) (fun j => Sum.elim 0 (v j))
  refine ⟨A,x,⟨hA,hB,?_,?_,?_,?_,?_⟩,hi⟩
  · simp [A,trace_fromBlocks,ht,ht']
  · rintro (i|j) <;> rw [split_dot] <;> simp [x,Function.comp_def,hn,hn']
  · rintro (i|j) (k|l) h <;> rw [split_dot]
    · simpa [x,Function.comp_def] using he i k h
    · simp [x,Function.comp_def,dotProduct]
    · simp [x,Function.comp_def,dotProduct]
    · simpa [x,Function.comp_def] using he' j l h
  · rintro (i|j)
    · exact hpos i
    · exact hpos' j
  · rintro (i|j) <;> rw [split_dot] <;>
      simp [x,A,fromBlocks_mulVec,Function.comp_def,hv,hv'] <;> simp [dotProduct]

theorem flat_projective (𝕜 : Type) [RCLike 𝕜] (J : Type) [Fintype J] [DecidableEq J] :
    (fun _ : J => (1 : ℝ)) ∈ projective J 𝕜 (· ≠ ·) (Fintype.card J) := by
  have hi : (1 : Matrix J J 𝕜) * 1 = 1 := one_mul _
  obtain ⟨hA,hB⟩ := psd_of_projection isHermitian_one hi
  refine ⟨1,fun i => Pi.single i 1,⟨hA,hB,trace_one,?_,?_,?_,?_⟩,hi⟩
  · intro i
    simp [dotProduct_single]
  · intro i j h
    simp [dotProduct_single,Ne.symm h]
  · exact fun _ => zero_le_one
  · intro i
    simp

theorem empty_projective (𝕜 : Type) [RCLike 𝕜] (J : Type) [Fintype J] [DecidableEq J] :
    (fun _ : Empty => (0 : ℝ)) ∈ projective J 𝕜 (fun _ _ => False) 0 := by
  have hi : (0 : Matrix J J 𝕜) * 0 = 0 := zero_mul _
  obtain ⟨hA,hB⟩ := psd_of_projection isHermitian_zero hi
  refine ⟨0,fun _ => 0,⟨hA,hB,?_,?_,?_,?_,?_⟩,hi⟩ <;> simp

theorem pad_projective (hp : p ∈ projective I 𝕜 E k)
    (h : Fintype.card I ≤ Fintype.card J) : p ∈ projective J 𝕜 E k := by
  let D := Fin (Fintype.card J - Fintype.card I)
  have hcard : Fintype.card J = Fintype.card (I ⊕ D) := by
    simp [D,Fintype.card_sum]
    omega
  have hg := join_projective hp (empty_projective 𝕜 D)
  exact equiv_projective (pull_projective hg Sum.inl (fun _ _ e => e))
    (Fintype.equivOfCardEq hcard)

end Wedge
end P11