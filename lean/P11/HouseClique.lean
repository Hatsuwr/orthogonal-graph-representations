module

public import P11.HouseRaw

@[expose] public section

/-! Necessity of clique inequalities and a converse for binary profiles on
perfect graphs. The ambient dimension is always the actual number of vertices. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {W : Type}

def Clique (G : W → W → Prop) (C : Finset W) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G i j

/-- An oversized clique, unique in the strong sense that every clique
of size greater than k equals this set. -/
def Sole (G : W → W → Prop) (k : ℕ) (T : Finset W) : Prop :=
  T.card = k+1 ∧ Clique G T ∧ ∀ C, Clique G C → k < C.card → C = T

variable [Fintype W] [DecidableEq W]
  {G : W → W → Prop} {k : ℕ} {p : W → ℝ} {𝕜 : Type} [RCLike 𝕜]

theorem clique_bound (hp : p ∈ raw 𝕜 G k) {C : Finset W} (hC : Clique G C) :
    (∑ i ∈ C, p i) ≤ (k : ℝ) := by
  classical
  obtain ⟨M,u,hM,_,ht,hu,ho,_,hv⟩ := hp
  let B : Matrix W C 𝕜 := Matrix.of fun j i => u i.val j
  have hB : Bᴴ * B = 1 := by
    ext i j
    have h : star (u i.val) ⬝ᵥ u j.val = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · simp [hij,hu]
      · rw [ite_eq_right hij]
        exact ho _ _ (hC _ i.property _ j.property (fun eq => hij (Subtype.ext eq)))
    simpa [Matrix.one_apply,Matrix.mul_apply,B,dotProduct] using h
  let P := B * Bᴴ
  have hP : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ B,hB,Matrix.mul_one]
  have hs : (Bᴴ * M * B).trace = ((∑ i ∈ C, p i : ℝ) : 𝕜) := by
    rw [trace, ← Finset.sum_attach C p,RCLike.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_assoc]
    have h := hv i.val
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,B,Matrix.of_apply,
      dotProduct,Matrix.mulVec,Pi.star_apply] using h
  rw [trace_mul_cycle Bᴴ M B] at hs
  have hp' : (P * M).trace = ((∑ i ∈ C, p i : ℝ) : 𝕜) := hs
  let R := 1-P
  have hR : R*R = R := by
    unfold R
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hPP,sub_self,sub_zero]
  have hR' : Rᴴ = R := by simp [R,hP]
  have hn := RCLike.nonneg_iff.mp (hM.conjTranspose_mul_mul_same R).trace_nonneg |>.1
  rw [hR',trace_mul_cycle R M R,hR] at hn
  unfold R at hn
  rw [Matrix.sub_mul,one_mul,trace_sub,ht,hp',map_sub,RCLike.natCast_re,
    RCLike.ofReal_re] at hn
  exact sub_nonneg.mp hn

def binary (S : Finset W) (v : W) : ℝ := if v ∈ S then 1 else 0

/-- A proper coloring into W defines orthogonal coordinate rays. Any k
colors can be used as the projection's axes. -/
theorem color_projective (𝕜 : Type) [RCLike 𝕜] (S A : Finset W)
    (c : W → W) (hc : ∀ i j, G i j → c i ≠ c j) (hA : A.card = k)
    (hm : ∀ v, c v ∈ A ↔ v ∈ S) : binary S ∈ projective 𝕜 G k := by
  let d : W → 𝕜 := fun i => if i ∈ A then 1 else 0
  let u : W → W → 𝕜 := fun i => Pi.single (c i) 1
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
    unfold binary
    split <;> norm_num
  · intro v
    by_cases h : v ∈ S
    · simp [u,Pi.star_single,M,d,binary,(hm v).mpr h,h]
    · simp [u,Pi.star_single,M,d,binary,mt (hm v).mp h,h]

/-- For an integer indicator, it suffices to color the selected and
unselected sides separately using k and n-k colors respectively. -/
theorem perfect_binary (𝕜 : Type) [RCLike 𝕜] (hG : Perfect G) (S : Finset W)
    (hk : k ≤ Fintype.card W)
    (hS : ∀ C ⊆ S, Clique G C → C.card ≤ k)
    (hT : ∀ D ⊆ univ \ S, Clique G D → D.card ≤ Fintype.card W - k) :
    binary S ∈ projective 𝕜 G k := by
  obtain ⟨C,hC,hcl,c,hc,hcc⟩ := hG S
  obtain ⟨D,hD,hdl,d,hd,hdd⟩ := hG (univ \ S)
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s := (univ : Finset W)) (by simpa using hk)
  let T := univ \ A
  have hT' : T.card = Fintype.card W - k := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ A),card_univ,hA]
  obtain ⟨ec⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card A by simpa [hA] using hS C hC hcl)
  obtain ⟨ed⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card T by simpa [hT'] using hT D hD hdl)
  have hns (i : W) (hi : i ∉ S) : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ i,hi⟩
  let g : W → W := fun i => if hi : i ∈ S then (ec ⟨c i,hc i hi⟩).val
    else (ed ⟨d i,hd i (hns i hi)⟩).val
  have hg (i : W) : g i ∈ A ↔ i ∈ S := by
    unfold g
    split
    · next hi => exact iff_of_true (ec _).property hi
    · next hi => exact iff_of_false (mem_sdiff.mp (ed _).property).2 hi
  refine color_projective 𝕜 S A g ?_ hA hg
  intro i j hij he
  have hm : i ∈ S ↔ j ∈ S := by rw [← hg,← hg j, he]
  by_cases hi : i ∈ S
  · have hj := hm.mp hi
    simp only [g,dite_eq_left hi,dite_eq_left hj] at he
    have h := ec.injective (Subtype.ext he)
    exact hcc i hi j hj hij (congrArg Subtype.val h)
  · have hj := mt hm.mpr hi
    simp only [g,dite_eq_right hi,dite_eq_right hj] at he
    have h := ed.injective (Subtype.ext he)
    exact hdd i (hns i hi) j (hns j hj) hij (congrArg Subtype.val h)

end P11.House
#print axioms P11.House.clique_bound
#print axioms P11.House.perfect_binary
