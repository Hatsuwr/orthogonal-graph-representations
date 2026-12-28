module

public import P11.Simplicial
public import P11.Field

@[expose] public section

/-! Padding every clique by its own orthogonal complement. -/
open Matrix Finset Function
open scoped Classical
noncomputable section
namespace P11

variable {𝕜 I V : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] {E : V → V → Prop} {ι : 𝕜 →+* ℂ}

abbrev Bag (E : V → V → Prop) := {S : Finset V // Clique E S}
abbrev Extra (I : Type) [Fintype I] {E : V → V → Prop} (s : Bag E) :=
  Fin (Fintype.card I - s.val.card)
abbrev Tags (I : Type) [Fintype I] (E : V → V → Prop) := Σ s : Bag E, Extra I s

def old (I : Type) [Fintype I] (E : V → V → Prop) : V → V ⊕ Tags I E := Sum.inl
def added {E : V → V → Prop} (s : Bag E) : Extra I s → V ⊕ Tags I E :=
  fun j => Sum.inr ⟨s,j⟩

def family (I : Type) [Fintype I] (E : V → V → Prop) (t : Tags I E) := t.1.val

def big (I : Type) [Fintype I] (s : Bag E) : Finset (V ⊕ Tags I E) :=
  s.val.image (old I E) ∪ univ.image (added s)

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
lemma added_inj (s : Bag E) : Injective (added (I:=I) s) :=
  fun _ _ he => sigma_mk_injective (Sum.inr.inj he)

omit [Fintype V] [DecidableEq I] in
lemma big_size (s : Bag E) (hs : s.val.card ≤ Fintype.card I) :
    (big I s).card = Fintype.card I := by
  have hd : Disjoint (s.val.image (old I E)) (univ.image (added s)) := by
    rw [disjoint_left]
    intro z ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,he⟩ := mem_image.mp hb
    simp [added,old] at he
  rw [big,card_union_of_disjoint hd, card_image_of_injective _ (show Injective (old I E) from Sum.inl_injective),
    card_image_of_injective _ (added_inj _),card_univ,Fintype.card_fin]
  omega

omit [Fintype V] [DecidableEq I] in
lemma big_clique (s : Bag E) : Clique (graft E (family I E)) (big I s) := by
  intro x hx y hy hn
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp k
    exact s.property i hi j hj (fun he => hn (congrArg _ he))
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    exact hi
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp k
    exact hj
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    exact ⟨rfl,fun he => hn (congrArg Sum.inr he)⟩

def enlarged (U : Matrix I V 𝕜) (Q : ∀ s : Bag E, Matrix I (Extra I s) 𝕜) :
    Matrix I (V ⊕ Tags I E) 𝕜 :=
  Matrix.of fun i => Sum.elim (fun v => U i v) (fun z => Q z.1 i z.2)

omit [Fintype V] in
lemma enlarged_rays {U : Matrix I V ℂ} (hU : Rays E U)
    {Q : ∀ s : Bag E, Matrix I (Extra I s) ℂ}
    (hQ : ∀ s, FramePair (restrictCols U s.val) (Q s)) :
    Rays (graft E (family I E)) (enlarged (E:=E) U Q) := by
  constructor
  · rintro (v|⟨s,i⟩)
    · exact hU.unit v
    · change ((Q s)ᴴ * Q s) i i = 1
      rw [(hQ s).right,Matrix.one_apply_eq]
  · rintro (v|⟨s,i⟩) (w|⟨t,j⟩) he
    · exact hU.orth v w he
    · have hv : v ∈ t.val := he
      exact congrArg (fun M : Matrix t.val (Extra I t) ℂ =>
        M ⟨v,hv⟩ j) (hQ t).orth
    · have hw : w ∈ s.val := he
      exact congrArg (fun M : Matrix (Extra I s) s.val ℂ =>
        M i ⟨w,hw⟩) (hQ s).symm.orth
    · have hst : s = t := Subtype.ext he.1
      subst t
      have hne : i ≠ j := fun h => he.2 (congrArg (Sigma.mk s) h)
      change ((Q s)ᴴ * Q s) i j = 0
      rw [(hQ s).right, Matrix.one_apply_ne hne]

/-- A single finite perfect extension in the original ambient dimension.
All old labels are preserved, and every old clique is covered by a new
clique of size equal to the ambient dimension. -/
theorem enlarged_exists {U : Matrix I V 𝕜} (hι : RespectsStar ι) (hg : Perfect E)
    (hU : Rays E (U.map ι)) :
    ∃ (W : Type) (_ : Fintype W) (F : W → W → Prop)
      (T : Matrix I W 𝕜) (e : V → W),
      Injective e ∧ (∀ i v, T i (e v) = U i v) ∧
      Perfect F ∧ Rays F (T.map ι) ∧
      ∀ X : Finset V, Clique E X →
        ∃ Y : Finset W, Clique F Y ∧ Y.card = Fintype.card I ∧ ∀ x ∈ X, e x ∈ Y := by
  have hc (s : Bag E) :
      (U.submatrix id ((↑) : s.val → V))ᴴ * (U.submatrix id ((↑) : s.val → V)) = 1 :=
    hι.of_iso (hU.on_clique s.property)
  have hsize (s : Bag E) : s.val.card ≤ Fintype.card I := by
    simpa only [Fintype.card_coe] using columns_size (hc s)
  have hQ (s : Bag E) : ∃ Q : Matrix I (Extra I s) 𝕜,
      FramePair (U.submatrix id ((↑) : s.val → V)) Q := by
    apply complete_frame (hc s)
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.add_sub_of_le (hsize s)
  choose Q hq using hQ
  let F := graft E (family I E)
  have hp : Perfect F := hg.graft (fun z => z.1.property)
  have hr : Rays F ((enlarged (E:=E) U Q).map ι) := by
    have he : (enlarged (E:=E) U Q).map ι =
        enlarged (E:=E) (U.map ι) (fun s => (Q s).map ι) := by
      ext i z
      cases z <;> rfl
    rw [he]
    exact enlarged_rays hU (Q := fun s => (Q s).map ι) (fun s => (hq s).map hι)
  refine ⟨V ⊕ Tags I E,inferInstance,F,_,_,Sum.inl_injective,?_,hp,hr,?_⟩
  · intros; rfl
  · intro X hX
    let s : Bag E := ⟨X,hX⟩
    exact ⟨big I s,big_clique s,big_size s (hsize _),fun _ hx =>
      mem_union_left _ (mem_image_of_mem (old I E) hx)⟩

end P11