module

public import P11.WedgeRows

@[expose] public section

/-! Simultaneous coordinate chart and counting for orthogonal lists. -/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def array (l : List (Matrix I Unit ℂ × Bool)) : Matrix I (Fin l.length) ℂ :=
  Matrix.of fun i j => (l.get j).1 i ()

omit [DecidableEq I] in
lemma array_iso {l : List (Matrix I Unit ℂ × Bool)}
    (hp : l.Pairwise (fun (a b : Matrix I Unit ℂ × Bool) => a.1ᴴ * b.1 = (0 : Matrix Unit Unit ℂ)))
    (hu : ∀ a ∈ l, a.1ᴴ * a.1 = 1) : (array l)ᴴ * array l = 1 := by
  ext i j
  change ((l.get i).1ᴴ * (l.get j).1) () () = _
  rcases lt_trichotomy i j with h|h|h
  · have he : (l.get i).1ᴴ * (l.get j).1 = 0 :=
      List.pairwise_iff_get.mp hp _ _ h
    rw [he,Matrix.one_apply_ne h.ne];rfl
  · subst j
    rw [hu _ (List.get_mem _ _),Matrix.one_apply_eq,Matrix.one_apply_eq]
  · have he : (l.get j).1ᴴ * (l.get i).1 = 0 :=
      List.pairwise_iff_get.mp hp _ _ h
    have h' : (l.get i).1ᴴ * (l.get j).1 = 0 :=
      by simpa using congrArg Matrix.conjTranspose he
    rw [h',Matrix.one_apply_ne h.ne.symm];rfl

theorem chart {l : List (Matrix I Unit ℂ × Bool)}
    (hp : l.Pairwise (fun (a b : Matrix I Unit ℂ × Bool) => a.1ᴴ * b.1 = (0 : Matrix Unit Unit ℂ)))
    (hu : ∀ a ∈ l, a.1ᴴ * a.1 = 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (A : Matrix J I ℂ) (e : Fin l.length → J),
      Aᴴ * A = 1 ∧ Fintype.card J = Fintype.card I ∧ Injective e ∧
      ∀ i, A * (l.get i).1 = axis (e i) := by
  classical
  let D := Fin (Fintype.card I - l.length)
  have h := array_iso hp hu
  have hn : Fintype.card (Fin l.length) + Fintype.card D = Fintype.card I := by
    have hsize := columns_size h
    rw [Fintype.card_fin] at hsize
    simp [D,Nat.add_sub_of_le hsize]
  obtain ⟨B,hb⟩ := complete_frame h hn
  let J := Fin l.length ⊕ D
  let H : Matrix I J ℂ := Matrix.fromCols (array l) B
  have he : Hᴴ = Matrix.fromRows (array l)ᴴ Bᴴ := by ext i j; cases i <;> rfl
  have h1 : H * Hᴴ = 1 := by
    rw [he,show H = Matrix.fromCols (array l) B from rfl,fromCols_mul_fromRows,hb.sum]
  have hsize : Fintype.card J = Fintype.card I := Fintype.card_sum.trans hn
  have h2 : Hᴴ * H = 1 := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq hsize)).mpr h1
  refine ⟨J,inferInstance,inferInstance,Hᴴ,Sum.inl,?_,hsize,Sum.inl_injective,?_⟩
  · rw [conjTranspose_conjTranspose,h1]
  · intro i
    ext j a
    change (Hᴴ * H) j (Sum.inl i) = (1 : Matrix J J ℂ) j (Sum.inl i)
    rw [h2]

lemma count_filter {α : Type} (l : List α) (p : α → Bool) :
    (univ.filter (fun i => p (l.get i))).card = (l.filter p).length := by
  have he : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hh := List.toFinset_card_of_nodup ((List.nodup_finRange l.length).filter (p ∘ l.get))
  rw [List.toFinset_filter,List.toFinset_finRange] at hh
  refine hh.trans ?_
  calc
    _ = (((List.finRange l.length).map l.get).filter p).length := by
      rw [List.filter_map,List.length_map]
    _ = _ := by rw [he]

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq C] [Fintype I] [DecidableEq I] in
lemma word_count {l : List (Matrix I Unit ℂ × Bool)} {s : C → J}
    {e : Fin l.length → J} (he : Injective e) (hs : Injective s)
    (ht : ∀ i, (l.get i).2 = true ↔ e i ∈ Set.range s) :
    (l.filter Prod.snd).length ≤ Fintype.card C ∧
    Fintype.card C + (l.filter (fun a => !a.2)).length ≤ Fintype.card J := by
  let R := univ.image s
  have hr : R.card = Fintype.card C := by rw [card_image_of_injective _ hs,card_univ]
  have hin (x : J) : x ∈ R ↔ x ∈ Set.range s := by simp [R,Set.mem_range]
  have hyes : (l.filter Prod.snd).length ≤ R.card := by
    rw [←count_filter]
    apply card_le_card_of_injOn e _ he.injOn
    intro i hi
    exact (hin _).mpr ((ht _).mp (mem_filter.mp hi).2)
  have hno : (l.filter (fun a => !a.2)).length ≤ (Rᶜ).card := by
    rw [←count_filter]
    apply card_le_card_of_injOn e _ he.injOn
    intro i hi
    apply mem_compl.mpr
    intro hh
    have hn : (!(l.get i).2) = true := (mem_filter.mp hi).2
    rw [(ht _).mpr ((hin _).mp hh)] at hn
    contradiction
  rw [card_compl,hr] at hno
  have hn := Fintype.card_le_of_injective s hs
  exact ⟨hyes.trans_eq hr,by omega⟩

end Wedge
end P11