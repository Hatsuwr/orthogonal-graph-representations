module

public import P11.GapWitness

@[expose] public section

/-!
# Raising the rank by a universal clique

Missing even one anchor loses at least the difference between the
unconstrained and the old binary optima. No conditioning is required.
-/
open Finset Function
noncomputable section
namespace P11
open Wedge

variable {V D : Type} {E : V → V → Prop} {G : D → D → Prop}
    {S : Finset V} {T : Finset D} {k l d b : ℕ} {p : V → ℝ} {w : V → ℕ} {g : ℝ}

theorem Slice.Paint.join (h : Slice.Paint E k S) (h' : Slice.Paint G l T) :
    Slice.Paint (completeJoin E G) (k+l) (S.disjSum T) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨c',hc'⟩ := h'
  let f : (S.disjSum T) → Fin k ⊕ Fin l
    | ⟨Sum.inl i,hi⟩ => Sum.inl (c ⟨i,by simpa using hi⟩)
    | ⟨Sum.inr j,hj⟩ => Sum.inr (c' ⟨j,by simpa using hj⟩)
  let e := Fintype.equivFinOfCardEq (α:=Fin k ⊕ Fin l)
    (show Fintype.card (Fin k ⊕ Fin l) = k+l by simp)
  refine ⟨e ∘ f,?_⟩
  rintro ⟨i|i,hi⟩ ⟨j|j,hj⟩ he hij
  · exact hc ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ he (Sum.inl.inj (e.injective hij))
  · exact Sum.inl_ne_inr (e.injective hij)
  · exact Sum.inr_ne_inl (e.injective hij)
  · exact hc' ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ he (Sum.inr.inj (e.injective hij))

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

theorem Wedge.BiPaint.full_join (D : Type) [Fintype D] [DecidableEq D]
    (h : BiPaint E d k S) :
    BiPaint (completeJoin E (fun i j : D => i ≠ j)) (d + Fintype.card D) (k + Fintype.card D)
      (S.disjSum univ) := by
  have ht : Slice.Paint (fun i j : D => i ≠ j) (Fintype.card D) univ :=
    Slice.Paint.small (fun _ e => e rfl) _ (by simp)
  have he : Slice.Paint (fun i j : D => i ≠ j) 0 ∅ :=
    Slice.Paint.small (fun _ e => e rfl) _ (by simp)
  refine ⟨h.1.join ht,?_⟩
  have hc : (S.disjSum (univ : Finset D))ᶜ = Sᶜ.disjSum ∅ := by
    ext i
    cases i <;> simp
  rw [hc,Nat.add_sub_add_right]
  exact h.2.join he

omit [DecidableEq V] [DecidableEq D] [Fintype V] [Fintype D] in
lemma join_sum (A : Finset (V ⊕ D)) (w : V → ℕ) (r : ℕ) :
    ∑ i ∈ A, Sum.elim w (fun _ => r) i =
      (∑ v ∈ A.toLeft, w v) + A.toRight.card*r := by
  conv_lhs => rw [←split_set A]
  simp [Finset.sum_disjSum]

theorem GapWitness.raise (D : Type) [Fintype D] [DecidableEq D] (h : GapWitness E k p w b g)
    (r : ℕ) (hr : ∑ i, w i ≤ b + r) :
    GapWitness (completeJoin E (fun i j : D => i ≠ j)) (k + Fintype.card D)
      (Sum.elim p (fun _ => 1)) (Sum.elim w (fun _ => r)) (b + Fintype.card D*r) g := by
  refine ⟨h.perfect.completeJoin (perfectComplete D),?_,?_,?_,?_,?_,h.strict⟩
  · rintro (i|i) (j|j)
    · exact h.symm _ _
    · rfl
    · rfl
    · exact ne_comm
  · intro A hp
    rw [join_sum]
    by_cases hf : A.toRight = univ
    · have hp' : Slice.Paint E k A.toLeft := by
        apply h.perfect.paint_iff.mpr
        intro B hc
        exact Nat.le_of_add_le_add_right (full_join_bound A hp (fun _ _ e => e) hf hc)
      rw [hf,card_univ]
      exact Nat.add_le_add_right (h.upper _ hp') _
    · have h1 : A.toRight.card < Fintype.card D :=
        by simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hf⟩)
      have h2 : (A.toRight.card+1) * r ≤ Fintype.card D*r :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul,one_mul] at h2
      have h3 : ∑ v ∈ A.toLeft, w v ≤ ∑ i, w i :=
        sum_le_sum_of_subset (subset_univ _)
      omega
  · intro N hn
    obtain ⟨A,hA,hb⟩ := h.tight (N-Fintype.card D) (by omega)
    have hc := hA.full_join D
    rw [Nat.sub_add_cancel (by omega : Fintype.card D ≤ N)] at hc
    refine ⟨_,hc,?_⟩
    simp [hb]
  · intro J 𝕜 _ _ _ hd
    have h0 := h.actual (Fin (k+2)) 𝕜 (by simp)
    apply pad_projective (join_projective h0 (flat_projective 𝕜 D))
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  · simp [score,Fintype.sum_sum_type]
    rw [show (∑ v, (w v : ℝ)*p v) = _ from h.evaluation]
    ring

end P11