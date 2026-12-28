module

public import P11.GapAmbient
public import P11.Multicolor

@[expose] public section

/-!
# Complete joins and independent twins

The same operations that lift the projector lift perfectness and the
extremal colorings. Fibers are independent in this construction.
-/
open Finset Function
noncomputable section
namespace P11
open Wedge

variable {V W : Type} {E : V → V → Prop} {G : W → W → Prop}
    {k d : ℕ} {S : Finset V} {R : Finset W}

def twins (E : V → V → Prop) (f : W → V) (x y : W) := E (f x) (f y)

theorem Perfect.twins (h : Perfect E) (f : W → V) :
    Perfect (P11.twins E f) := by
  classical
  intro R
  rcases R.eq_empty_or_nonempty with hR|⟨w,_⟩
  · subst R
    exact ⟨∅,id,Subset.rfl,by simp [Clique],by simp [Palette]⟩
  obtain ⟨T,g,ht,hc,hg⟩ := h (R.image f)
  have hex (i : V) : ∃ x : W, i ∈ T → x ∈ R ∧ f x = i := by
    by_cases hi : i ∈ T
    · obtain ⟨x,hx,he⟩ := mem_image.mp (ht hi)
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    · exact ⟨w,fun he => (hi he).elim⟩
  choose a ha using hex
  refine ⟨T.image a,a ∘ g ∘ f,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (ha i hi).1
  · intro x hx y hy hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    unfold P11.twins
    rw [(ha _ hi).2,(ha _ hj).2]
    exact hc _ hi _ hj (fun e => hn (congrArg a e))
  · intro x hx
    exact mem_image_of_mem _ (hg.1 _ (mem_image_of_mem _ hx))
  · intro x hx y hy e he
    have ix := mem_image_of_mem f hx
    have iy := mem_image_of_mem f hy
    exact hg.2 _ ix _ iy e (((ha _ (hg.1 _ ix)).2.symm.trans (congrArg f he)).trans
      (ha _ (hg.1 _ iy)).2)

lemma split_set (A : Finset (V ⊕ W)) : A.toLeft.disjSum A.toRight = A := by
  ext a
  cases a <;> simp

lemma split_size (A : Finset (V ⊕ W)) : A.card = A.toLeft.card + A.toRight.card :=
  (congrArg Finset.card (split_set A)).symm.trans (card_disjSum _ _)

theorem Perfect.completeJoin (h : Perfect E) (g : Perfect G) :
    Perfect (P11.completeJoin E G) := by
  classical
  intro A
  have hs : A = A.toLeft.image Sum.inl ∪ A.toRight.image Sum.inr := by
    ext x
    cases x <;> simp
  have hl : Cert (P11.completeJoin E G) (A.toLeft.image Sum.inl) :=
    (h _).image Sum.inl_injective (fun _ _ => Iff.rfl)
  have hr : Cert (P11.completeJoin E G) (A.toRight.image Sum.inr) :=
    (g _).image Sum.inr_injective (fun _ _ => Iff.rfl)
  rw [hs]
  refine hl.join hr (disjoint_left.mpr ?_) ?_
  · rintro (x|y) <;> simp
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ⟨trivial,trivial⟩

theorem perfectComplete (W : Type) : Perfect (fun i j : W => i ≠ j) := by
  intro R
  exact ⟨R,id,Subset.rfl,fun _ _ _ _ hn => hn,fun _ h => h,fun _ _ _ _ h => h⟩

variable [DecidableEq V] [DecidableEq W]

omit [DecidableEq W] in
theorem Perfect.paint_iff (h : Perfect E) :
    Slice.Paint E k S ↔ ∀ A, House.Clique E A → (S ∩ A).card ≤ k := by
  refine ⟨fun hp _ hc => hp.bound hc,?_⟩
  intro hb
  obtain ⟨T,f,ht,hc,hf⟩ := h S
  have hsize := hb T hc
  rw [inter_eq_right.mpr ht] at hsize
  obtain ⟨c⟩ : Nonempty (T ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  exact ⟨fun i => c ⟨f i,hf.1 _ i.property⟩,
    fun i j e he => hf.2 _ i.property _ j.property e (congrArg Subtype.val (c.injective he))⟩

omit [DecidableEq W] in
theorem Slice.Paint.image_twins {f : W → V} (h : Slice.Paint (twins E f) k R) :
    Slice.Paint E k (R.image f) := by
  obtain ⟨c,hc⟩ := h
  have hex (i : R.image f) : ∃ x : R, f x = i.val := by
    obtain ⟨x,hx,e⟩ := mem_image.mp i.property
    exact ⟨⟨x,hx⟩,e⟩
  choose g hg using hex
  refine ⟨c ∘ g,fun i j e => hc _ _ ?_⟩
  unfold twins
  rw [hg,hg]
  exact e

omit [DecidableEq V] [DecidableEq W] in
theorem Slice.Paint.pull_twins {f : W → V} (h : Slice.Paint E k S)
    (hR : ∀ i ∈ R, f i ∈ S) : Slice.Paint (twins E f) k R := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun i => c ⟨f i,hR _ i.property⟩,fun i j e => hc _ _ e⟩

theorem Perfect.budget_iff [Fintype V] (h : Perfect E) :
    Budget E d k S ↔ k ≤ d ∧ BiPaint E d k S := by
  constructor
  · intro hb
    have ht := (hb ∅ (by simp [House.Clique])).2
    refine ⟨by simpa using ht,h.paint_iff.mpr ?_,h.paint_iff.mpr ?_⟩
    · intro A hc
      rw [inter_comm]
      exact (hb _ hc).1
    · intro A hc
      have he : Sᶜ ∩ A = A \ S := by ext; simp [and_comm]
      rw [he]
      have hh := (hb A hc).2
      omega
  · exact fun ⟨hk,hp⟩ => hp.budget hk

omit [DecidableEq W] in
lemma full_join_bound [Fintype W]
    (A : Finset (V ⊕ W)) (hA : Slice.Paint (completeJoin E G) k A)
    (hG : ∀ i j : W, i ≠ j → G i j) (hR : A.toRight = univ)
    {B : Finset V} (hc : House.Clique E B) :
    (A.toLeft ∩ B).card + Fintype.card W ≤ k := by
  classical
  let T := B.disjSum (univ : Finset W)
  have ht : House.Clique (completeJoin E G) T := by
    rintro (i|i) hi (j|j) hj hn
    · exact hc _ (by simpa [T] using hi) _ (by simpa [T] using hj)
        (fun he => hn (congrArg Sum.inl he))
    · trivial
    · trivial
    · exact hG _ _ (fun he => hn (congrArg Sum.inr he))
  have hh := hA.bound ht
  rw [split_size,toLeft_inter,toRight_inter,hR] at hh
  simpa [T] using hh

variable [Fintype V]

def allTwins (m : V → ℕ) (S : Finset V) : Finset (Clones m) :=
  univ.filter (fun i => i.1 ∈ S)

theorem Wedge.BiPaint.allTwins (m : V → ℕ) (h : BiPaint E d k S) :
    BiPaint (twins E Sigma.fst) d k (P11.allTwins m S) := by
  refine ⟨h.1.pull_twins ?_,h.2.pull_twins ?_⟩
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i hi
    simpa [P11.allTwins] using hi

omit [DecidableEq V] in
lemma total_twins (m : V → ℕ) (p : V → ℝ) :
    ∑ i : Clones m, p i.1 = ∑ v, (m v : ℝ) * p v := by
  simp [Clones,Fintype.sum_sigma]

lemma card_allTwins (m : V → ℕ) (S : Finset V) :
    (allTwins m S).card = ∑ v ∈ S, m v := by
  calc
    _ = ∑ i : Clones m, if i.1 ∈ S then 1 else 0 := by
      simp [allTwins]
    _ = _ := by
      rw [Fintype.sum_sigma]
      have hs (v : V) : (∑ _ : Fin (m v), if v ∈ S then 1 else 0) =
          if v ∈ S then m v else 0 := by
        by_cases hv : v ∈ S <;> simp [hv]
      simp only [hs]
      simp

end P11