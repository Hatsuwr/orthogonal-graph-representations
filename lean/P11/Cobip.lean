module

public import P11.ColorSlice

@[expose] public section

/-! Two cliques with arbitrary cross-edges. Pad both sides to mass k using
k dummy vertices on each side, allowing a dummy to pair with everything.
Weighted Hall cuts are exactly the original clique cuts. -/
noncomputable section
open Finset
namespace P11.Cobip
open House Slice Transport
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {G : (X ⊕ Y) → (X ⊕ Y) → Prop} {k : ℕ}

structure Sides (G : (X ⊕ Y) → (X ⊕ Y) → Prop) : Prop where
  loopless : ∀ i, ¬ G i i
  symm : ∀ i j, G i j → G j i
  left : ∀ i j : X, i ≠ j → G (.inl i) (.inl j)
  right : ∀ i j : Y, i ≠ j → G (.inr i) (.inr j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma Sides.join (h : Sides G) {S : Finset X} {T : Finset Y}
    (hc : ∀ i ∈ S, ∀ j ∈ T, G (.inl i) (.inr j)) : Clique G (S.disjSum T) := by
  rintro (i|i) hi (j|j) hj he
  · exact h.left i j (fun e => he (by rw [e]))
  · exact hc i (inl_mem_disjSum.mp hi) j (inr_mem_disjSum.mp hj)
  · exact h.symm _ _ (hc j (inl_mem_disjSum.mp hj) i (inr_mem_disjSum.mp hi))
  · exact h.right i j (fun e => he (by rw [e]))

def legal (G : (X ⊕ Y) → (X ⊕ Y) → Prop) (k : ℕ) : (X ⊕ Fin k) → (Y ⊕ Fin k) → Prop
  | .inl x,.inl y => ¬ G (.inl x) (.inr y)
  | .inr _,_ => True
  | _,.inr _ => True

def pad (k : ℕ) (p : X → ℝ) : (X ⊕ Fin k) → ℝ
  | .inl x => p x
  | .inr _ => (k - ∑ x, p x) / (k:ℝ)

omit [DecidableEq X] in
lemma pad_cube {p : X → ℝ} (hp : p ∈ cube X) (hs : ∑ x, p x ≤ (k:ℝ)) :
    pad k p ∈ cube (X ⊕ Fin k) := by
  rintro (x|i)
  · exact hp x
  · have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    rw [pad]
    exact ⟨div_nonneg (sub_nonneg.mpr hs) hk.le,
      (div_le_one hk).mpr (sub_le_self _ (sum_nonneg (fun x _ => (hp x).1)))⟩

omit [DecidableEq X] in
lemma pad_sum {p : X → ℝ} (hp : p ∈ cube X) (hs : ∑ x, p x ≤ (k:ℝ)) :
    ∑ x, pad k p x = k := by
  rw [Fintype.sum_sum_type]
  simp only [pad,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hk : (k:ℝ) = 0
  · have h0 := le_antisymm (hs.trans_eq hk) (sum_nonneg (fun x _ => (hp x).1))
    rw [h0,hk,zero_mul,zero_add]
  · rw [mul_div_cancel₀ _ hk]; ring

omit [DecidableEq X] in
lemma pad_left (p : X → ℝ) (s : Finset (X ⊕ Fin k)) (h : ∀ i, Sum.inr i ∉ s) :
    ∑ x ∈ s, pad k p x = ∑ i ∈ s.toLeft, p i := by
  have ht : s.toRight = ∅ := by ext; simp [h]
  have he := sum_disjSum s.toLeft s.toRight (pad k p)
  rw [toLeft_disjSum_toRight,ht,sum_empty,add_zero] at he
  exact he

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma cut_bound (h : Sides G) {p : (X ⊕ Y) → ℝ} (hp : p ∈ cliqueBox G k)
    (s : Finset X) (t : Finset Y) (hs : ∀ i ∈ s, ∀ j ∈ t, G (.inl i) (.inr j)) :
    ∑ x ∈ s, p (.inl x) + ∑ y ∈ t, p (.inr y) ≤ (k:ℝ) := by
  rw [← sum_disjSum s t p]
  exact hp.2 _ (h.join hs)

omit [DecidableEq X] in
lemma pair_coupling (h : Sides G) {p : (X ⊕ Y) → ℝ} (hp : p ∈ cliqueBox G k)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, u x = p (.inl x)) (hv : ∀ y, v y = p (.inr y)) :
    ∃ f, Coupling (legal G k) (pad k u) (pad k v) f ∧
      (∑ x, pad k u x = k) ∧ (∑ y, pad k v y = k) ∧
      (∀ x, pad k u x ≤ 1) ∧ (∀ y, pad k v y ≤ 1) := by
  have hu₀ : u ∈ cube X := fun x => by rw [hu]; exact hp.1 _
  have hv₀ : v ∈ cube Y := fun y => by rw [hv]; exact hp.1 _
  have hus : ∑ x, u x ≤ (k:ℝ) := by
    simpa [hu] using cut_bound h hp univ ∅ (by simp)
  have hvs : ∑ y, v y ≤ (k:ℝ) := by
    simpa [hv] using cut_bound h hp ∅ univ (by simp)
  have hu' := pad_cube hu₀ hus
  have hv' := pad_cube hv₀ hvs
  have ha := pad_sum hu₀ hus
  have hb := pad_sum hv₀ hvs
  suffices H : ∃ f, Coupling (legal G k) (pad k u) (pad k v) f by
    obtain ⟨f,hf⟩ := H
    exact ⟨f,hf,ha,hb,fun x => (hu' x).2,fun y => (hv' y).2⟩
  apply couple (fun x => (hu' x).1) (fun y => (hv' y).1) (ha.trans hb.symm)
  intro s t ht
  by_cases hs : s.Nonempty
  · by_cases ht' : (tᶜ).Nonempty
    · obtain ⟨x,hx⟩ := hs
      obtain ⟨y,hy⟩ := ht'
      have hl (i) : Sum.inr i ∉ s := fun hi =>
        mem_compl.mp hy (ht _ hi y (by cases y <;> trivial))
      have hr (i) : Sum.inr i ∉ tᶜ := fun hi =>
        mem_compl.mp hi (ht x hx _ (by cases x <;> trivial))
      have hcross (a) (hA : a ∈ s.toLeft) (b) (hB : b ∈ (tᶜ).toLeft) :
          G (.inl a) (.inr b) := by
        by_contra hn
        exact mem_compl.mp (mem_toLeft.mp hB) (ht _ (mem_toLeft.mp hA) _ hn)
      have he : (∑ x ∈ s, pad k u x) + ∑ y ∈ tᶜ, pad k v y ≤ (k:ℝ) := by
        rw [pad_left u s hl,pad_left v _ hr]
        simp only [hu,hv]
        exact cut_bound h hp _ _ hcross
      exact le_of_add_le_add_right (he.trans_eq (hb.symm.trans (sum_add_sum_compl t _).symm))
    · have ht₀ : t = univ := by simpa using ht'
      rw [ht₀,hb,← ha]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (hu' x).1)
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact sum_nonneg (fun y _ => (hv' y).1)


def marked (M : Finset ((X ⊕ Fin k) × (Y ⊕ Fin k))) : Finset (X ⊕ Y) :=
  (M.image Prod.fst).toLeft.disjSum (M.image Prod.snd).toLeft

def uses (p : (X ⊕ Fin k) × (Y ⊕ Fin k)) : (X ⊕ Y) → Prop
  | .inl x => p.1 = .inl x
  | .inr y => p.2 = .inl y

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma uses_independent (h : Sides G) {p : (X ⊕ Fin k) × (Y ⊕ Fin k)}
    (hp : legal G k p.1 p.2) {i j : X ⊕ Y} (hi : uses p i) (hj : uses p j) :
    ¬ G i j := by
  cases i <;> cases j <;> simp only [uses] at hi hj
  · rw [Sum.inl.inj (hi.symm.trans hj)]
    exact h.loopless _
  · rw [hi,hj] at hp
    exact hp
  · rw [hi,hj] at hp
    exact fun he => hp (h.symm _ _ he)
  · rw [Sum.inl.inj (hi.symm.trans hj)]
    exact h.loopless _

omit [Fintype X] [Fintype Y] in
lemma legal_paint (h : Sides G) {M : Finset ((X ⊕ Fin k) × (Y ⊕ Fin k))}
    (hM : Matching (legal G k) k M) : Paint G k (marked M) := by
  have hex : ∀ i : marked M, ∃ p : M, uses p.val i.val := by
    rintro ⟨x|y,hi⟩
    · obtain ⟨p,hp,he⟩ := mem_image.mp (mem_toLeft.mp (inl_mem_disjSum.mp hi))
      exact ⟨⟨p,hp⟩,he⟩
    · obtain ⟨p,hp,he⟩ := mem_image.mp (mem_toLeft.mp (inr_mem_disjSum.mp hi))
      exact ⟨⟨p,hp⟩,he⟩
  choose f hf using hex
  let e : M ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe M).trans hM.card)
  refine ⟨fun i => e (f i),?_⟩
  intro i j hij he
  have hj := hf j
  rw [← e.injective he] at hj
  exact uses_independent h (hM.allowed _ (f i).property) (hf i) hj hij

def readout (p : X ⊕ Fin k → ℝ) (q : Y ⊕ Fin k → ℝ) : X ⊕ Y → ℝ
  | .inl x => p (.inl x)
  | .inr y => q (.inl y)

theorem clique_integral (h : Sides G) (k : ℕ) : hull (Paint G k) = cliqueBox G k := by
  apply Set.Subset.antisymm paint_subset_box
  intro p hp
  let u := fun x : X => p (.inl x)
  let v := fun y : Y => p (.inr y)
  obtain ⟨f,hf,ha,hb,hu,hv⟩ := pair_coupling h hp u v (fun _ => rfl) (fun _ => rfl)
  let C := fun a b => readout (k:=k) a b ∈ hull (Paint G k)
  have he : readout (pad k u) (pad k v) = p := by funext i; cases i <;> rfl
  rw [← he]
  apply matching_round hf ha hb hu hv C
  · intro p q x y hpq hxy a b ha hb hab
    have hx : readout (a • p + b • x) (a • q + b • y) =
        a • readout p q + b • readout x y := by funext i; cases i <;> rfl
    unfold C
    rw [hx]
    exact convex_convexHull ℝ _ hpq hxy ha hb hab
  · intro M hM
    have hx : readout (binary (M.image Prod.fst)) (binary (M.image Prod.snd)) =
        binary (marked M) := by
      funext i; cases i <;> simp [readout,binary,marked]
    unfold C
    rw [hx]
    exact binary_mem (legal_paint h hM)

theorem joint_integral (h : Sides G) {l : ℕ} (hd : Fintype.card (X ⊕ Y) ≤ k + l) :
    hull (fun S => Paint G k S ∧ Paint G l Sᶜ) =
      {p | p ∈ cliqueBox G k ∧ 1 - p ∈ cliqueBox G l} := by
  rw [paint_two_sided h.loopless hd,clique_integral h,clique_integral h]

/-- Original ambient dimension, both fields, all ranks. -/
theorem exact_hull (𝕜 : Type) [RCLike 𝕜] (h : Sides G)
    (hk : k ≤ Fintype.card (X ⊕ Y)) (B : Set ((X ⊕ Y) → ℝ))
    (hL : projective 𝕜 G k ⊆ B) (hU : B ⊆ raw 𝕜 G k) :
    convexHull ℝ B = {p | p ∈ cliqueBox G k ∧
      1 - p ∈ cliqueBox G (Fintype.card (X ⊕ Y)-k)} := by
  have ha (j : ℕ) : raw 𝕜 G j ⊆ hull (Paint G j) := by
    rw [clique_integral h]
    exact raw_subset_box _
  rw [ambient_transfer 𝕜 h.loopless hk B hL hU (ha _) (ha _),clique_integral h,clique_integral h]

/-- Completes the ordinary convex-hull calculation for every member of
the star family, including when extra universal axes are present. -/
theorem star_exact (𝕜 : Type) [RCLike 𝕜] (f : Y ↪ X)
    (hk : k ≤ Fintype.card (V X Y)) :
    convexHull ℝ (raw 𝕜 (Adj f) k) = {p | p ∈ cliqueBox (Adj f) k ∧
      1 - p ∈ cliqueBox (Adj f) (Fintype.card (V X Y)-k)} :=
  exact_hull 𝕜 ⟨adj_loopless f,adj_symmetric f,fun _ _ h => h,fun _ _ h => h⟩
    hk _ (projective_subset _ _ _) (Set.Subset.refl _)

#print axioms clique_integral
#print axioms joint_integral
#print axioms exact_hull
#print axioms star_exact
end P11.Cobip
