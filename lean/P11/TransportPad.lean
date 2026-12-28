module

public import P11.Transport
public import P11.HouseClique

@[expose] public section

/-! Complete a rectangular substochastic matrix of integer mass k to a
doubly stochastic matrix with zero bottom-right block. This preserves
exactly k entries in the top-left block of every supported permutation. -/
noncomputable section
open Finset
namespace P11.Transport
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def spread (q : Y → ℝ) (_ : X) (y : Y) := q y / Fintype.card X

lemma spread_row {q : Y → ℝ} (hq : ∑ y, q y = Fintype.card X) (x : X) :
    ∑ y, spread q x y = 1 := by
  have hx : (0:ℝ) < Fintype.card X := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  simp only [spread,← sum_div,hq,div_self hx.ne']

lemma spread_col (X : Type) [Fintype X] {q : Y → ℝ} (hq0 : ∀ y, 0 ≤ q y)
    (hq : ∑ y, q y = Fintype.card X) (y : Y) :
    ∑ x : X, spread q x y = q y := by
  simp only [spread,sum_const,card_univ,nsmul_eq_mul]
  by_cases h : (Fintype.card X:ℝ) = 0
  · have hle : q y ≤ 0 :=
      (single_le_sum (fun j _ => hq0 j) (mem_univ y)).trans_eq (hq.trans h)
    rw [h,zero_mul,le_antisymm hle (hq0 y)]
  · exact mul_div_cancel₀ _ h

def extend (A B : Type) [Fintype A] [Fintype B] (f : X → Y → ℝ)
    (p : X → ℝ) (q : Y → ℝ) : (X ⊕ A) → (Y ⊕ B) → ℝ
  | .inl x,.inl y => f x y
  | .inl x,.inr b => spread (fun u => 1 - p u) b x
  | .inr a,.inl y => spread (fun v => 1 - q v) a y
  | .inr _,.inr _ => 0

lemma extend_ds {p : X → ℝ} {q : Y → ℝ} {f : X → Y → ℝ} {E : X → Y → Prop}
    (hf : Coupling E p q f) (hp1 : ∀ x, p x ≤ 1) (hq1 : ∀ y, q y ≤ 1)
    (hp : ∑ x, (1 - p x) = Fintype.card B) (hq : ∑ y, (1 - q y) = Fintype.card A) :
    DS (extend A B f p q) := by
  constructor
  · rintro (x|a) (y|b)
    · exact hf.nonneg _ _
    · exact div_nonneg (sub_nonneg.mpr (hp1 x)) (Nat.cast_nonneg _)
    · exact div_nonneg (sub_nonneg.mpr (hq1 y)) (Nat.cast_nonneg _)
    · exact le_rfl
  · rintro (x|a)
    · rw [Fintype.sum_sum_type]
      change row f x + ∑ b : B, spread (fun i => 1-p i) b x = 1
      rw [hf.rows,spread_col B (fun i => sub_nonneg.mpr (hp1 i)) hp]
      ring
    · rw [Fintype.sum_sum_type]
      change (∑ y, spread (fun j => 1-q j) a y) + ∑ _ : B, (0:ℝ) = 1
      rw [spread_row hq]; simp
  · rintro (y|b)
    · rw [Fintype.sum_sum_type]
      change col f y + ∑ a : A, spread (fun j => 1-q j) a y = 1
      rw [hf.cols,spread_col A (fun i => sub_nonneg.mpr (hq1 i)) hq]
      ring
    · rw [Fintype.sum_sum_type]
      change (∑ x, spread (fun i => 1-p i) b x) + ∑ _ : A, (0:ℝ) = 1
      rw [spread_row hp]; simp

def corner (g : (X ⊕ A) → (Y ⊕ B) → ℝ) (x : X) (y : Y) : ℝ := g (.inl x) (.inl y)

lemma corner_sum {g : (X ⊕ A) → (Y ⊕ B) → ℝ} (hg : DS g)
    (hz : ∀ a b, g (.inr a) (.inr b) = 0) :
    ∑ x, row (corner g) x = (Fintype.card X : ℝ) - Fintype.card B := by
  have hrow (x : X) : row (corner g) x + ∑ b : B, g (.inl x) (.inr b) = 1 := by
    simpa only [Fintype.sum_sum_type,row,corner] using hg.rows (.inl x)
  have hcol (b : B) : ∑ x : X, g (.inl x) (.inr b) = 1 := by
    simpa only [Fintype.sum_sum_type,hz,sum_const_zero,add_zero] using hg.cols (.inr b)
  have h := sum_congr (s₁ := univ) rfl (fun x _ => hrow x)
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun x b => g (.inl x) (.inr b))] at h
  simp only [hcol,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact eq_sub_of_add_eq h

section

variable [DecidableEq X] [DecidableEq Y]
structure Matching (E : X → Y → Prop) (k : ℕ) (M : Finset (X × Y)) : Prop where
  card : M.card = k
  left : Set.InjOn Prod.fst (↑M : Set (X × Y))
  right : Set.InjOn Prod.snd (↑M : Set (X × Y))
  allowed : ∀ u ∈ M, E u.1 u.2

open scoped Classical in
def edges (e : (X ⊕ A) ≃ (Y ⊕ B)) : Finset (X × Y) :=
  univ.filter (fun u : X × Y => e (.inl u.1) = .inl u.2)

omit [Fintype A] [Fintype B] [DecidableEq X] in
@[simp] lemma mem_edges {e : (X ⊕ A) ≃ (Y ⊕ B)} {u : X × Y} :
    u ∈ edges e ↔ e (.inl u.1) = .inl u.2 := by simp [edges]

omit [Fintype A] [Fintype B] [DecidableEq X] in
lemma edges_left (e : (X ⊕ A) ≃ (Y ⊕ B)) :
    Set.InjOn Prod.fst (↑(edges e) : Set (X × Y)) := by
  intro u hu v hv h
  exact Prod.ext h (Sum.inl.inj (((mem_edges.mp hu).symm.trans
    (congrArg (fun x => e (.inl x)) h)).trans (mem_edges.mp hv)))

omit [Fintype A] [Fintype B] [DecidableEq X] in
lemma edges_right (e : (X ⊕ A) ≃ (Y ⊕ B)) :
    Set.InjOn Prod.snd (↑(edges e) : Set (X × Y)) := by
  intro u hu v hv h
  exact Prod.ext (Sum.inl.inj (e.injective (((mem_edges.mp hu).trans
    (congrArg Sum.inl h)).trans (mem_edges.mp hv).symm))) h

omit [Fintype A] [Fintype B] in
lemma edges_rows (e : (X ⊕ A) ≃ (Y ⊕ B)) :
    row (corner (matchM e)) = House.binary ((edges e).image Prod.fst) := by
  classical
  funext x
  by_cases h : x ∈ (edges e).image Prod.fst
  · rw [House.binary,ite_eq_left h]
    obtain ⟨⟨x,y⟩,hu,rfl⟩ := mem_image.mp h
    have he : e (.inl x) = .inl y := mem_edges.mp hu
    simp [row,corner,matchM,he]
  · have hn (y : Y) : e (.inl x) ≠ .inl y := fun hz =>
      h (mem_image.mpr ⟨(x,y),mem_edges.mpr hz,rfl⟩)
    simp [House.binary,h,row,corner,matchM,hn]

omit [Fintype A] [Fintype B] in
lemma edges_cols (e : (X ⊕ A) ≃ (Y ⊕ B)) :
    col (corner (matchM e)) = House.binary ((edges e).image Prod.snd) := by
  classical
  funext y
  by_cases h : y ∈ (edges e).image Prod.snd
  · rw [House.binary,ite_eq_left h]
    obtain ⟨⟨x,y⟩,hu,rfl⟩ := mem_image.mp h
    have he : e.symm (.inl y) = .inl x := e.symm_apply_eq.mpr (mem_edges.mp hu).symm
    simp [col,corner,matchM,← Equiv.eq_symm_apply,he]
  · have hn (x : X) : e (.inl x) ≠ .inl y := fun hz =>
      h (mem_image.mpr ⟨(x,y),mem_edges.mpr hz,rfl⟩)
    simp [House.binary,h,col,corner,matchM,hn]

lemma binary_sum (S : Finset X) : ∑ x, House.binary S x = (S.card : ℝ) := by
  simp [House.binary]

lemma edges_card (e : (X ⊕ A) ≃ (Y ⊕ B)) (hz : ∀ a b, e (.inr a) ≠ .inr b) :
    ((edges e).card : ℝ) = Fintype.card X - (Fintype.card B:ℝ) := by
  have h := corner_sum (ds_match e) (fun a b => by simp [matchM,hz a b])
  rw [edges_rows,binary_sum,card_image_of_injOn (edges_left e)] at h
  exact h

end
end P11.Transport
