module

public import P11.TransportPad

@[expose] public section

/-!
Exact-cardinality matching marginals and the uniform hypersimplex. No
rationality condition is imposed on any of the probabilities.
-/
noncomputable section
open Finset
namespace P11.Transport
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
lemma missing {p : X → ℝ} {k : ℕ} (h : ∑ x, p x = k) (hp : ∀ x, p x ≤ 1) :
    ∑ x, (1 - p x) = (Fintype.card (Fin (Fintype.card X-k)) : ℝ) := by
  have hk : k ≤ Fintype.card X := by
    have hc : (k:ℝ) ≤ Fintype.card X := calc
      _ = ∑ x, p x := h.symm
      _ ≤ ∑ _ : X, (1:ℝ) := sum_le_sum (fun x _ => hp x)
      _ = _ := by simp
    exact_mod_cast hc
  rw [sum_sub_distrib,h,Fintype.card_fin,Nat.cast_sub hk]
  simp

theorem matching_round {E : X → Y → Prop} {p : X → ℝ} {q : Y → ℝ}
    {k : ℕ} {f : X → Y → ℝ} (hf : Coupling E p q f)
    (hp : ∑ x, p x = k) (hq : ∑ y, q y = k)
    (hp1 : ∀ x, p x ≤ 1) (hq1 : ∀ y, q y ≤ 1)
    (C : (X → ℝ) → (Y → ℝ) → Prop)
    (hC : ∀ u v w z, C u v → C w z → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      C (a • u + b • w) (a • v + b • z))
    (hM : ∀ M, Matching E k M →
      C (House.binary (M.image Prod.fst)) (House.binary (M.image Prod.snd))) :
    C p q := by
  classical
  let A := Fin (Fintype.card Y - k)
  let B := Fin (Fintype.card X - k)
  let g := extend A B f p q
  let D : Set ((X ⊕ A) → (Y ⊕ B) → ℝ) :=
    {m | C (row (corner m)) (col (corner m))}
  have hD : Convex ℝ D := by
    intro m hm n hn a b ha hb h
    have he := hC _ _ _ _ hm hn a b ha hb h
    change C (row _) (col _)
    have hr :
        row (corner (a • m + b • n)) = a • row (corner m) + b • row (corner n) := by
      funext x
      simp [row,corner,sum_add_distrib,Finset.mul_sum]
    have hc :
        col (corner (a • m + b • n)) = a • col (corner m) + b • col (corner n) := by
      funext y
      simp [col,corner,sum_add_distrib,Finset.mul_sum]
    rwa [hr,hc]
  have hd : DS g := extend_ds hf hp1 hq1 (missing hp hp1) (missing hq hq1)
  have he : g ∈ D := by
    apply hd.convex_test D hD
    intro e h
    have hz (a : A) (b : B) : e (.inr a) ≠ .inr b := by
      intro he
      have h' := h (.inr a)
      rw [he] at h'
      exact lt_irrefl (0:ℝ) h'
    have hec : (edges e).card = k := by
      have h₁ : ((edges e).card:ℝ) = k := by
        rw [edges_card e hz,← missing hp hp1,sum_sub_distrib,hp]
        simp
      exact_mod_cast h₁
    change C (row _) (col _)
    rw [edges_rows,edges_cols]
    refine hM _ ⟨hec,edges_left e,edges_right e,?_⟩
    intro u hu
    have hh := h (.inl u.1)
    rw [mem_edges.mp hu] at hh
    by_contra hn
    exact not_lt.mpr (hf.support u.1 u.2 hn).le hh
  have hr : row (corner g) = p := funext hf.rows
  have hc : col (corner g) = q := funext hf.cols
  exact hr ▸ hc ▸ (show C (row (corner g)) (col (corner g)) from he)

theorem hypersimplex {p : X → ℝ} {k : ℕ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (h : ∑ x, p x = k)
    (C : Set (X → ℝ)) (hc : Convex ℝ C)
    (hi : ∀ S : Finset X, S.card = k → House.binary S ∈ C) : p ∈ C := by
  classical
  let f : X → Fin k → ℝ := fun x j => spread p j x
  have h' : ∑ x, p x = (Fintype.card (Fin k):ℝ) := by rwa [Fintype.card_fin]
  have hf : Coupling (fun _ _ => True) p (fun _ : Fin k => 1) f :=
    ⟨fun x _ => div_nonneg (hp x).1 (Nat.cast_nonneg _),
     fun _ _ hne => (hne trivial).elim,
     fun x => spread_col (Fin k) (fun i => (hp i).1) h' x,
     fun j => spread_row h' j⟩
  apply matching_round hf h (by simp) (fun x => (hp x).2) (fun _ => le_rfl) (fun u _ => u ∈ C)
  · exact fun _ _ _ _ hu hw _ _ ha hb hab => hc hu hw ha hb hab
  · intro M hM
    exact hi _ ((card_image_of_injOn hM.left).trans hM.card)

#print axioms matching_round
#print axioms hypersimplex
end P11.Transport
