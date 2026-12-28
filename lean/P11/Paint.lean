module

public import P11.Push
public import P11.Colors
public import P11.Frame

@[expose] public section

/-!
# Transport coloring labels across an exterior minor
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
variable {V I X Y Ω C : Type}

def paint (s : C → X) (π : Equiv.Perm C) (x : X) : Option C :=
  Function.extend s (fun a => some (π a)) (fun _ => none) x

lemma paint_some {s : C → X} (hs : Injective s) (π : Equiv.Perm C) (x : X) (a : C) :
    paint s π x = some a ↔ s (π.symm a) = x := by
  by_cases h : x ∈ Set.range s
  · obtain ⟨i,rfl⟩ := h
    rw [paint, hs.extend_apply]
    simp only [Option.some.injEq,hs.eq_iff]
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [← h]; simp
  · rw [paint, Function.extend_apply' _ _ _ h]
    simp [show s (π.symm a) ≠ x from fun he => h ⟨_,he⟩]

lemma selected_paint [Fintype C] [DecidableEq X] {s : C → X}
    (hs : Injective s) (π : Equiv.Perm C) (x : X) :
    select (paint s π x) = if x ∈ Set.range s then 1 else 0 := by
  split
  · next h => obtain ⟨i,rfl⟩ := h; rw [paint,hs.extend_apply]; rfl
  · next h => rw [paint,Function.extend_apply' _ _ _ h]; rfl

lemma paint_inj {s : C → X} (hs : Injective s) (π : Equiv.Perm C)
    {x y : X} {a : C} (hx : paint s π x = some a) (hy : paint s π y = some a) :
    x=y :=
  ((paint_some hs π x a).mp hx).symm.trans ((paint_some hs π y a).mp hy)

lemma paint_eq {s : C → X} {t : C → Y} (hs : Injective s) (ht : Injective t)
    (π ρ : Equiv.Perm C) (x : X) (y : Y)
    (h : ∀ i, s (ρ i) = x ↔ t i = y) :
    paint s π x = paint t (ρ.trans π) y := by
  have he (a : C) : paint s π x = some a ↔ paint t (ρ.trans π) y = some a := by
    rw [paint_some hs,paint_some ht]
    simpa using h (ρ.symm (π.symm a))
  cases hx : paint s π x with
  | some a => exact ((he a).mp hx).symm
  | none =>
    cases hy : paint t (ρ.trans π) y with
    | none => rfl
    | some a => exact False.elim (by simpa [hx] using (he a).mpr hy)

lemma paint_cross {s : C → X} {t : C → Y} (hs : Injective s) (ht : Injective t)
    (π ρ : Equiv.Perm C) {x : X} {y : Y} {a : C}
    (hx : paint s π x = some a) (hy : paint t (ρ.trans π) y = some a) :
    ∃ i, s (ρ i) = x ∧ t i = y := by
  refine ⟨ρ.symm (π.symm a), ?_, (paint_some ht (ρ.trans π) y a).mp hy⟩
  simpa using (paint_some hs _ _ _).mp hx

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]

def cols (U : Matrix I V ℂ) (a : X → V) : Matrix I X ℂ :=
  U.submatrix id a

omit [DecidableEq I] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
lemma cols_gram (U : Matrix I V ℂ) (a : X → V) (b : Y → V) (x : X) (y : Y) :
    ((cols U a)ᴴ * cols U b) x y = (Uᴴ * U) (a x) (b y) := rfl

omit [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] in
lemma cols_handle (U : Matrix I V ℂ) (a : X → V) (P : Matrix I C ℂ) (x : X) (c : C) :
    ((cols U a)ᴴ * P) x c = (Uᴴ * P) (a x) c := rfl

lemma frame_atoms (U : Matrix I X ℂ) (hU : Uᴴ * U = 1) :
    pad U * U = atoms Sum.inl := by
  rw [pad, fromRows_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    hU, Matrix.mul_one, sub_self]
  ext i j
  cases i <;> simp [atoms,Matrix.one_apply]

omit [DecidableEq X] in
lemma overlap_inl (U : Matrix I X ℂ) (V : Matrix I Y ℂ)
    (hV : Vᴴ * V = 1) (x : X) (y : Y)
    (hxy : ∀ i, U i x = V i y) (j : Y ⊕ I)
    (h : (pad U * (pad V)ᴴ) (Sum.inl x) j ≠ 0) : j = Sum.inl y := by
  by_contra hn
  have hz : (pad V * V) j y = 0 := by
    simp [frame_atoms V hV, atoms, hn]
  have he : (pad U * (pad V)ᴴ) (Sum.inl x) j = conj ((pad V * V) j y) := by
    simp only [Matrix.mul_apply, pad_apply, Matrix.conjTranspose_apply,
      Complex.star_def,hxy,map_sum,map_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  exact h (by rw [he,hz,map_zero])

lemma overlap_match (U : Matrix I X ℂ) (V : Matrix I Y ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (x : X) (y : Y) (hxy : ∀ i, U i x = V i y) {i : X ⊕ I} {j : Y ⊕ I}
    (h : (pad U * (pad V)ᴴ) i j ≠ 0) : i = Sum.inl x ↔ j = Sum.inl y := by
  constructor
  · rintro rfl
    exact overlap_inl U V hV x y hxy _ h
  · rintro rfl
    refine overlap_inl V U hU y x (fun a => (hxy a).symm) _ ?_
    have he : (pad V * (pad U)ᴴ) = (pad U * (pad V)ᴴ)ᴴ := by simp
    simp [he,h]

end P11