module

public import P11.Gram
public import P11.Eliminate

@[expose] public section

/-!
# Sparse Gram factors

A finite sum of PSD rank-one terms, each on an independent set of the
orthogonality graph, suffices for exact ordinary rounding.
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11

variable {V X I C : Type} {G E : V → V → Prop}
  {M N : Matrix V V ℂ}

def Factors (E : V → V → Prop) (M : Matrix V V ℂ) :=
  ∃ (I : Type) (_ : Fintype I) (U : Matrix I V ℂ), M = Uᴴ * U ∧ IndependentRows E U

def rankTerm (f : V → ℂ) :=
  replicateCol Unit (fun v => conj (f v)) * replicateRow Unit f

lemma rank_apply (f : V → ℂ) (v w : V) : rankTerm f v w = conj (f v) * f w := by
  simp [rankTerm,Matrix.mul_apply]

lemma Factors.term (f : V → ℂ) (h : ∀ v w, E v w → f v ≠ 0 → f w = 0) :
    Factors E (rankTerm f) :=
  ⟨Unit,inferInstance,replicateRow Unit f,rfl,fun v w he _ => h v w he⟩

lemma Factors.zero : Factors E 0 :=
  ⟨Unit,inferInstance,0,by simp,fun _ _ _ _ _ => rfl⟩

lemma Factors.add (h : Factors E M) (g : Factors E N) : Factors E (M+N) := by
  obtain ⟨I,_,U,rfl,hU⟩ := h
  obtain ⟨J,_,W,rfl,hW⟩ := g
  refine ⟨I ⊕ J,inferInstance,Matrix.fromRows U W,?_,?_⟩
  · have he : (Matrix.fromRows U W)ᴴ = Matrix.fromCols Uᴴ Wᴴ := by
      ext i j
      cases j <;> rfl
    rw [he,fromCols_mul_fromRows]
  · intro v w he i
    cases i with
    | inl i => exact hU v w he i
    | inr i => exact hW v w he i

lemma Factors.finite_sum (s : Finset X) {f : X → Matrix V V ℂ}
    (h : ∀ x ∈ s, Factors E (f x)) : Factors E (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Factors.zero
  | insert x S hx ih =>
    rw [sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih (fun i hi => h _ (mem_insert_of_mem hi)))

variable [Fintype V] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  {U : Matrix I V ℂ} {P : Matrix I C ℂ}

omit [DecidableEq I] in
theorem Factors.rounded (h : Factors E (Uᴴ * U)) (hU : Rays E U) (hP : Pᴴ * P = 1) :
    Rounded C E (captured (Uᴴ * P)) := by
  obtain ⟨J,_,W,he,hi⟩ := h
  exact independent_factor hU hP he hi

def Sparse (G : V → V → Prop) (M : Matrix V V ℂ) :=
  ∀ v w, v ≠ w → M v w ≠ 0 → G v w

def VanishesOff (S : Finset V) (U : Matrix I V ℂ) := ∀ v ∉ S, ∀ i, U i v = 0

omit [Fintype V] in
lemma focus_column (U : Matrix I V ℂ) (v : V) (i : I) :
    ∃ H : Matrix I I ℂ, Hᴴ * H = 1 ∧ ∀ j, j ≠ i → (H * U) j v = 0 := by
  let s := ∑ j, Complex.normSq (U j v)
  have hs : 0 ≤ s := sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  let y : Matrix I Unit ℂ := Matrix.of fun j _ => if j = i then (Real.sqrt s : ℂ) else 0
  have he : (oneColumn U v)ᴴ * oneColumn U v = yᴴ * y := by
    ext a b
    change (Uᴴ * U) v v = _
    have hx : (Uᴴ * U) v v = (s:ℂ) := by
      simp [Matrix.mul_apply,s,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
    rw [hx,Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp [y,←Complex.ofReal_mul,Real.mul_self_sqrt hs]
    · intro j _ hn
      simp [y,hn]
  obtain ⟨H,hH,ht,_⟩ := align_one _ _ he
  refine ⟨H,hH,?_⟩
  intro j hn
  have he' : (H * U) j v = y j () :=
    congrArg (fun M : Matrix I Unit ℂ => M j ()) ht
  simp [he',y,hn]

omit [Fintype V] [DecidableEq I] in
lemma focused_gram {W : Matrix I V ℂ} {v : V} {i : I}
    (h : ∀ j, j ≠ i → W j v = 0) (x : V) :
    (Wᴴ * W) v x = conj (W i v) * W i x := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rfl
  · intro j _ hn
    simp [h _ hn]

omit [Fintype V] [DecidableEq I] in
lemma VanishesOff.left {S : Finset V} (h : VanishesOff S U) (H : Matrix I I ℂ) :
    VanishesOff S (H * U) := by
  intro v hv i
  simp [Matrix.mul_apply,h _ hv]

variable [DecidableEq V]

omit [Fintype V] in
theorem Eliminate.sparse_factor {S : Finset V}
    (order : Eliminate G S) (hs : Sparse G (Uᴴ * U)) (hz : VanishesOff S U)
    (sep : ∀ v w, E v w → v ≠ w ∧ ¬ G v w) : Factors E (Uᴴ * U) := by
  induction order generalizing U with
  | empty =>
    have hu : U = 0 := by ext i v; exact hz _ (notMem_empty _) _
    rw [hu,Matrix.mul_zero]
    exact Factors.zero
  | @step S N v _ _ _ bag neighbors ih =>
    by_cases hv : ∀ j, U j v = 0
    · apply ih hs
      intro x hx j
      by_cases he : x = v
      · exact he.symm ▸ hv _
      · exact hz _ (by simp [he,hx]) _
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    obtain ⟨H,hH,hfocus⟩ := focus_column U v i
    let W := H * U
    have hw : Wᴴ * W = Uᴴ * U := preserve_handle hH U U
    have hwz : VanishesOff (insert v S) W := hz.left H
    have hf : W i v ≠ 0 := by
      intro h
      have hv0 (j : I) : W j v = 0 := by
        by_cases he : j = i
        · exact he.symm ▸ h
        · exact hfocus j he
      have he : Hᴴ * W = U := by
        rw [show W = H * U from rfl,←Matrix.mul_assoc,hH,Matrix.one_mul]
      exact hi (by rw [←he]; simp [Matrix.mul_apply,hv0])
    have supp (x : V) (hx : W i x ≠ 0) : x ∈ insert v N := by
      by_cases he : x = v
      · exact mem_insert.mpr (Or.inl he)
      have hx' : x ∈ insert v S := Classical.byContradiction fun hn => hx (hwz x hn i)
      have hpos : (Uᴴ * U) v x ≠ 0 := by
        rw [←hw,focused_gram hfocus]
        exact mul_ne_zero (star_ne_zero.mpr hf) hx
      exact mem_insert_of_mem (neighbors x ((mem_insert.mp hx').resolve_left he)
        (Or.inr (hs v x (Ne.symm he) hpos)))
    have hz' : VanishesOff S (dropRow W i) := by
      intro x hx j
      rw [dropRow_apply]
      split
      · rfl
      · next hn =>
        by_cases he : x = v
        · subst x
          exact hfocus _ hn
        · exact hwz _ (by simp [hx,he]) _
    have hs' : Sparse G ((dropRow W i)ᴴ * dropRow W i) := by
      intro x y ne hne
      by_contra hn
      have hx : (Uᴴ * U) x y = 0 := Classical.byContradiction fun h => hn (hs _ _ ne h)
      have hy : rankTerm (W i) x y = 0 := by
        rw [rank_apply]
        by_cases hu : W i x = 0
        · simp [hu]
        · have h : W i y = 0 := Classical.byContradiction fun hv =>
            hn (bag _ (supp _ hu) _ (supp _ hv) ne)
          simp [h]
      exact hne (by rw [dropRow_gram,hw,Matrix.sub_apply,hx];exact sub_eq_zero.mpr hy.symm)
    have ht : Factors E (rankTerm (W i)) := by
      apply Factors.term
      intro x y he hu
      by_contra hy
      obtain ⟨hne,hng⟩ := sep _ _ he
      exact hng (bag _ (supp _ hu) _ (supp _ hy) hne)
    have he : Uᴴ * U = (dropRow W i)ᴴ * dropRow W i + rankTerm (W i) := by
      rw [dropRow_gram,hw,rankTerm,sub_add_cancel]
    rw [he]
    exact (ih hs' hz').add ht

omit [DecidableEq I] in
theorem chordal_support (hU : Rays E U) (hP : Pᴴ * P = 1)
    (order : Eliminate G univ) (hs : Sparse G (Uᴴ * U))
    (sep : ∀ v w, E v w → ¬ G v w) :
    Rounded C E (captured (Uᴴ * P)) := by
  classical
  have h := order.sparse_factor hs (by simp [VanishesOff]) (E:=E)
    (fun v w he => ⟨fun hn => hU.noLoops w (hn ▸ he),sep v w he⟩)
  exact h.rounded hU hP

omit [DecidableEq I] in
theorem actual_chordal (hU : Rays E U) (hP : Pᴴ * P = 1)
    (order : Eliminate (fun v w => v ≠ w ∧ (Uᴴ * U) v w ≠ 0) univ) :
    Rounded C E (captured (Uᴴ * P)) :=
  chordal_support hU hP order (fun _ _ ne hn => ⟨ne,hn⟩)
    (fun v w he h => h.2 (hU.orth v w he))

end P11