module

public import P11.WedgeList
public import P11.WedgeState

@[expose] public section

/-!
# Clique capacity for any binary word of orthogonal ray tests

A surviving alternating coefficient gives an injective ordered tuple in
a simultaneous basis, containing exactly the marked positions on that clique.
-/
open Matrix Finset Function
open scoped ComplexConjugate
noncomputable section
namespace P11
namespace Wedge

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def word (C : Type) [Fintype C] [DecidableEq C] (l : List (Matrix I Unit ℂ × Bool)) :=
  (l.map (fun a => gate C a.1 a.2)).prod

lemma word_cons (x : Matrix I Unit ℂ × Bool) (l : List (Matrix I Unit ℂ × Bool)) :
    word C (x :: l) = gate C x.1 x.2 * word C l := rfl

lemma word_anti (l : List (Matrix I Unit ℂ × Bool)) :
    anti C I * word C l = word C l * anti C I := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [word_cons,←Matrix.mul_assoc,anti_gate,Matrix.mul_assoc,ih,←Matrix.mul_assoc]

variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Matrix J I ℂ} {l : List (Matrix I Unit ℂ × Bool)}

lemma word_support (hA : Aᴴ * A = 1)
    (hc : ∀ a ∈ l, ∃ j, A * a.1 = axis j)
    {s : C → J} (hs : Injective s) {t : C → I}
    (hn : (compound C A * (word C l * anti C I)) s t ≠ 0) :
    ∀ a ∈ l, ∀ j, A * a.1 = axis j → (a.2 = true ↔ j ∈ Set.range s) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [word_cons,Matrix.mul_assoc] at hn
    intro b hb j hj
    rcases List.mem_cons.mp hb with rfl|hb
    · rw [gate_row_mul hA hj hs] at hn
      by_contra hh
      exact hn (ite_eq_right hh)
    · obtain ⟨i,hi⟩ := hc a (List.mem_cons_self)
      rw [gate_row_mul hA hi hs] at hn
      have hz : (compound C A * (word C l * anti C I)) s t ≠ 0 := by
        intro he
        simp [he] at hn
      exact ih (fun b h => hc b (List.mem_cons_of_mem a h)) hz b hb j hj

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
lemma compound_row_injective {s : C → J} {t : C → I}
    (hn : compound C A s t ≠ 0) : Injective s := by
  intro i j he
  by_contra hne
  have hz : (A.submatrix s t).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [he]
  exact hn (by rw [compound_apply,hz,zero_div])

lemma witness_tuple (hA : Aᴴ * A = 1) (hn : word C l * anti C I ≠ 0) :
    ∃ (s : C → J) (t : C → I), Injective s ∧
      (compound C A * (word C l * anti C I)) s t ≠ 0 := by
  have hh : compound C A * (word C l * anti C I) ≠ 0 := by
    intro hz
    have he := congrArg (fun M => (compound C A)ᴴ * M) hz
    simp only [←Matrix.mul_assoc,←compound_adj,←compound_mul,hA,Matrix.mul_zero] at he
    change anti C I * word C l * anti C I = 0 at he
    rw [word_anti,Matrix.mul_assoc,anti_sq] at he
    exact hn he
  by_contra! h
  apply hh
  ext s t
  by_cases hs : Injective s
  · exact h s t hs
  rw [Matrix.mul_apply]
  refine sum_eq_zero (fun u _ => ?_)
  have hz : compound C A s u = 0 := Classical.byContradiction
    (fun hn => hs (compound_row_injective hn))
  rw [hz,zero_mul]

theorem word_capacity
    (hp : l.Pairwise (fun (a b : Matrix I Unit ℂ × Bool) => a.1ᴴ * b.1 = (0 : Matrix Unit Unit ℂ)))
    (hu : ∀ a ∈ l, a.1ᴴ * a.1 = 1) (hn : word C l * anti C I ≠ 0) :
    (l.filter Prod.snd).length ≤ Fintype.card C ∧
      Fintype.card C + (l.filter (fun a => !a.2)).length ≤ Fintype.card I := by
  obtain ⟨J,_,_,A,e,hA,hsize,he,ht⟩ := chart hp hu
  obtain ⟨s,t,hs,hh⟩ := witness_tuple hA hn
  have hc (a : Matrix I Unit ℂ × Bool) (ha : a ∈ l) : ∃ j, A * a.1 = axis j := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨e i,ht i⟩
  have h := word_support hA hc hs hh
  rw [←hsize]
  exact word_count he hs (fun i => h _ (l.get_mem i) _ (ht i))

theorem word_zero
    (hp : l.Pairwise (fun (a b : Matrix I Unit ℂ × Bool) => a.1ᴴ * b.1 = (0 : Matrix Unit Unit ℂ)))
    (hu : ∀ a ∈ l, a.1ᴴ * a.1 = 1)
    (hbad : Fintype.card C < (l.filter Prod.snd).length ∨
       Fintype.card I < Fintype.card C + (l.filter (fun a => !a.2)).length) :
    (l.map (fun a => gate C a.1 a.2)).prod * anti C I = 0 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := word_capacity hp hu hn
  omega

end Wedge
end P11