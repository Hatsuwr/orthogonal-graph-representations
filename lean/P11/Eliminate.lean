module

public import P11.Bounds

@[expose] public section

/-!
# Two consequences of the growth theorem

Elimination below is the standard perfect elimination order, read backwards.
The optional neighbor set N is forced to contain every old neighbor of v,
and the new bag consisting of v and N must be a clique.
-/
open Matrix Finset
noncomputable section
namespace P11

variable {V C I : Type} [DecidableEq V] {E : V → V → Prop} {S X Y : Finset V}

inductive Eliminate (E : V → V → Prop) : Finset V → Prop
  | empty : Eliminate E ∅
  | step {S N : Finset V} {v : V} (old : Eliminate E S)
      (fresh : v ∉ S) (sub : N ⊆ S) (bag : Clique E (Insert.insert v N))
      (neighbors : ∀ x ∈ S, E x v ∨ E v x → x ∈ N) :
      Eliminate E (Insert.insert v S)

theorem Eliminate.cover (g : Eliminate E S) :
    ∃ B, Growth E S B ∧ (∀ X ⊆ S, Clique E X → ∃ Y ∈ B, X ⊆ Y) := by
  induction g with
  | empty =>
    refine ⟨{∅},Growth.start _ (by simp [Clique]),?_⟩
    intro X hX _
    exact ⟨∅,mem_singleton_self _,hX⟩
  | @step S N v _ _fresh sub bag neighbors ih =>
    obtain ⟨B,g,h⟩ := ih
    have hN : Clique E N := fun x hx y hy =>
      bag _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy)
    obtain ⟨X,hX,hNX⟩ := h N sub hN
    have link : Link E S X (insert v N) := by
      constructor
      · intro x hx hxn
        rcases mem_insert.mp hxn with he|hn
        · subst x; contradiction
        · exact hNX hn
      · intro x hx y hy hn he
        rcases mem_insert.mp hy with heq|hym
        · subst y
          exact hNX (neighbors x hx he)
        · exact False.elim (hn (sub hym))
    have hu : S ∪ insert v N = insert v S := by
      ext x
      simp only [mem_union,mem_insert]
      exact ⟨fun h => h.elim Or.inr (fun hz => hz.imp id (fun hn => sub hn)), fun h =>
        h.elim (fun he => Or.inr (Or.inl he)) Or.inl⟩
    have g' := g.attach hX bag link
    rw [hu] at g'
    refine ⟨_,g',?_⟩
    intro Z hZ hz
    by_cases hv : v ∈ Z
    · refine ⟨insert v N,mem_insert_self _ _,?_⟩
      intro z hz'
      rcases mem_insert.mp (hZ hz') with he|hs
      · exact mem_insert.mpr (Or.inl he)
      · by_cases hne : z=v
        · exact mem_insert.mpr (Or.inl hne)
        · exact mem_insert_of_mem (neighbors z hs (Or.inl (hz _ hz' _ hv hne)))
    · have hzs : Z ⊆ S := by
        intro z hz'
        exact (mem_insert.mp (hZ hz')).resolve_left (fun he => hv (he ▸ hz'))
      obtain ⟨D,hD,hzD⟩ := h _ hzs hz
      exact ⟨D,mem_insert_of_mem hD,hzD⟩

variable [Fintype V] [Fintype C] [DecidableEq C]

theorem Eliminate.strong [Fintype I] [DecidableEq I]
    (g : Eliminate E univ) {U : Matrix I V ℂ} {P : Matrix I C ℂ}
    (hU : Rays E U) (hP : Pᴴ * P = 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → V → Option C),
      Law E (captured (Uᴴ * P)) μ σ ∧ Strong E (kernel U P) μ σ := by
  obtain ⟨B,g',h⟩ := g.cover
  exact g'.strong hU hP (fun X => h X (subset_univ X))

theorem Eliminate.rounds (g : Eliminate E univ) (C : Type) [Fintype C] [DecidableEq C] :
    Rounds C E := by
  obtain ⟨_,g',_⟩ := g.cover
  exact g'.rounds C

theorem two_cliques (hX : Clique E X) (hY : Clique E Y) (h : X ∪ Y = univ)
    (C : Type) [Fintype C] [DecidableEq C] : Rounds C E := by
  have hl : Link E X X Y := ⟨fun _ hx _ => hx, fun _ hx _ _ _ _ => hx⟩
  have g := (Growth.start _ hX).attach (mem_singleton_self _) hY hl
  rw [h] at g
  exact g.rounds C

end P11