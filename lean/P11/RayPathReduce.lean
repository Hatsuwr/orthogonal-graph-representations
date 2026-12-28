module

public import P11.RayPath
public import P11.HouseClique

@[expose] public section

/-!
A nonzero word forces both clique inequalities *on the same word*. We
choose a surviving branch after each irrelevant measurement. Its factor
is either the identity or a reflection that can be pushed to the right.
-/
noncomputable section
open Matrix Finset
namespace P11.Phase
open Wedge
variable {I C V : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [DecidableEq V]
variable {x : V → Ray I} {E R : V → V → Prop} {K : Finset V}

def kept (K : Finset V) (s : Word V) := (s.filter (fun a => decide (a.1 ∈ K))).map Prod.snd

def survives (C : Type) [Fintype C] [DecidableEq C] (x : V → Ray I)
    (s : Word V) (B : Mat (C → I)) :=
  B * productM (outcome C x) s * anti C I ≠ 0

omit [DecidableEq V] in
lemma survives_cons {v : V} {b : Bool} {s : Word V} {B : Mat (C → I)}
    (h : survives C x ((v,b)::s) B) :
    survives C x s (B*gate C (x v) b) := by
  change B * (gate C (x v) b * productM (outcome C x) s) * anti C I ≠ 0 at h
  rw [← Matrix.mul_assoc] at h
  exact h

omit [DecidableEq V] in
lemma survives_alt {v : V} {b : Bool} {s : Word V} {B : Mat (C → I)}
    (h : survives C x ((v,b)::s) B) :
    survives C x s B ∨ survives C x s (B * lift C (reflect (x v))) := by
  have hh := survives_cons h
  unfold survives at hh ⊢
  rw [Matrix.mul_assoc] at hh
  rw [Matrix.mul_assoc,Matrix.mul_assoc (B * _)]
  exact reflection_option _ _ _ b hh

def Ordered (E R : V → V → Prop) (s : Word V) :=
  s.Pairwise (fun a b => E a.1 b.1 ∨ R a.1 b.1)

theorem isolate (ho : OrderData E R x) (hk : House.Clique E K)
    (s : Word V) (hs : Ordered E R s) (hn : (s.map Prod.fst).Nodup)
    (B : Mat (C → I)) (hB : survives C x s B) :
    ∃ l : RWord I, ClearWord l ∧ Guards E R x (↑K : Set V) s l ∧
      l.map Prod.snd = kept K s ∧ B * word C l * anti C I ≠ 0 := by
  induction s generalizing B with
  | nil =>
    exact ⟨[],⟨.nil,by simp⟩,by simp [Guards],rfl,hB⟩
  | cons z s ih =>
    obtain ⟨v,b⟩ := z
    obtain ⟨hv,hs⟩ := List.pairwise_cons.mp hs
    rw [List.map_cons,List.nodup_cons] at hn
    by_cases hK : v ∈ K
    · have h₂ : ∀ z ∈ s, z.1 ∈ (↑K : Set V) → E v z.1 := by
        intro z hz hzk
        exact hk v hK z.1 hzk (fun e => hn.1 (List.mem_map.mpr ⟨z,hz,e.symm⟩))
      obtain ⟨l,hl,hg,he,hne⟩ := ih hs hn.2 _ (survives_cons hB)
      refine ⟨(x v,b)::l,⟨?_,?_⟩,?_,?_,?_⟩
      · exact List.pairwise_cons.mpr ⟨hg v hv h₂,hl.pair⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact ho.unit v
        · exact hl.unit z h
      · intro i h₁ h₃ z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact ho.edge i v (h₃ (v,b) (by simp) hK)
        · exact hg.skip i h₁ h₃ z h
      · simp [he,kept,hK]
      · rwa [word_cons,← Matrix.mul_assoc]
    · rcases survives_alt hB with h|h
      · obtain ⟨l,hl,hg,he,hne⟩ := ih hs hn.2 _ h
        exact ⟨l,hl,hg.skip,he.trans (by simp [kept,hK]),hne⟩
      · obtain ⟨l,hl,hg,he,hne⟩ := ih hs hn.2 _ h
        have hr := reflect_isometry (ho.unit v)
        refine ⟨move (reflect (x v)) l,hl.move hr,hg.turn ho hv,?_,move_nonzero hr hne⟩
        rw [move_bits,he]
        simp [kept,hK]

end P11.Phase
