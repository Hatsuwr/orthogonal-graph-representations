module

public import P11.ChainRanks

@[expose] public section

/-!
# Weak chordality of the fan

A long hole or antihole cannot include a vertex with a clique of
earlier neighbors. For a hole in the fan core, the hub either gives
two adjacent vertices in its own part or the hole lies in a path.
-/
open Finset Function
noncomputable section
namespace P11.Chain

variable {V : Type} {n L : ℕ}

/-- Neighbors on the labelled cycle, including its closing edge. -/
def near (i j : Fin n) :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val+1 = n) ∨ (j.val = 0 ∧ i.val+1 = n)

def prev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

def forward (i : Fin n) : Fin n :=
  ⟨if i.val+1 = n then 0 else i.val+1,by split <;> omega⟩

lemma near_step (i : Fin n) : near i (forward i) := by
  simp only [near,forward]
  split <;> omega

lemma prev_next (hn : 5 ≤ n) (i : Fin n) :
    near i (prev i) ∧ prev i ≠ forward i ∧ ¬ near (prev i) (forward i) := by
  simp only [near,prev,forward,ne_eq,Fin.ext_iff]
  split_ifs <;> simp <;> omega

lemma far_step (hn : 5 ≤ n) (i : Fin n) :
    i ≠ forward (forward i) ∧ ¬ near i (forward (forward i)) ∧
    i ≠ forward (forward (forward i)) ∧ ¬ near i (forward (forward (forward i))) ∧
    forward (forward i) ≠ forward (forward (forward i)) := by
  simp only [near,forward,ne_eq,Fin.ext_iff]
  split_ifs <;> simp <;> omega

def InducedCycle (E : V → V → Prop) (f : Fin n → V) :=
  Injective f ∧ ∀ i j, E (f i) (f j) ↔ near i j

def anti (E : V → V → Prop) (i j : V) := i ≠ j ∧ ¬ E i j

def WeaklyChordal (E : V → V → Prop) :=
  ∀ n, 5 ≤ n → ∀ f : Fin n → V, ¬ InducedCycle E f ∧ ¬ InducedCycle (anti E) f

variable {E : V → V → Prop} {f : Fin n → V}

lemma cycle_neighbors (hn : 5 ≤ n)
    (h : InducedCycle E f ∨ InducedCycle (anti E) f) (i : Fin n) :
    ∃ j k, E (f i) (f j) ∧ E (f i) (f k) ∧ f j ≠ f k ∧ ¬ E (f j) (f k) := by
  rcases h with h|h
  · obtain ⟨hm,he,hh⟩ := prev_next hn i
    exact ⟨prev i,forward i,(h.2 _ _).mpr hm,(h.2 _ _).mpr (near_step i),
      h.1.ne he,fun e => hh ((h.2 _ _).mp e)⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := far_step hn i
    refine ⟨forward (forward i),forward (forward (forward i)),?_,?_,h.1.ne h₅,
      ((h.2 _ _).mpr (near_step _)).2⟩
    · by_contra he
      exact h₂ ((h.2 _ _).mp ⟨h.1.ne h₁,he⟩)
    · by_contra he
      exact h₄ ((h.2 _ _).mp ⟨h.1.ne h₃,he⟩)

theorem cycle_core {G : Core L} (hn : 5 ≤ n)
    {F : Fin n → X L} (h : InducedCycle G.adj F ∨ InducedCycle (anti G.adj) F) :
    ∃ f : Fin n → Node L, F = node ∘ f := by
  have hz : ∀ i, height (F i) = 0 := by
    obtain ⟨i,_,hmax⟩ := (univ : Finset (Fin n)).exists_max_image (height ∘ F)
      ⟨⟨0,by omega⟩,mem_univ _⟩
    intro j
    have hji : height (F j) ≤ height (F i) := hmax _ (mem_univ j)
    by_contra hh
    have hpos := (Nat.pos_of_ne_zero hh).trans_le hji
    obtain ⟨x,y,hb⟩ := exists_bag (F i) hpos
    obtain ⟨u,v,hu,hv,ne,he⟩ := cycle_neighbors hn h i
    apply he
    have ht (k : Fin n) (hk : G.adj (F i) (F k)) :
        F k ∈ ({F i,x,y} : Finset _) := by
      have hx := hb.earlier G _ (hmax _ (mem_univ k)) hk
      simp only [mem_insert,mem_singleton]
      exact Or.inr hx
    exact hb.clique G _ (ht _ hu) _ (ht _ hv) ne
  choose f hf using fun i => at_core (hz i)
  exact ⟨f,funext hf⟩

lemma cycle_map {W : Type} {E' : W → W → Prop} {u : W → V} {g : Fin n → W}
    (h : InducedCycle E (u ∘ g)) (he : ∀ i j, E (u i) (u j) ↔ E' i j) :
    InducedCycle E' g :=
  ⟨fun _ _ eq => h.1 (congrArg u eq),fun i j => (he _ _).symm.trans (h.2 i j)⟩

theorem no_anti_cycle (G : Core L) (hn : 5 ≤ n) (F : Fin n → Node L) :
    ¬ InducedCycle (anti G.rel) F := by
  intro hc
  have hh (i j : Fin n) (hne : i ≠ j) (hnr : ¬ near i j) : part (F i) ≠ part (F j) := by
    apply G.cross
    by_contra he
    exact hnr ((hc.2 i j).mp ⟨hc.1.ne hne,he⟩)
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  let i₂ : Fin n := ⟨2,by omega⟩
  let i₃ : Fin n := ⟨3,by omega⟩
  let i₄ : Fin n := ⟨4,by omega⟩
  have h₁ := hh i₀ i₂ (by simp [i₀,i₂]) (by unfold near;dsimp [i₀,i₂];omega)
  have h₂ := hh i₀ i₃ (by simp [i₀,i₃]) (by unfold near;dsimp [i₀,i₃];omega)
  have h₃ := hh i₁ i₃ (by simp [i₁,i₃]) (by unfold near;dsimp [i₁,i₃];omega)
  have h₄ := hh i₁ i₄ (by simp [i₁,i₄]) (by unfold near;dsimp [i₁,i₄];omega)
  have h₅ := hh i₂ i₄ (by simp [i₂,i₄]) (by unfold near;dsimp [i₂,i₄];omega)
  have equal (x y z : Bool) (hy : x ≠ y) (hz : x ≠ z) : y = z := by
    cases x <;> cases y <;> cases z <;> first | rfl | contradiction
  exact h₅ ((equal _ _ _ h₁ h₂).trans (equal _ _ _ h₃ h₄))

theorem no_fan_cycle (ho : L%2=1) (hn : 5 ≤ n) (F : Fin n → Node L) :
    ¬ InducedCycle (fan L ho).rel F := by
  intro hc
  by_cases h : ∃ i, (F i).val = 0
  · obtain ⟨i,hi⟩ := h
    have same (j : Fin n) (hj : ¬ near i j) : part (F j) = true := by
      have hno : (F j).val % 2 ≠ 1 := fun hp =>
        hj ((hc.2 _ _).mp (Or.inr (Or.inr (Or.inl ⟨hi,hp⟩))))
      simp [part]
      omega
    obtain ⟨_,h₂,_,h₄,_⟩ := far_step hn i
    exact (fan L ho).cross _ _ ((hc.2 _ _).mpr (near_step _))
      ((same _ h₂).trans (same _ h₄).symm)
  · push Not at h
    obtain ⟨i,_,hm⟩ := (univ : Finset (Fin n)).exists_max_image (fun j => (F j).val)
      ⟨⟨0,by omega⟩,mem_univ _⟩
    have hh (j : Fin n) (hj : near i j) : (F j).val + 1 = (F i).val := by
      have hi := h i
      have hj' := h j
      have hle : (F j).val ≤ (F i).val := hm j (mem_univ _)
      have he := (hc.2 i j).mpr hj
      simp only [fan] at he
      omega
    obtain ⟨h₀,h₁,_⟩ := prev_next hn i
    exact h₁ (hc.1 (Fin.ext (Nat.add_right_cancel ((hh _ h₀).trans
      (hh _ (near_step _)).symm))))

theorem fan_weakly_chordal (L : ℕ) (ho : L%2=1) : WeaklyChordal (fan L ho).adj := by
  intro n hn F
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := cycle_core (G:=fan L ho) hn (Or.inl h)
    exact no_fan_cycle ho hn g (cycle_map h (fun _ _ => Iff.rfl))
  · intro h
    obtain ⟨g,rfl⟩ := cycle_core (G:=fan L ho) hn (Or.inr h)
    apply no_anti_cycle (fan L ho) hn g
    apply cycle_map h
    intro i j
    simp [anti,node,Core.adj]

end P11.Chain
