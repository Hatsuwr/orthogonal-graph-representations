module

public import P11.Simplicial

@[expose] public section

/-!
# Perfect graphs and true-twin replication

For a map f from a new vertex set to the old one, each fiber is made into
a clique. Induction on the number of vertices under consideration avoids
a separate change-of-vertex-type induction for each newly created twin.
-/
open Finset Function
noncomputable section
namespace P11

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {E : V → V → Prop} {F : W → W → Prop} {A B R Q S : Finset W} {f : W → V}

def copies (E : V → V → Prop) (f : W → V) (x y : W) :=
  E (f x) (f y) ∨ x ≠ y ∧ f x = f y

omit [DecidableEq W] [DecidableEq V] in
lemma Perfect.no_loop (h : Perfect E) (v : V) : ¬ E v v := by
  obtain ⟨R,g,_,_,hg⟩ := h {v}
  exact fun he => hg.2 _ (mem_singleton_self _) _ (mem_singleton_self _) he rfl

lemma Perfect.of_inj (h : Perfect E) (hs : Set.InjOn f S) :
    Cert (copies E f) S := by
  classical
  obtain ⟨T,g,hT,hc,hg⟩ := h (S.image f)
  let R := S.filter (fun x => f x ∈ T)
  have he (x : W) : ∃ y : W, x ∈ S → y ∈ R ∧ f y = g (f x) := by
    by_cases hx : x ∈ S
    · have hi := hg.1 _ (mem_image_of_mem f hx)
      obtain ⟨y,hy,hy'⟩ := mem_image.mp (hT hi)
      exact ⟨y,fun _ => ⟨mem_filter.mpr ⟨hy,hy'.symm ▸ hi⟩,hy'⟩⟩
    · exact ⟨x, fun hx' => False.elim (hx hx')⟩
  choose k hk using he
  refine ⟨R,k,filter_subset _ _,?_,fun x hx => (hk x hx).1,?_⟩
  · intro x hx y hy hn
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    obtain ⟨hy,hj⟩ := mem_filter.mp hy
    exact Or.inl (hc _ hi _ hj fun h => hn (hs hx hy h))
  · intro x hx y hy hxy h'
    have hg' : g (f x) = g (f y) := (hk _ hx).2.symm.trans
      ((congrArg f h').trans (hk _ hy).2)
    rcases hxy with hxy|⟨hne,heq⟩
    · exact hg.2 _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) hxy hg'
    · exact hne (hs hx hy heq)

lemma Palette.enlarge {g : W → W} (h : Palette F A R g)
    (hr : R ⊆ Q) (z : W) (hz : z ∈ Q) (hz' : z ∉ R)
    (ind : ∀ i ∈ S, i ∉ A → ∀ j ∈ S, j ∉ A → ¬ F i j) :
    ∃ t, Palette F S Q t := by
  let t i := if i ∈ A then g i else z
  refine ⟨t,?_,?_⟩
  · intro i _
    by_cases hi : i ∈ A
    · simp [t,hi,hr (h.1 _ hi)]
    · simp [t,hi,hz]
  · intro i hi j hj e
    by_cases ia : i ∈ A <;> by_cases ja : j ∈ A
    · simpa only [t,ite_eq_left ia,ite_eq_left ja] using h.2 _ ia _ ja e
    · simp only [t,ite_eq_left ia,ite_eq_right ja]
      exact fun he => hz' (he ▸ h.1 _ ia)
    · simp only [t,ite_eq_right ia,ite_eq_left ja]
      exact fun he => hz' (he.symm ▸ h.1 _ ja)
    · exact False.elim (ind _ hi ia _ hj ja e)

omit [DecidableEq W] [DecidableEq V] in
lemma copies.agree {v w z : W} (h : f v = f w) (hne : w ≠ z) :
    copies E f v z → copies E f w z := by
  rintro (he|⟨_,he⟩)
  · exact Or.inl (h ▸ he)
  · exact Or.inr ⟨hne,h.symm.trans he⟩

omit [DecidableEq W] [DecidableEq V] in
lemma copies.agree' {v w z : W} (h : f v = f w) (hne : w ≠ z) :
    copies E f z v → copies E f z w := by
  rintro (he|⟨_,he⟩)
  · exact Or.inl (h ▸ he)
  · exact Or.inr ⟨hne.symm,he.trans h⟩

omit [DecidableEq V] in
theorem Perfect.replicate (h : Perfect E) (f : W → V) : Perfect (copies E f) := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hinj : Set.InjOn f S
    · exact h.of_inj hinj
    unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨x,hx,y,hy,hxy,hne⟩ := hinj
    change x ∈ S at hx
    change y ∈ S at hy
    let A := S.erase y
    have hA : A ⊂ S := erase_ssubset hy
    have hxa : x ∈ A := mem_erase.mpr ⟨hne,hx⟩
    obtain ⟨R,g,hR,hc,hg⟩ := ih A hA
    let B := A.filter (fun i => i = x ∨ g i ≠ g x)
    have hB : B ⊆ A := filter_subset _ _
    obtain ⟨Q,u,hQ,hq,hu⟩ := ih B (Finset.ssubset_of_subset_of_ssubset hB hA)
    rcases lt_or_ge Q.card R.card with hn|hn
    · have hn' : Q.card ≤ (R.erase (g x)).card := by
        rw [card_erase_of_mem (hg.1 _ hxa)]
        omega
      obtain ⟨t,ht⟩ := hu.recolor hn'
      have hb (i : W) (hi : i ∈ S) (hb : i ∉ B) :
          (i = y ∨ i ∈ A ∧ g i = g x) ∧ i ≠ x := by
        by_cases hi' : i = y
        · exact ⟨Or.inl hi',hi' ▸ hne.symm⟩
        · have ha : i ∈ A := mem_erase.mpr ⟨hi',hi⟩
          have hp : ¬(i = x ∨ g i ≠ g x) := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
          exact ⟨Or.inr ⟨ha,not_not.mp (not_or.mp hp).2⟩,(not_or.mp hp).1⟩
      have ind (i : W) (hi : i ∈ S) (ib : i ∉ B)
          (j : W) (hj : j ∈ S) (jb : j ∉ B) : ¬ copies E f i j := by
        obtain ⟨ha,hix⟩ := hb i hi ib
        obtain ⟨ha',hjx⟩ := hb j hj jb
        intro he
        rcases ha with rfl|⟨hi,ei⟩ <;> rcases ha' with rfl|⟨hj,ej⟩
        · exact he.elim (h.no_loop _) (fun h => h.1 rfl)
        · exact hg.2 _ hxa _ hj (copies.agree hxy.symm hjx.symm he) ej.symm
        · exact hg.2 _ hi _ hxa (copies.agree' hxy.symm hix.symm he) ei
        · exact hg.2 _ hi _ hj he (ei.trans ej.symm)
      obtain ⟨t',ht'⟩ := ht.enlarge (erase_subset _ _) (g x) (hg.1 _ hxa) (notMem_erase _ _) ind
      exact ⟨R,t',hR.trans hA.1,hc,ht'⟩
    · have hxq : x ∈ Q := by
        by_contra hnq
        have hi : Set.InjOn g Q := by
          intro i hi j hj he
          by_contra ne
          exact hg.2 i (hB (hQ hi)) j (hB (hQ hj)) (hq i hi j hj ne) he
        have hm : Set.MapsTo g Q (R.erase (g x)) := by
          intro i hi
          have hxne : i ≠ x := fun e => hnq (e ▸ hi)
          exact mem_erase.mpr ⟨(mem_filter.mp (hQ hi)).2.resolve_left hxne,
            hg.1 _ (hB (hQ hi))⟩
        exact (not_lt.mpr hn) (lt_of_le_of_lt (card_le_card_of_injOn g hm hi)
          (card_lt_card (erase_ssubset (hg.1 _ hxa))))
      have hyq : y ∉ Q := fun h => notMem_erase _ _ (hB (hQ h))
      have hc' : Clique (copies E f) (insert y Q) := by
        intro i hi j hj ne
        rcases mem_insert.mp hi with rfl|hiQ <;> rcases mem_insert.mp hj with rfl|hjQ
        · contradiction
        · by_cases ej : j = x
          · subst j
            exact Or.inr ⟨ne,hxy.symm⟩
          · exact copies.agree hxy ne (hq _ hxq _ hjQ (Ne.symm ej))
        · by_cases ei : i = x
          · subst i
            exact Or.inr ⟨ne,hxy⟩
          · exact copies.agree' hxy ne.symm (hq _ hiQ _ hxq ei)
        · exact hq _ hiQ _ hjQ ne
      obtain ⟨t,ht⟩ := hg.recolor hn
      have ind (i : W) (hi : i ∈ S) (ia : i ∉ A)
          (j : W) (hj : j ∈ S) (ja : j ∉ A) : ¬ copies E f i j := by
        have ei : i = y := Classical.byContradiction fun h => ia (mem_erase.mpr ⟨h,hi⟩)
        have ej : j = y := Classical.byContradiction fun h => ja (mem_erase.mpr ⟨h,hj⟩)
        subst i
        subst j
        exact fun he => he.elim (h.no_loop _) (fun h => h.1 rfl)
      obtain ⟨t',ht'⟩ := ht.enlarge (subset_insert _ _) y (mem_insert_self _ _) hyq ind
      exact ⟨insert y Q,t',insert_subset hy (hQ.trans (hB.trans hA.1)),hc',ht'⟩

end P11