module

public import P11.WedgeBridge
public import P11.Poset

@[expose] public section

/-!
# From a transitive order on graph nonedges to simultaneous colorability

Equip the vertices with the partial order induced by the oriented nonedges.
The real-valued poset packing theorem implies an actual coloring of each
binary profile. The result applies to any injective numerical ordering.
-/
open Matrix Finset Function
noncomputable section
namespace P11
namespace Wedge

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
  {E : V → V → Prop} {r : V → ℕ} {d k : ℕ} {S : Finset V}

/-- A linear order whose increasing nonedges are transitively closed. -/
structure Ranked (E : V → V → Prop) (r : V → ℕ) : Prop where
  inj : Injective r
  symm : ∀ v w, E v w → E w v
  loopless : ∀ v, ¬ E v v
  trans : ∀ x y z, r x < r y → r y < r z → ¬ E x y → ¬ E y z → ¬ E x z

omit [Fintype V] in
lemma ranked_list (l : List V) (hall : ∀ v, v ∈ l)
    (hs : ∀ v w, E v w → E w v) (hl : ∀ v, ¬ E v v)
    (ht : ∀ x y z, l.idxOf x < l.idxOf y → l.idxOf y < l.idxOf z →
      ¬ E x y → ¬ E y z → ¬ E x z) :
    Ranked E (fun v => l.idxOf v) :=
  ⟨fun x _ he => (List.idxOf_inj (hall x)).mp he,hs,hl,ht⟩

omit [Fintype V] in
theorem ranked_pairwise {R : V → V → Prop} (s : List V)
    (so : s.Pairwise (fun i j => E i j ∨ R i j)) (sa : ∀ i, i ∈ s)
    (trans : ∀ i j k, R i j → R j k → R i k) (sep : ∀ i j, R i j → ¬ E i j)
    (symm : ∀ i j, E i j → E j i) (loopless : ∀ i, ¬ E i i) :
    Ranked E (fun v => s.idxOf v) := by
  apply ranked_list s sa symm loopless
  have rel (i j : V) (hi : s.idxOf i < s.idxOf j) (hne : ¬ E i j) : R i j := by
    have h1 := List.idxOf_lt_length_iff.mpr (sa i)
    have h2 := List.idxOf_lt_length_iff.mpr (sa j)
    have hh : E s[s.idxOf i] s[s.idxOf j] ∨ R s[s.idxOf i] s[s.idxOf j] :=
      List.pairwise_iff_getElem.mp so _ _ h1 h2 hi
    rw [List.getElem_idxOf h1,List.getElem_idxOf h2] at hh
    exact hh.resolve_left hne
  intro x y z hxy hyz exy eyz
  exact sep x z (trans x y z (rel _ _ hxy exy) (rel _ _ hyz eyz))

@[instance_reducible] def Ranked.order (h : Ranked E r) : PartialOrder V where
  le x y := x = y ∨ r x < r y ∧ ¬ E x y
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl|⟨h₁,e₁⟩
    · exact hyz
    rcases hyz with rfl|⟨h₂,e₂⟩
    · exact Or.inr ⟨h₁,e₁⟩
    exact Or.inr ⟨h₁.trans h₂,h.trans _ _ _ h₁ h₂ e₁ e₂⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with he|⟨h₁,_⟩
    · exact he
    rcases hyx with he|⟨h₂,_⟩
    · exact he.symm
    exact False.elim (h₁.not_ge h₂.le)

omit [Fintype V] [DecidableEq V] in
lemma Ranked.inco (h : Ranked E r) : E = @Poset.inco V h.order := by
  funext x y
  apply propext
  change E x y ↔ ¬ ((x = y ∨ r x < r y ∧ ¬ E x y) ∨
                        (y = x ∨ r y < r x ∧ ¬ E y x))
  constructor
  · intro he
    rintro ((hxy|⟨_,hn⟩)|(hyx|⟨_,hn⟩))
    · subst y; exact h.loopless _ he
    · exact hn he
    · subst y; exact h.loopless _ he
    · exact hn (h.symm _ _ he)
  · intro he
    by_contra hn
    rcases lt_trichotomy (r x) (r y) with hlt|heq|hgt
    · exact he (Or.inl (Or.inr ⟨hlt,hn⟩))
    · exact he (Or.inl (Or.inl (h.inj heq)))
    · exact he (Or.inr (Or.inr ⟨hgt,fun e => hn (h.symm _ _ e)⟩))

omit [Fintype V] in
lemma paint_of_rounding (h : Rounded (Fin k) E (House.binary S)) :
    Slice.Paint E k S := by
  obtain ⟨Ω,_,μ,σ,hl⟩ := h
  have hp : ∃ o, 0 < μ o := by
    by_contra! hn
    have h0 : ∑ o, μ o ≤ 0 := sum_nonpos (fun i _ => hn i)
    rw [hl.one] at h0
    norm_num at h0
  obtain ⟨o,ho⟩ := hp
  have ha (v : S) : ∃ c, σ o v.val = some c := by
    have hs : ∑ i, μ i * (1-select (σ i v.val)) = 0 := by
      simp [mul_sub,sum_sub_distrib,hl.one,hl.marg,House.binary,v.property]
    have hh : μ o * (1-select (σ o v.val)) ≤ 0 :=
      (single_le_sum (f:=fun i => μ i * (1-select (σ i v.val)))
        (fun i _ => mul_nonneg (hl.nonneg i) (sub_nonneg.mpr (select_le_one _)))
        (mem_univ o)).trans_eq hs
    cases hv : σ o v.val with
    | some c => exact ⟨c,rfl⟩
    | none => simp [hv,select,ho.not_ge] at hh
  choose c hc using ha
  refine ⟨c,?_⟩
  intro i j he heq
  exact hl.proper o ho _ _ he _ (hc i) ((hc j).trans (congrArg some heq.symm))

theorem Ranked.paint_iff (h : Ranked E r) :
    Slice.Paint E k S ↔ ∀ T, House.Clique E T → (T ∩ S).card ≤ k := by
  constructor
  · intro hp T hc
    rw [inter_comm]
    exact hp.bound hc
  · intro hs
    apply paint_of_rounding
    let : PartialOrder V := h.order
    have he : E = Poset.inco (V:=V) := h.inco
    rw [he] at hs ⊢
    apply Poset.pack_iff.mpr
    refine ⟨Slice.binary_mem_cube _,?_⟩
    intro T hc
    have hh : ((T ∩ S).card : ℝ) ≤ k := Nat.cast_le.mpr (hs T hc)
    simpa [House.binary] using hh

lemma BiPaint.budget (h : BiPaint E d k S) (hk : k ≤ d) : Budget E d k S := by
  intro T hc
  have h1 := h.1.bound hc
  have h2 := h.2.bound hc
  have he : Sᶜ ∩ T = T \ S := by ext; simp [and_comm]
  rw [he] at h2
  rw [inter_comm] at h1
  exact ⟨h1,by omega⟩

theorem Ranked.budget_paint (h : Ranked E r) (hb : Budget E d k S) :
    BiPaint E d k S := by
  refine ⟨h.paint_iff.mpr (fun T hc => (hb T hc).1),h.paint_iff.mpr ?_⟩
  intro T hc
  have he : T ∩ Sᶜ = T \ S := by ext; simp
  rw [he]
  have hh := (hb T hc).2
  omega

theorem Ranked.budget_iff (h : Ranked E r) :
    Budget E d k S ↔ k ≤ d ∧ BiPaint E d k S := by
  constructor
  · intro hb
    have ht := (hb ∅ (by simp [House.Clique])).2
    exact ⟨by simpa using ht,h.budget_paint hb⟩
  · exact fun ⟨hk,hp⟩ => hp.budget hk

theorem Ranked.bipaint_iff {p : V → ℝ} (h : Ranked E r) (hk : k ≤ d) :
    Weighted E d k p ↔ p ∈ Slice.hull (BiPaint E d k) := by
  have he : Budget E d k = BiPaint E d k := funext fun _ =>
    propext (h.budget_iff.trans (and_iff_right hk))
  rw [weighted_iff,he]

end Wedge
end P11