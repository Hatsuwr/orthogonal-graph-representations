module

public import P11.Replicate

@[expose] public section

/-! Fractional stable sets by replication of integer demands. -/
open Finset Function
noncomputable section
namespace P11

variable {V W : Type} {E : V → V → Prop} {f : W → V} {S : Finset W}

lemma Clique.copies_image [DecidableEq V] (h : Clique (copies E f) S) :
    Clique E (S.image f) := by
  intro i hi j hj hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact (h x hx y hy (fun e => hn (congrArg _ e))).resolve_right (fun he => hn he.2)

abbrev Clones (m : V → ℕ) := Σ v : V, Fin (m v)

lemma clones_size [DecidableEq V] {m : V → ℕ} (R : Finset (Clones m)) :
    R.card ≤ ∑ v ∈ R.image Sigma.fst, m v := by
  classical
  let g := @Sigma.fst V (fun v => Fin (m v))
  have hsize (v : V) : (R.filter fun i => g i = v).card ≤ m v := by
    let a : Fin (m v) → Clones m := fun i => ⟨v,i⟩
    have ha : (R.filter fun i => g i = v) ⊆ univ.image a := by
      rintro ⟨x,i⟩ hx
      have he : x = v := (mem_filter.mp hx).2
      subst v
      exact mem_image_of_mem a (mem_univ i)
    exact (card_le_card ha).trans (card_image_le.trans (by simp))
  have hs := sum_fiberwise_of_maps_to
    (s:=R) (t:=R.image g) (g:=g) (fun _ h => mem_image_of_mem _ h) (fun _ => (1:ℕ))
  calc
    _ = ∑ v ∈ R.image g, (R.filter (fun i => g i = v)).card := by simpa using hs.symm
    _ ≤ _ := sum_le_sum (fun v _ => hsize v)

variable [Fintype V]

theorem Perfect.multicolor (h : Perfect E) (m : V → ℕ) (n : ℕ)
    (hs : ∀ T : Finset V, Clique E T → ∑ v ∈ T, m v ≤ n) :
    ∃ g : ∀ v, Fin (m v) → Fin n, (∀ v, Injective (g v)) ∧
      ∀ v w, E v w → ∀ i j, g v i ≠ g w j := by
  classical
  let f : Clones m → V := Sigma.fst
  obtain ⟨R,t,_,hc,ht⟩ := h.replicate f univ
  have hn : Fintype.card R ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (clones_size R).trans (hs _ hc.copies_image)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  let g (x : Clones m) := e ⟨t x,ht.1 _ (mem_univ _)⟩
  have hg (x y : Clones m) (he : copies E f x y) : g x ≠ g y := by
    intro hh
    exact ht.2 _ (mem_univ _) _ (mem_univ _) he
      (congrArg ((↑) : R → Clones m) (e.injective hh))
  refine ⟨fun v i => g ⟨v,i⟩,?_,fun _ _ h _ _ => hg _ _ (Or.inl h)⟩
  intro v i j he
  by_contra hne
  exact hg ⟨v,i⟩ ⟨v,j⟩ (Or.inr ⟨fun h => hne (eq_of_heq (Sigma.mk.inj h).2),rfl⟩) he

theorem Perfect.integer_round (h : Perfect E) (m : V → ℕ) (n : ℕ)
    (hn : 0 < n) (hs : ∀ T : Finset V, Clique E T → ∑ v ∈ T, m v ≤ n) :
    Rounded Unit E (fun v => (m v : ℝ) / n) := by
  classical
  obtain ⟨g,hi,hg⟩ := h.multicolor m n hs
  let B v := univ.image (g v)
  let σ (i : Fin n) (v : V) := if i ∈ B v then some () else none
  let μ (_ : Fin n) := (n : ℝ)⁻¹
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ⟨Fin n,inferInstance,μ,σ,?_⟩
  constructor
  · intro i
    unfold μ
    positivity
  · simp [μ,hn']
  · intro i _ v w e a hv hw
    unfold σ at hv hw
    split at hv <;> try contradiction
    split at hw <;> try contradiction
    rename_i hx hy
    obtain ⟨x,_,ex⟩ := mem_image.mp hx
    obtain ⟨y,_,ey⟩ := mem_image.mp hy
    exact hg v w e x y (ex.trans ey.symm)
  · intro v
    have he (i : Fin n) : select (σ i v) = if i ∈ B v then (1:ℝ) else 0 := by
      by_cases h : i ∈ B v <;> simp [σ,h,select]
    simp only [he,μ,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter]
    simp [B,card_image_of_injective _ (hi v),div_eq_mul_inv,mul_comm]

end P11