module

public import P11.HousePair
public import P11.HouseHull

@[expose] public section

/-! The missing midpoint is separated from every raw capture by a
one-sided coordinate gap, for every rank and both fields. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {𝕜 J K L : Type} [RCLike 𝕜] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

omit [DecidableEq J] [Fintype K] in
theorem add_ray (u : K → J → 𝕜) (a : J → 𝕜)
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i=j then 1 else 0)
    (ha : star a ⬝ᵥ a = 1) (ho : ∀ i, star (u i) ⬝ᵥ a = 0) :
    let v : Option K → J → 𝕜 := fun i => i.elim a u
    ∀ i j, star (v i) ⬝ᵥ v j = if i=j then 1 else 0 := by
  intro v
  rintro (_ | i) (_ | j)
  · simpa [v] using ha
  · have h : star a ⬝ᵥ u j = 0 := by rw [star_dotProduct,ho,star_zero]
    simpa [v] using h
  · simpa [v] using ho i
  · simpa [v] using hu i j

theorem trace_two_rays {M : Matrix J J 𝕜} (hM : M.PosSemidef) (hc : (1-M).PosSemidef)
    (u : K → J → 𝕜) (a b : J → 𝕜) {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i=j then 1 else 0)
    (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1)
    (hs : ‖star a ⬝ᵥ b‖ ^ 2 ≤ (1/2:ℝ))
    (hfa : 1-ε ≤ energy M a) (hfb : 1-ε ≤ energy M b)
    (hxa : ∀ i, star (u i) ⬝ᵥ a = 0) (hxb : ∀ i, star (u i) ⬝ᵥ b = 0) :
    (2-(4+2*Real.sqrt 2)*ε) + ∑ i, energy M (u i) ≤ RCLike.re M.trace := by
  obtain ⟨v,hv,hav,ho,hbudget⟩ := two_ray_budget hc a b ha hb hs he hfa hfb
  let f : Option K → J → 𝕜 := fun i => i.elim a u
  let g : Option (Option K) → J → 𝕜 := fun i => i.elim v f
  have hf : ∀ i, star (f i) ⬝ᵥ v = 0 := by
    rintro (_ | i)
    · exact hav
    · exact ho (u i) (hxa i) (hxb i)
  have ht := trace_budget hM g (add_ray f v (add_ray u a hu ha hxa) hv hf)
  rw [Fintype.sum_option,Fintype.sum_option] at ht
  simp only [g,f,Option.elim] at ht
  linarith

/-- Coordinatewise midpoint of two distinct omitted-tip indicators. -/
def mid (i j : L) : V K L → ℝ := (1/2 : ℝ) • endpoint i + (1/2 : ℝ) • endpoint j

theorem common_neighbors (f : L ↪ K) (i : L) :
    let S := ((mainClique f).erase anchor).erase (tip i)
    S.card + 1 = Fintype.card K ∧ Clique (Adj f) S ∧
      (∀ v ∈ S, Adj f v anchor ∧ Adj f v (axis (f i))) := by
  intro S
  have ha : anchor ∈ mainClique f := by simp [mainClique,anchor,axis]
  have hi : tip i ∈ (mainClique f).erase anchor := by simp [mainClique,anchor,axis,tip]
  have hsub : S ⊆ mainClique f := (erase_subset _ _).trans (erase_subset _ _)
  have hcl := (sole f).2.1
  refine ⟨?_,fun v hv w hw => hcl v (hsub hv) w (hsub hw),?_⟩
  · have h₀ := card_erase_add_one ha
    have h₁ := card_erase_add_one hi
    rw [mainClique_card] at h₀
    unfold S
    omega
  · intro v hv
    obtain ⟨hne,hh⟩ := mem_erase.mp hv
    refine ⟨hcl v (hsub hv) anchor ha (mem_erase.mp hh).1,?_⟩
    rcases v with j | _ | m
    · intro hji
      exact (mem_sdiff.mp (hsub hv)).2 (mem_image.mpr ⟨i,mem_univ _,by
        change axis _ = axis _
        rw [hji]⟩)
    · exact False.elim ((mem_erase.mp hh).1 rfl)
    · intro hmi
      exact hne (congrArg (tip (K:=K)) (f.injective hmi))

theorem remaining_mass (f : L ↪ K) (i j : L) (p : V K L → ℝ) {ε : ℝ}
    (hp : ∀ v, mid i j v - ε ≤ p v) :
    let S := ((mainClique f).erase anchor).erase (tip i)
    ((Fintype.card K : ℝ)-1)*(1-ε) - 1/2 ≤ ∑ v ∈ S, p v := by
  intro S
  have hs : (S.card : ℝ) + 1 = Fintype.card K := by
    exact_mod_cast (common_neighbors f i).1
  have hcount : (S.card : ℝ) = Fintype.card K - (1:ℝ) := by linarith
  calc
    _ ≤ ∑ v ∈ S, ((1-ε) - if tip j = v then (1/2:ℝ) else 0) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcount,Finset.sum_ite_eq]
      split <;> linarith
    _ ≤ _ := by
      refine sum_le_sum fun v hv => le_trans ?_ (hp v)
      have hvi : v ≠ tip i := (mem_erase.mp hv).1
      by_cases hvj : v = tip j
      · simp [mid,endpoint,hvj,show tip j ≠ (tip i : V K L) by rwa [hvj] at hvi]
        linarith
      · simp [mid,endpoint,hvi,hvj,Ne.symm hvj]
        linarith

theorem near_midpoint_axis {f : L ↪ K} {p : V K L → ℝ}
    {M : Matrix (V K L) (V K L) 𝕜} {u : V K L → V K L → 𝕜}
    (h : Feasible (Adj f) (Fintype.card K) p M u)
    {ε : ℝ} (he : 0 ≤ ε) {i j : L} (hp : ∀ v, mid i j v - ε ≤ p v)
    (hs : ‖star (u anchor) ⬝ᵥ u (axis (f i))‖ ^ 2 ≤ (1/2:ℝ)) :
    1 ≤ (2 * (Fintype.card K : ℝ) + 6 + 4*Real.sqrt 2)*ε := by
  obtain ⟨hM,hc,ht,hu,ho,_,hv⟩ := h
  let S := ((mainClique f).erase anchor).erase (tip i)
  have hs' : Clique (Adj f) S := (common_neighbors f i).2.1
  have hx (v : S) : Adj f v.val anchor ∧ Adj f v.val (axis (f i)) :=
    (common_neighbors f i).2.2 _ v.property
  have hu' (v w : S) : star (u v.val) ⬝ᵥ u w.val = if v=w then 1 else 0 := by
    by_cases hne : v=w
    · simp [hne,hu]
    · rw [ite_eq_right hne]
      exact ho _ _ (hs' _ v.property _ w.property (fun eq => hne (Subtype.ext eq)))
  have hq (v : V K L) : energy M (u v) = p v := by
    rw [energy,hv,RCLike.ofReal_re]
  have hfa : 1-ε ≤ energy M (u anchor) := by
    rw [hq]
    have hh := hp anchor
    norm_num [mid,endpoint,anchor,tip] at hh
    exact sub_le_iff_le_add.mpr hh
  have hfb : 1-ε ≤ energy M (u (axis (f i))) := by
    rw [hq]
    have hh := hp (axis (f i))
    norm_num [mid,endpoint,axis,tip] at hh
    exact sub_le_iff_le_add.mpr hh
  have hbudget := trace_two_rays hM hc (fun v : S => u v.val) (u anchor) (u (axis (f i)))
    he hu' (hu _) (hu _) hs hfa hfb (fun v => ho _ _ (hx v).1) (fun v => ho _ _ (hx v).2)
  simp only [hq,ht,RCLike.natCast_re] at hbudget
  rw [← show ∑ v ∈ S, p v = ∑ v : S, p v.val from (Finset.sum_attach S p).symm] at hbudget
  have hlo : ((Fintype.card K : ℝ)-1)*(1-ε) - 1/2 ≤ ∑ v ∈ S, p v :=
    remaining_mass f i j p hp
  linarith

theorem midpoint_budget {f : L ↪ K} {p : V K L → ℝ}
    (h : p ∈ raw 𝕜 (Adj f) (Fintype.card K))
    {ε : ℝ} (he : 0 ≤ ε) {i j : L} (hij : i ≠ j) (hp : ∀ v, mid i j v - ε ≤ p v) :
    1 ≤ (2 * (Fintype.card K : ℝ) + 6 + 4*Real.sqrt 2)*ε := by
  obtain ⟨M,u,h⟩ := h
  have hu := h.2.2.2.1
  have ho := h.2.2.2.2.1
  have hsq := squared_overlap (u anchor) (u (axis (f i))) (u (axis (f j)))
    (hu _) (hu _) (hu _) (ho _ _ (fun heq => hij (f.injective heq)))
  by_cases hs : ‖star (u anchor) ⬝ᵥ u (axis (f i))‖ ^ 2 ≤ (1/2:ℝ)
  · exact near_midpoint_axis h he hp hs
  · have hp' : ∀ v, mid j i v - ε ≤ p v := by
      simpa only [mid,add_comm] using hp
    exact near_midpoint_axis h he hp' (by linarith)

theorem midpoint_gap {f : L ↪ K} {p : V K L → ℝ}
    (h : p ∈ raw 𝕜 (Adj f) (Fintype.card K)) {i j : L} (hij : i ≠ j) :
    ∃ v, 1 / (2 * (Fintype.card K : ℝ) + 12) < mid i j v - p v := by
  by_contra! hn
  let d := 2 * (Fintype.card K : ℝ) + 12
  have hd : 0 < d := by unfold d; positivity
  have hε : 0 ≤ 1 / d := by positivity
  have hp (v : V K L) : mid i j v - 1/d ≤ p v := by
    have hv : mid i j v - p v ≤ 1/d := hn v
    linarith
  have hbudget := midpoint_budget h hε hij hp
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hd,one_mul] at hbudget
  have hroot : Real.sqrt 2 < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold d at hbudget
  linarith

end P11.House
#print axioms P11.House.midpoint_budget
#print axioms P11.House.midpoint_gap
