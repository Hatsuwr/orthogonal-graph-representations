module

public import P11.HouseGraph

@[expose] public section

/-! Raw coordinate captures with the exact ambient space and trace
convention of Carli Silva, Coutinho, Oliveira and Tunçel, §5.3. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {W K L : Type} [Fintype W] [DecidableEq W]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- Put R = ℝ for the original definition. R = ℂ is its Hermitian version.
The vectors and contraction are indexed by the actual vertex set. -/
def Feasible {𝕜 : Type} [RCLike 𝕜] (G : W → W → Prop) (k : ℕ)
    (p : W → ℝ) (M : Matrix W W 𝕜) (u : W → W → 𝕜) : Prop :=
  M.PosSemidef ∧ (1-M).PosSemidef ∧ M.trace = (k : 𝕜) ∧
  (∀ v, star (u v) ⬝ᵥ u v = 1) ∧
  (∀ v w, G v w → star (u v) ⬝ᵥ u w = 0) ∧
  (∀ v, 0 ≤ p v) ∧ ∀ v, star (u v) ⬝ᵥ M *ᵥ u v = (p v : 𝕜)

def raw (𝕜 : Type) [RCLike 𝕜] (G : W → W → Prop) (k : ℕ) : Set (W → ℝ) :=
  {p | ∃ (M : Matrix W W 𝕜) (u : W → W → 𝕜), Feasible G k p M u}

def projective (𝕜 : Type) [RCLike 𝕜] (G : W → W → Prop) (k : ℕ) : Set (W → ℝ) :=
  {p | ∃ (M : Matrix W W 𝕜) (u : W → W → 𝕜), Feasible G k p M u ∧ M*M=M}

theorem projective_subset (𝕜 : Type) [RCLike 𝕜] (G : W → W → Prop) (k : ℕ) :
    projective 𝕜 G k ⊆ raw 𝕜 G k := by
  rintro p ⟨M,u,h,_⟩
  exact ⟨M,u,h⟩

variable {𝕜 : Type} [RCLike 𝕜]

theorem raw_box {G : W → W → Prop} {k : ℕ} {p : W → ℝ}
    (hp : p ∈ raw 𝕜 G k) (v : W) : 0 ≤ p v ∧ p v ≤ 1 := by
  obtain ⟨M,u,_,hc,_,hu,_,hn,hv⟩ := hp
  have h := hc.re_dotProduct_nonneg (u v)
  rw [sub_mulVec,one_mulVec,dotProduct_sub,hu,hv,map_sub,RCLike.one_re,
    RCLike.ofReal_re] at h
  exact ⟨hn v,sub_nonneg.mp h⟩

/-- Full capture on the axes and anchor forces at least one missing tip. -/
theorem some_tip_zero {f : L ↪ K} {p : V K L → ℝ}
    (hp : p ∈ raw 𝕜 (Adj f) (Fintype.card K))
    (hb : ∀ i, p (axis i) = 1) (ha : p anchor = 1) :
    ∃ l, p (tip l) = 0 := by
  classical
  obtain ⟨M,u,hM,hc,ht,hu,ho,_,hv⟩ := hp
  let x : K → V K L → 𝕜 := fun i =>
    if h : ∃ l, f l = i then u (tip h.choose) else u (axis i)
  have hb' (i j : K) : star (u (axis i)) ⬝ᵥ u (axis j) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · simp [h,hu]
    · rw [ite_eq_right h]
      exact ho _ _ h
  have hbf (i : K) : star (u (axis i)) ⬝ᵥ M *ᵥ u (axis i) = 1 := by
    rw [hv,hb,RCLike.ofReal_one]
  have haf : star (u anchor) ⬝ᵥ M *ᵥ u anchor = 1 := by
    rw [hv,ha,RCLike.ofReal_one]
  have hxa (i : K) : star (x i) ⬝ᵥ u anchor = 0 := by
    unfold x
    split
    · exact ho _ _ (by simp [Adj])
    · next h => exact ho _ _ h
  have hxb (i j : K) (hne : i ≠ j) : star (u (axis j)) ⬝ᵥ x i = 0 := by
    unfold x
    split
    · next h => exact ho _ _ (fun hv => hne (h.choose_spec.symm.trans hv))
    · exact ho _ _ hne.symm
  obtain ⟨i,hi⟩ := obstruction hM hc ht (fun i => u (axis i)) (u anchor) x hb' hbf
    (hu anchor) haf hxa hxb
  unfold x at hi
  split at hi
  · next h =>
      refine ⟨h.choose,?_⟩
      rw [hv] at hi
      exact RCLike.ofReal_eq_zero.mp hi
  · rw [hbf] at hi
    exact False.elim (one_ne_zero hi)

end P11.House
#print axioms P11.House.some_tip_zero
