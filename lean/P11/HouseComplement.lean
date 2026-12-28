module

public import P11.HouseHull

@[expose] public section

/-! A complementary trace test shows exactly when the one-cut lower hull
also describes the ordinary convex hull in the fixed vertex dimension. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace P11.House

variable {W : Type} [Fintype W] [DecidableEq W] {G : W → W → Prop}
  {𝕜 : Type} [RCLike 𝕜] {k : ℕ} {T : Finset W} {p : W → ℝ}

theorem complement_feasible (hk : k ≤ Fintype.card W) {M : Matrix W W 𝕜} {u : W → W → 𝕜}
    (h : Feasible G k p M u) :
    Feasible G (Fintype.card W - k) (fun i => 1 - p i) (1-M) u := by
  have hr : p ∈ raw 𝕜 G k := ⟨M,u,h⟩
  obtain ⟨hp,hc,ht,hu,ho,_,hv⟩ := h
  refine ⟨hc,?_,?_,hu,ho,fun v => sub_nonneg.mpr (raw_box hr v).2,?_⟩
  · rwa [sub_sub_cancel]
  · rw [trace_sub,trace_one,ht,Nat.cast_sub hk]
  · intro v
    rw [sub_mulVec,one_mulVec,dotProduct_sub,hu,hv,RCLike.ofReal_sub,RCLike.ofReal_one]

theorem complement_raw (hk : k ≤ Fintype.card W) (h : p ∈ raw 𝕜 G k) :
    (fun i => 1 - p i) ∈ raw 𝕜 G (Fintype.card W - k) := by
  obtain ⟨M,u,h⟩ := h
  exact ⟨1-M,u,complement_feasible hk h⟩

theorem complement_projective (hk : k ≤ Fintype.card W) (h : p ∈ projective 𝕜 G k) :
    (fun i => 1 - p i) ∈ projective 𝕜 G (Fintype.card W - k) := by
  obtain ⟨M,u,h,hM⟩ := h
  refine ⟨1-M,u,complement_feasible hk h,?_⟩
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hM,sub_self,sub_zero]

theorem clique_lower (hk : k ≤ Fintype.card W) (h : p ∈ raw 𝕜 G k) (hT : Clique G T) :
    (T.card : ℝ) - ((Fintype.card W - k : ℕ) : ℝ) ≤ ∑ i ∈ T, p i := by
  have ht := clique_bound (complement_raw hk h) hT
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  linarith

theorem sole_hull_iff (𝕜 : Type) [RCLike 𝕜] (hG : Perfect G) (hT : Sole G k T)
    {B : Set (W → ℝ)} (hsub : projective 𝕜 G k ⊆ B) (hsup : B ⊆ raw 𝕜 G k) :
    convexHull ℝ B = cut k T ↔ 2*k+1 ≤ Fintype.card W := by
  refine ⟨?_,fun hn => sole_hull 𝕜 hG hT hn hsub hsup⟩
  intro he
  have hk : k ≤ Fintype.card W := by
    have h := card_le_univ T
    rw [hT.1] at h
    omega
  let l : ℝ := (T.card : ℝ) - ((Fintype.card W - k : ℕ) : ℝ)
  let R := {z : W → ℝ | l ≤ ∑ i ∈ T, z i}
  have hc : Convex ℝ R := by
    apply convex_iff_add_mem.mpr
    intro x hx y hy s t hs ht hst
    change l ≤ ∑ i ∈ T, (s • x + t • y) i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    calc
      l = s*l + t*l := by rw [← add_mul,hst,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have hinc : convexHull ℝ B ⊆ R :=
    convexHull_min (fun _ h => clique_lower hk (hsup h) hT.2.1) hc
  rw [he] at hinc
  have hz : (0 : W → ℝ) ∈ R := hinc (by simp [cut])
  have hle : (T.card : ℝ) ≤ ((Fintype.card W - k : ℕ) : ℝ) := by
    simpa [R,l] using hz
  have hh : T.card ≤ Fintype.card W - k := by exact_mod_cast hle
  rw [hT.1] at hh
  omega

theorem complement_nonconvex (hk : k ≤ Fintype.card W) (h : ¬ Convex ℝ (raw 𝕜 G k)) :
    ¬ Convex ℝ (raw 𝕜 G (Fintype.card W - k)) := by
  intro hc
  apply h
  apply convex_iff_add_mem.mpr
  intro x hx y hy s t hs ht hst
  have hw := (convex_iff_add_mem.mp hc) (complement_raw hk hx) (complement_raw hk hy) hs ht hst
  have hz := complement_raw (Nat.sub_le (Fintype.card W) k) hw
  rw [Nat.sub_sub_self hk] at hz
  convert hz using 1
  funext v
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith

end P11.House
#print axioms P11.House.sole_hull_iff
#print axioms P11.House.complement_nonconvex
