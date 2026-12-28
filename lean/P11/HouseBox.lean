module

public import P11.HouseClique
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-! A unit box with one forbidden all-ones pattern. Its convex hull
uses only finite convex combinations, including at the boundary. -/
noncomputable section
open Finset
namespace P11.House

variable {W : Type}

/-- Nonnegative part of the downward closure of the ordinary convex hull. -/
def lowerHull (B : Set (W → ℝ)) : Set (W → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ ∃ q ∈ convexHull ℝ B, ∀ v, p v ≤ q v}

def cut (k : ℕ) (T : Finset W) : Set (W → ℝ) :=
  {p | (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧ ∑ v ∈ T, p v ≤ (k : ℝ)}

theorem cut_convex (k : ℕ) (T : Finset W) : Convex ℝ (cut k T) := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy s t hs ht hst
  constructor
  · intro v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hs (hx.1 v).1) (mul_nonneg ht (hy.1 v).1),?_⟩
    calc
      _ ≤ s*1+t*1 := add_le_add (mul_le_mul_of_nonneg_left (hx.1 v).2 hs)
        (mul_le_mul_of_nonneg_left (hy.1 v).2 ht)
      _ = _ := by rw [mul_one,mul_one,hst]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    calc
      _ ≤ s*k + t*k := add_le_add (mul_le_mul_of_nonneg_left hx.2 hs)
        (mul_le_mul_of_nonneg_left hy.2 ht)
      _ = _ := by rw [← add_mul,hst,one_mul]

theorem cut_closed (k : ℕ) (T : Finset W) : IsClosed (cut k T) := by
  have h : cut k T = (⋂ v : W, {p : W → ℝ | 0 ≤ p v} ∩ {p | p v ≤ 1}) ∩
      {p | ∑ v ∈ T, p v ≤ (k : ℝ)} := by
    ext p
    simp [cut]
  rw [h]
  apply IsClosed.inter
  · exact isClosed_iInter fun v => (isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_le (continuous_apply v) continuous_const)
  · exact isClosed_le (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const

theorem lowerHull_subset_cut {k : ℕ} {T : Finset W} {B : Set (W → ℝ)}
    (hB : B ⊆ cut k T) : lowerHull B ⊆ cut k T := by
  rintro p ⟨hp,q,hq,hle⟩
  have h := convexHull_min hB (cut_convex k T) hq
  exact ⟨fun v => ⟨hp v,(hle v).trans (h.1 v).2⟩,(sum_le_sum (fun i _ => hle i)).trans h.2⟩

variable [DecidableEq W]

/-- Binary fillings of all the vertices of a subcube force the whole
subcube into any convex set containing those fillings. -/
theorem subcube {C : Set (W → ℝ)} (hC : Convex ℝ C) (F S : Finset W)
    (hdis : Disjoint F S) (hall : ∀ Y ⊆ S, binary (F ∪ Y) ∈ C)
    (q : W → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (fun i => if i ∈ F then 1 else if i ∈ S then q i else 0) ∈ C := by
  induction S using Finset.induction_on generalizing F with
  | empty => simpa using! hall ∅ (subset_refl _)
  | @insert v S hv ih =>
    have hvf : v ∉ F := fun h => disjoint_left.mp hdis h (mem_insert_self _ _)
    have hd : Disjoint F S := Disjoint.mono_right (subset_insert v S) hdis
    have hd' : Disjoint (insert v F) S := by
      intro T h₁ h₂ i hi
      rcases mem_insert.mp (h₁ hi) with rfl | h
      · exact False.elim (hv (h₂ hi))
      · exact False.elim (disjoint_left.mp hd h (h₂ hi))
    have h₀ := ih F hd (fun Y hY => hall Y (hY.trans (subset_insert _ _)))
    have h₁ := ih (insert v F) hd' (by
      intro Y hY
      have h := hall (insert v Y) (insert_subset_insert v hY)
      have eq : insert v F ∪ Y = F ∪ insert v Y := by
        ext i
        simp only [mem_union,mem_insert]
        tauto
      rwa [eq])
    have hm := (convex_iff_add_mem.mp hC) h₁ h₀ (hq v).1
      (sub_nonneg.mpr (hq v).2) (show q v + (1-q v) = 1 by ring)
    convert hm using 1
    funext i
    by_cases hi : i = v
    · subst i; simp [hv,hvf]
    · by_cases hf : i ∈ F <;> by_cases hs : i ∈ S <;>
        simp [hf,hs,hi]
      ring

variable [Fintype W]

/-- A point satisfying the cut lies below a mixture of single omissions.
The mixing coefficients are the normalized deficits on T. -/
theorem omissions {p : W → ℝ} {k : ℕ} {T : Finset W}
    (hc : T.card = k+1) (hp : p ∈ cut k T) :
    ∃ α : W → ℝ, (∀ i ∈ T, 0 ≤ α i) ∧ (∑ i ∈ T, α i) = 1 ∧
      ∀ v, p v ≤ (∑ i ∈ T, α i • binary (univ.erase i)) v := by
  let d := ∑ i ∈ T, (1 - p i)
  have hd : (1:ℝ) ≤ d := by
    unfold d
    rw [sum_sub_distrib,sum_const,hc,nsmul_eq_mul,Nat.cast_succ,mul_one]
    linarith [hp.2]
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd
  let α : W → ℝ := fun i => (1-p i)/d
  have hn (i : W) (_ : i ∈ T) : 0 ≤ α i := div_nonneg
    (sub_nonneg.mpr (hp.1 i).2) hd0.le
  have ht : ∑ i ∈ T, α i = 1 := by
    unfold α
    rw [← Finset.sum_div]
    exact div_self hd0.ne'
  refine ⟨α,hn,ht,?_⟩
  intro v
  rw [Finset.sum_apply]
  have hval : (∑ i ∈ T, (α i • binary (univ.erase i)) v) =
      ∑ i ∈ T, (α i - if v = i then α i else 0) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hv : v = i <;> simp [binary,hv]
  rw [hval, sum_sub_distrib, ht,Finset.sum_ite_eq]
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv]
    have hi : α v ≤ 1 - p v := div_le_self (sub_nonneg.mpr (hp.1 v).2) hd
    linarith
  · rw [ite_eq_right hv,sub_zero]
    exact (hp.1 v).2

theorem lowerHull_omissions {k : ℕ} {T : Finset W} {B : Set (W → ℝ)}
    (hc : T.card = k+1) (h : ∀ i ∈ T, binary (univ.erase i) ∈ B) :
    cut k T ⊆ lowerHull B := by
  intro p hp
  obtain ⟨α,hα,hs,hle⟩ := omissions hc hp
  refine ⟨fun v => (hp.1 v).1, _, ?_, hle⟩
  exact (convex_convexHull ℝ B).sum_mem hα hs
    (fun i hi => subset_convexHull ℝ B (h i hi))

/-- Filling all binary points with at least one missing entry of T
suffices for the ordinary hull. -/
theorem convexHull_omissions {k : ℕ} {T : Finset W} {B : Set (W → ℝ)}
    (hc : T.card = k+1)
    (h : ∀ i ∈ T, ∀ S ⊆ univ.erase i, binary S ∈ B) :
    cut k T ⊆ convexHull ℝ B := by
  intro p hp
  obtain ⟨α,hα,hs,hle⟩ := omissions hc hp
  let m : W → ℝ := ∑ i ∈ T, α i • binary (univ.erase i)
  let q : W → ℝ := fun v => p v / m v
  have hm (v : W) : p v ≤ m v := hle v
  have hm0 (v : W) : 0 ≤ m v := (hp.1 v).1.trans (hm v)
  have hq (v : W) : 0 ≤ q v ∧ q v ≤ 1 := by
    refine ⟨div_nonneg (hp.1 v).1 (hm0 v),?_⟩
    rcases (hm0 v).eq_or_lt with hz | hz
    · simp [q,← hz]
    · exact (div_le_iff₀ hz).mpr (by simpa using hm v)
  let y : W → W → ℝ := fun i v => q v * binary (univ.erase i) v
  have hy (i : W) (hi : i ∈ T) : y i ∈ convexHull ℝ B := by
    have ht := subcube (convex_convexHull ℝ B) ∅ (univ.erase i) (by simp)
      (fun S hS => subset_convexHull ℝ B (by simpa using h i hi S hS)) q hq
    convert ht using 1
    funext v
    by_cases hv : v = i <;> simp [y,binary,hv]
  have he : ∑ i ∈ T, α i • y i = p := by
    funext v
    calc
      _ = q v * m v := by
        unfold m
        rw [Finset.sum_apply, Finset.sum_apply,Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul,y]
        ring
      _ = p v := by
        rcases (hm0 v).eq_or_lt with hz | hz
        · have hp0 := le_antisymm ((hm v).trans hz.ge) (hp.1 v).1
          rw [← hz,mul_zero,hp0]
        · exact div_mul_cancel₀ (p v) hz.ne'
  rw [← he]
  exact (convex_convexHull ℝ B).sum_mem hα hs hy

end P11.House
#print axioms P11.House.convexHull_omissions
#print axioms P11.House.lowerHull_omissions
