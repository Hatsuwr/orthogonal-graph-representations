module

public import P11C.Defect

@[expose] public section

/-! The path inequality after converting orthogonal rays to their
marginals, squared cross overlaps and two projective angles per edge.
No planarity or equal-marginal assumption is imposed. -/
noncomputable section
namespace P11C
open Real Finset

theorem shrink {L b : ℝ} (hb : 0 ≤ b) (h : b ≤ L) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q*L = b := by
  rcases eq_or_lt_of_le (hb.trans h) with k|k
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  · exact ⟨b/L,div_nonneg hb k.le,(div_le_one k).mpr h,div_mul_cancel₀ _ k.ne'⟩

theorem flat_cycle {m : ℕ} (hm : 1 ≤ m) : (m:ℝ)-1 ≤ benchmark m := by
  let w : ℕ → Point := fun _ => ⟨0,0,1,by norm_num⟩
  simpa [w,dot] using signed w hm

variable {m : ℕ} (p : ℕ → Site) (e : ∀ i, Edge (p i) (p (i+1))) (c : Edge (p 0) (p m))

theorem vector_bound (hm : 1 ≤ m)
    (triangle : c.shift ≤ ∑ i ∈ range m, (e i).shift) :
    (m:ℝ)-1+c.B-(∑ i ∈ range m, (e i).B) ≤ benchmark m := by
  obtain ⟨q,hq,hq1,r⟩ := shrink c.shift_nonneg triangle
  let phase (n : ℕ) := q*∑ i ∈ range n, (e i).shift
  let w := fun i => (p i).lift (phase i)
  have closing : dot (w 0) (w m) = 1 - c.B := by
    have k : phase 0 = 0 := by simp [phase]
    have l : phase m = c.shift := r
    unfold w
    rw [Site.dot_lift,k,l,sub_zero,c.B_eq]
  have step (i : ℕ) : 1-(e i).B ≤ dot (w i) (w (i+1)) := by
    have inc : phase (i+1) - phase i = q*(e i).shift := by
      unfold phase
      rw [sum_range_succ]
      ring
    unfold w
    rw [Site.dot_lift,inc,(e i).B_eq]
    have k := cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg hq (e i).shift_nonneg) (e i).shift_le
      (mul_le_of_le_one_left (e i).shift_nonneg hq1)
    have b := mul_le_mul_of_nonneg_left k (mul_nonneg (p i).r_nonneg (p (i+1)).r_nonneg)
    linarith only [b]
  have t := signed w hm
  rw [closing] at t
  have a := sum_le_sum (s:=range m) (fun i _ => step i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at a
  linarith only [t,a]

/-- With h=m+1 edges the excess is at most (h cos(π/h) - (h-2))/4.
The supplied angle triangle follows by summing the two projective
triangle inequalities along the path. -/
theorem sharp_bound (hm : 1 ≤ m)
    (triangle : c.shift ≤ ∑ i ∈ range m, (e i).shift) :
    c.loss-(∑ i ∈ range m, (e i).loss) ≤ (benchmark m-((m:ℝ)-1))/4 := by
  rcases le_total (∑ i ∈ range m, (e i).loss) c.loss with h|h
  · have d := defect_bound p e c h
    have b := vector_bound p e c hm triangle
    have a := sum_congr (rfl : range m = range m) (fun i _ => (e i).split)
    rw [sum_add_distrib,←mul_sum] at a
    linarith only [d,b,a,c.split]
  · linarith only [h,flat_cycle hm]

end P11C