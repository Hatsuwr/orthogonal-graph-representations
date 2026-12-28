module

public import P11C.Edge

@[expose] public section

/-! Add a last, auxiliary term (gap,0) to the path. Cauchy--Schwarz
then gives the reverse triangle inequality with the exact slack needed. -/
noncomputable section
namespace P11C
open Real Finset

theorem cauchy_gap {m : ℕ} (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {gap : ℝ} (hg : 0 ≤ gap) :
    (∑ i ∈ range m, √(u i*v i)) + gap ≤
      √(((∑ i ∈ range m, u i)+gap)*((∑ i ∈ range m, v i)+gap)) := by
  let add (f : ℕ → ℝ) := fun i => if i=m then gap else f i
  have pos (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ add f i := by
    unfold add
    split
    · exact hg
    · exact hf _
  have total (f : ℕ → ℝ) : (∑ i ∈ range (m+1), add f i) = (∑ i ∈ range m, f i)+gap := by
    rw [sum_range_succ,show add f m=gap by simp [add]]
    congr 1
    exact sum_congr rfl fun i hi => ite_eq_right (ne_of_lt (mem_range.mp hi))
  have k := Real.sum_sqrt_mul_sqrt_le (range (m+1)) (pos u hu) (pos v hv)
  rw [←sqrt_mul (sum_nonneg fun i _ => pos u hu i),total,total,sum_range_succ] at k
  have eq (i : ℕ) (hi : i ∈ range m) :
      √(add u i)*√(add v i) = √(u i*v i) := by
    rw [sqrt_mul (hu i)]
    simp [add,ne_of_lt (mem_range.mp hi)]
  rw [sum_congr rfl eq,show add u m=gap by simp [add],
    show add v m=gap by simp [add],Real.mul_self_sqrt hg] at k
  exact k

variable {m : ℕ} (p : ℕ → Site) (e : ∀ i, Edge (p i) (p (i+1))) (c : Edge (p 0) (p m))

theorem telescope_edges : ∑ i ∈ range m, (e i).d = c.d := by
  unfold Edge.d
  exact sum_range_sub' (fun i => (p i).t) m

theorem defect_bound (h : ∑ i ∈ range m, (e i).loss ≤ c.loss) :
    c.D ≤ ∑ i ∈ range m, (e i).D := by
  let g := c.A - ∑ i ∈ range m, (e i).A
  have hg : 0 ≤ g := by
    unfold g Edge.A
    rw [←mul_sum]
    linarith
  have t := cauchy_gap (m:=m) _ _ (fun i => (e i).plus_nonneg)
    (fun i => (e i).minus_nonneg) hg
  rw [sum_add_distrib,sum_sub_distrib,telescope_edges p e c] at t
  have k : (∑ i ∈ range m, (e i).A)+c.d+g = c.A+c.d := by unfold g; ring
  have j : (∑ i ∈ range m, (e i).A)-c.d+g = c.A-c.d := by unfold g; ring
  rw [k,j] at t
  change (∑ i ∈ range m, (e i).root)+g ≤ c.root at t
  unfold g at t
  unfold Edge.D
  rw [sum_sub_distrib]
  linarith only [t]

end P11C