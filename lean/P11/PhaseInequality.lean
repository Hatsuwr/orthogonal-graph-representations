module

public import P11.PhaseMin

@[expose] public section

/-! A finite real-weight support lemma. No integer approximation, analytic
continuation, probability interpretation of signed histories, or ordering
of the real weights is needed. -/
noncomputable section
namespace P11.Phase
variable {T I : Type} [Fintype I]

lemma first_left (l : List T) (x : T → ℝ) (a : T → Vec I) :
    twiceSum l (fun i j => x i * ip (a i) (a j)) =
      accum l (fun i => x i * ip (a i) (accum l a)) := by
  simp only [twiceSum,ip_accum_r,accum_mul]

lemma first_right (l : List T) (x : T → ℝ) (a : T → Vec I) :
    twiceSum l (fun i j => x j * ip (a i) (a j)) =
      accum l (fun i => x i * ip (a i) (accum l a)) := by
  rw [← first_left]
  unfold twiceSum
  rw [accum_swap l l (fun i j => x j * ip (a i) (a j))]
  exact accum_congr _ _ (fun i _ => accum_congr _ _ (fun j _ => by rw [ip_sym]))

/-- The weighted slack has an exact positive-kernel expansion. -/
theorem slack (l : List T) (x : T → ℝ) (a : T → Vec I) (M : ℝ)
    (h : twiceSum l (fun i j => |x i-x j| * ip (a i) (a j)) = 0) :
    M * energy (accum l a) - accum l (fun i => x i * ip (a i) (accum l a)) =
      twiceSum l (fun i j => min (M-x i) (M-x j) * ip (a i) (a j)) := by
  have hE :
      2 * twiceSum l (fun i j => min (M-x i) (M-x j) * ip (a i) (a j)) =
      (2*M) * twiceSum l (fun i j => ip (a i) (a j)) -
        (twiceSum l (fun i j => x i * ip (a i) (a j)) +
         twiceSum l (fun i j => x j * ip (a i) (a j))) -
        twiceSum l (fun i j => |x i-x j| * ip (a i) (a j)) := by
    rw [← twice_mul,← twice_mul,← twice_add,← twice_sub,← twice_sub]
    apply twice_congr
    intro i _ j _
    rcases le_total (x i) (x j) with he|he
    · rw [min_eq_right (sub_le_sub_left he M),abs_of_nonpos (sub_nonpos.mpr he)]
      ring
    · rw [min_eq_left (sub_le_sub_left he M),abs_of_nonneg (sub_nonneg.mpr he)]
      ring
  rw [twice_ip,first_left,first_right,h] at hE
  linarith

theorem bound_by_support (l : List T) (x : T → ℝ) (a : T → Vec I) (M : ℝ)
    (h : twiceSum l (fun i j => |x i-x j| * ip (a i) (a j)) = 0)
    (hM : ∀ i ∈ l, a i ≠ 0 → x i ≤ M) :
    accum l (fun i => x i * ip (a i) (accum l a)) ≤ M * energy (accum l a) := by
  apply sub_nonneg.mp
  rw [slack l x a M h]
  exact min_nonneg l (fun i => M - x i) a (fun i hi he => sub_nonneg.mpr (hM i hi he))

#print axioms slack
#print axioms bound_by_support
end P11.Phase
