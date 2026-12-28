module

public import P11.PhaseSum

@[expose] public section

/-!
The kernel min(a,b) on nonnegative real numbers is positive semidefinite.
The proof telescopes squares over the finite set of levels actually used.
-/
noncomputable section
open Finset
namespace P11.Phase
variable {T I : Type} [Fintype I]

def above (l : List T) (d : T → ℝ) (c : ℝ) : Finset ℝ :=
  (l.map d).toFinset.filter (c < ·)

lemma in_above {l : List T} {d : T → ℝ} {c : ℝ} {i : T}
    (hi : i ∈ l) (hc : c < d i) : d i ∈ above l d c :=
  mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩),hc⟩

def tail (d : T → ℝ) (a : T → Vec I) (c : ℝ) (i : T) := if c < d i then a i else 0

def level (l : List T) (d : T → ℝ) (a : T → Vec I) (c : ℝ) :=
  twiceSum l (fun i j => max (min (d i) (d j) - c) 0 * ip (a i) (a j))

lemma level_step (l : List T) (d : T → ℝ) (a : T → Vec I) {c r : ℝ} (hr : c < r)
    (hmin : ∀ i ∈ l, c < d i → r ≤ d i) :
    level l d a c = (r-c) * energy (accum l (tail d a c)) + level l d a r := by
  unfold level
  rw [← twice_ip,← twice_mul,← twice_add]
  apply twice_congr
  intro i hi j hj
  by_cases hx : c < d i
  · by_cases hy : c < d j
    · have h : r ≤ min (d i) (d j) := le_min (hmin i hi hx) (hmin j hj hy)
      rw [max_eq_left (sub_nonneg.mpr (hr.le.trans h)),max_eq_left (sub_nonneg.mpr h)]
      simp only [tail,ite_eq_left hx,ite_eq_left hy]
      ring
    · have h : min (d i) (d j) ≤ c := (min_le_right _ _).trans (le_of_not_gt hy)
      rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hr.le))]
      simp [tail,hy]
  · have h : min (d i) (d j) ≤ c := (min_le_left _ _).trans (le_of_not_gt hx)
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hr.le))]
    simp [tail,hx]

theorem level_nonneg (l : List T) (d : T → ℝ) (a : T → Vec I) (c : ℝ) :
    0 ≤ level l d a c := by
  induction c using WellFounded.induction (measure (fun u => (above l d u).card)).wf with
  | h c ih =>
    by_cases ha : (above l d c).Nonempty
    · let r := (above l d c).min' ha
      have hm : r ∈ above l d c := min'_mem _ _
      have hr : c < r := (mem_filter.mp hm).2
      have hs : (above l d r).card < (above l d c).card := by
        apply card_lt_card
        refine ⟨?_,fun h => (lt_irrefl r) (mem_filter.mp (h hm)).2⟩
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hr.trans (mem_filter.mp hx).2⟩
      rw [level_step l d a hr (fun i hi hx => min'_le _ _ (in_above hi hx))]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.le) (energy_nonneg _)) (ih r hs)
    · have he : level l d a c = twiceSum l (fun _ _ => 0) := by
        apply twice_congr
        intro i hi j _
        have h : d i ≤ c := le_of_not_gt (fun h => ha ⟨d i,in_above hi h⟩)
        rw [max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans h)),zero_mul]
      rw [he]
      simp [twiceSum]

theorem min_nonneg (l : List T) (d : T → ℝ) (a : T → Vec I)
    (h : ∀ i ∈ l, a i ≠ 0 → 0 ≤ d i) :
    0 ≤ twiceSum l (fun i j => min (d i) (d j) * ip (a i) (a j)) := by
  refine (level_nonneg l d a 0).trans_eq ?_
  apply twice_congr
  intro i hi j hj
  by_cases hx : a i = 0
  · simp [hx]
  by_cases hy : a j = 0
  · simp [hy]
  rw [sub_zero,max_eq_left (le_min (h i hi hx) (h j hj hy))]

end P11.Phase
