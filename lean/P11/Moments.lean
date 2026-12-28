module

public import P11.Planes

@[expose] public section
open Finset
noncomputable section
namespace P11.Four

def totalPick (u : Pair) := size u.1 + size u.2
def status (u : Pair) (b i : Bool) : Bool :=
  let z := if b then u.2 else u.1
  if i then z.2 else z.1

def bit (u : Pair) (b i : Bool) : ℝ := if status u b i then 1 else 0
def within (u : Pair) (b : Bool) : ℝ := bit u b false * bit u b true
def mixed (u : Pair) (i j : Bool) : ℝ := bit u false i * bit u true j

def selfEvent (b : Bool) : Pair := (both (!b), both b)
def crossEvent (i j : Bool) : Pair := (single (!i),single (!j))
def ind (p u : Pair) : ℝ := if u=p then 1 else 0

theorem valid_cases : ∀ u : Pair, totalPick u = 2 →
    (∃ b, u = selfEvent b) ∨ (∃ i j, u = crossEvent i j) := by
  decide +kernel

theorem selfEvent_valid : ∀ (u : Pair) (b : Bool), totalPick u = 2 →
    (u=selfEvent b ↔ status u b false ∧ status u b true) := by
  decide +kernel

theorem crossEvent_valid : ∀ (u : Pair) (i j : Bool), totalPick u = 2 →
    (u=crossEvent i j ↔ status u false i ∧ status u true j) := by
  decide +kernel

theorem selfEvent_obs (u : Pair) (b : Bool) (h : totalPick u = 2) :
    ind (selfEvent b) u = within u b := by
  unfold ind within bit
  simp only [selfEvent_valid u b h]
  split_ifs <;> norm_num <;> tauto

theorem crossEvent_obs (u : Pair) (i j : Bool) (h : totalPick u = 2) :
    ind (crossEvent i j) u = mixed u i j := by
  unfold ind mixed bit
  simp only [crossEvent_valid u i j h]
  split_ifs <;> norm_num <;> tauto

theorem selfEvent_prob (c : Setting) (b : Bool) :
    target eta c (selfEvent b) = 1/4 := by
  cases b <;> norm_num [selfEvent,target,size,both,active]

theorem crossEvent_prob (c : Setting) (i j : Bool) :
    target eta c (crossEvent i j) = pairDet (false,c.1,i) (true,c.2,j) := by
  rw [pairDet_mixed c i j]
  cases i <;> cases j <;> norm_num [target,active,crossEvent,single,size,parity]

theorem badEvent_prob (c : Setting) (u : Pair) (h : totalPick u ≠ 2) :
    target eta c u = 0 := by
  unfold totalPick at h
  have hn : ¬ active u := by
    rintro ⟨hx,hy⟩
    exact h (by rw [hx,hy])
  simp [target,h,hn]

theorem variance (u : Pair) :
    ((totalPick u : ℝ) - 2)^2 =
      4 - 3*(bit u false false + bit u false true + bit u true false + bit u true true) +
       2*(within u false + within u true + mixed u false false + mixed u false true +
         mixed u true false + mixed u true true) := by
  obtain ⟨⟨a,b⟩,d,e⟩ := u
  cases a <;> cases b <;> cases d <;> cases e <;>
    norm_num [totalPick,size,bit,status,within,mixed]

theorem mixed_half (c : Setting) :
    pairDet (false,c.1,false) (true,c.2,false) + pairDet (false,c.1,false) (true,c.2,true) +
      pairDet (false,c.1,true) (true,c.2,false) + pairDet (false,c.1,true) (true,c.2,true) =
      1/2 := by
  simp_rw [pairDet_mixed c]
  cases h : (c.1 && c.2) <;> simp <;> ring

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {g : Ω → Pair} {c : Setting}

structure Moments (μ : Ω → ℝ) (g : Ω → Pair) (c : Setting) : Prop where
  single : ∀ b i, ∑ o, μ o * bit (g o) b i = 1/2
  dbl : ∀ b, ∑ o, μ o * within (g o) b = 1/4
  cross : ∀ i j, ∑ o, μ o * mixed (g o) i j = pairDet (false,c.1,i) (true,c.2,j)

lemma Moments.zero (h : Moments μ g c) (hm : ∑ o, μ o = 1) :
    ∑ o, μ o * ((totalPick (g o) : ℝ) - 2)^2 = 0 := by
  have hv (o : Ω) : μ o * ((totalPick (g o) : ℝ) - 2)^2 =
      4 * μ o - 3 * (μ o * bit (g o) false false + μ o * bit (g o) false true +
       μ o * bit (g o) true false + μ o * bit (g o) true true) +
      2 * (μ o * within (g o) false + μ o * within (g o) true +
       μ o * mixed (g o) false false + μ o * mixed (g o) false true +
       μ o * mixed (g o) true false + μ o * mixed (g o) true true) := by
    rw [variance];ring
  simp_rw [hv]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, hm,h.single,h.dbl,h.cross]
  linarith [mixed_half c]

lemma Moments.valid (h : Moments μ g c) (hp : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1)
    {o : Ω} (ho : 0 < μ o) : totalPick (g o) = 2 := by
  have hb : μ o * ((totalPick (g o) : ℝ) - 2)^2 ≤ 0 := by
    rw [← h.zero hm]
    exact single_le_sum (f := fun j => μ j * ((totalPick (g j) : ℝ) - 2)^2)
      (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) (mem_univ o)
  have hs : ((totalPick (g o) : ℝ) - 2)^2 = 0 :=
    le_antisymm (by by_contra! ht; exact (not_lt.mpr hb) (mul_pos ho ht)) (sq_nonneg _)
  have he : (totalPick (g o) : ℝ) = 2 := by nlinarith
  exact_mod_cast he

lemma pm_event (hp : ∀ o, 0 ≤ μ o) {u : Pair} {F : Pair → ℝ}
    (he : ∀ o, 0 < μ o → ind u (g o) = F (g o)) :
    pm μ g u = ∑ o, μ o * F (g o) := by
  refine sum_congr rfl fun o _ => ?_
  rcases (hp o).eq_or_lt with ho|ho
  · simp [← ho]
  · rw [←he o ho]; simp [ind,mul_ite]

/-- Single and double inclusion probabilities suffice, because the local
count has zero variance. -/
theorem Moments.identify (h : Moments μ g c) (hp : ∀ o, 0 ≤ μ o)
    (hm : ∑ o, μ o = 1) : pm μ g = target eta c := by
  funext u
  by_cases hu : totalPick u = 2
  · rcases valid_cases u hu with ⟨b,rfl⟩|⟨i,j,rfl⟩
    · rw [selfEvent_prob,← h.dbl b]
      exact pm_event (F := fun y => within y b) hp
        (fun _ hpos => selfEvent_obs _ _ (h.valid hp hm hpos))
    · rw [crossEvent_prob,← h.cross i j]
      exact pm_event (F := fun y => mixed y i j) hp
        (fun _ hpos => crossEvent_obs _ _ _ (h.valid hp hm hpos))
  · rw [badEvent_prob _ _ hu]
    refine sum_eq_zero fun o _ => ?_
    rcases (hp o).eq_or_lt with ho|ho
    · simp [←ho]
    · have hn : g o ≠ u := by
        rintro rfl
        exact hu (h.valid hp hm ho)
      simp [hn]

end P11.Four
