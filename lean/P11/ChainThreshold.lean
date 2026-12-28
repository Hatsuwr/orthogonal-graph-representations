module

public import P11.WedgeLaw

@[expose] public section

/-!
# A finite threshold law for circular intervals

The normalized length of each of finitely many arcs is realized exactly
on a common finite probability space. No limiting argument is required.
-/
open Finset Function
noncomputable section
namespace P11.Arc

def step (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

/-- A finite subprobability law integrating every requested threshold. -/
theorem threshold (A : Finset ℝ) (u : ℝ) (hu : 0 ≤ u)
    (ha : ∀ x ∈ A, 0 ≤ x ∧ x ≤ u) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ t : Ω → ℝ),
      (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = u) ∧
      (∀ o, 0 < μ o → 0 < t o ∧ t o ≤ u) ∧
      ∀ x ∈ A, ∑ o, μ o * step (t o) x = x := by
  classical
  induction A using Finset.strongInductionOn generalizing u
  rename_i A ih
  rcases A.eq_empty_or_nonempty with he|hne
  · subst A
    exact ⟨Unit,inferInstance,fun _ => u,fun _ => u,fun _ => hu,by simp,
      fun _ ho => ⟨ho,le_rfl⟩,by simp⟩
  let a := A.max' hne
  have hm : a ∈ A := max'_mem _ _
  obtain ⟨h0,h1⟩ := ha a hm
  have hx (x : ℝ) (h : x ∈ A) : x ≤ a := le_max' _ _ h
  obtain ⟨Ω,_,μ,t,hn,hs,ht,hv⟩ := ih _ (erase_ssubset hm) a h0
    (fun x h => ⟨(ha x (mem_of_mem_erase h)).1,hx _ (mem_of_mem_erase h)⟩)
  refine ⟨Ω ⊕ Unit,inferInstance,Sum.elim μ (fun _ => u-a),
    Sum.elim t (fun _ => u),?_,?_,?_,?_⟩
  · rintro (o|_)
    · exact hn o
    · exact sub_nonneg.mpr h1
  · simp [Fintype.sum_sum_type,hs]
  · rintro (o|_) ho
    · exact ⟨(ht o ho).1,(ht o ho).2.trans h1⟩
    · exact ⟨h0.trans_lt (sub_pos.mp ho),le_rfl⟩
  · intro x h
    have hm' : (u-a) * step u x = 0 := by
      by_cases he : u ≤ x
      · have hu' : u = a := le_antisymm (he.trans (hx x h)) h1
        rw [hu',sub_self,zero_mul]
      · simp [step,he]
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      hm',add_zero]
    by_cases he : x = a
    · subst x
      refine Eq.trans (sum_congr rfl ?_) hs
      intro o _
      rcases (hn o).eq_or_lt with h|h
      · rw [←h,zero_mul]
      · rw [step,ite_eq_left (ht o h).2,mul_one]
    · exact hv x (mem_erase.mpr ⟨he,h⟩)

/-- Positive times, including the right endpoint. -/
abbrev Time := Set.Ioc (0 : ℝ) 1
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

theorem sampler (A : Finset ℝ) (h : ∀ x ∈ A, x ∈ UnitInterval) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ t : Ω → ℝ),
      (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧
      (∀ o, t o ∈ Time) ∧ ∀ x ∈ A, ∑ o, μ o * step (t o) x = x := by
  obtain ⟨Ω,_,μ,t,hn,hs,ht,hv⟩ := threshold A 1 zero_le_one h
  let τ o := if 0 < μ o then t o else 1
  refine ⟨Ω,inferInstance,μ,τ,hn,hs,?_,?_⟩
  · intro o
    unfold τ
    split
    · exact ht _ ‹_›
    · exact ⟨zero_lt_one,le_rfl⟩
  · intro x hx
    refine Eq.trans (sum_congr rfl ?_) (hv x hx)
    intro o _
    rcases (hn o).eq_or_lt with ho|ho
    · simp [←ho]
    · simp [τ,ho]

/-- Distance from b to t measured around the circle, in (0,1]. -/
def turn (b t : ℝ) := if t ≤ b then t + 1 - b else t - b

def stop (b y : ℝ) := if b+y ≤ 1 then b+y else b+y-1

def hit (b y t : ℝ) : ℝ := step (turn b t) y

lemma stop_unit {b y : ℝ} (hb : b ∈ UnitInterval) (hy : y ∈ UnitInterval) :
    stop b y ∈ UnitInterval := by
  obtain ⟨h₀,h₁⟩ := hb
  obtain ⟨h₂,h₃⟩ := hy
  unfold stop
  split <;> constructor <;> linarith

lemma hit_eq {b y t : ℝ} (hy : y ∈ UnitInterval) (ht : t ∈ Time) :
    hit b y t = step t (stop b y) - step t b + (b+y-stop b y) := by
  obtain ⟨hy₀,hy₁⟩ := hy
  obtain ⟨ht₀,ht₁⟩ := ht
  unfold hit step turn stop
  split_ifs <;> linarith

lemma hit_mean {Ω : Type} [Fintype Ω] {μ t : Ω → ℝ} {b y : ℝ}
    (hy : y ∈ UnitInterval) (ht : ∀ o, t o ∈ Time) (hm : ∑ o, μ o = 1)
    (hb : ∑ o, μ o * step (t o) b = b)
    (hs : ∑ o, μ o * step (t o) (stop b y) = stop b y) :
    ∑ o, μ o * hit b y (t o) = y := by
  simp_rw [fun o => hit_eq (b:=b) hy (ht o),mul_add,mul_sub]
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,hm,hb,hs]
  ring

abbrev Location := ℝ × Bool

def width (z : Location) (p : ℝ) := if z.2 then p else 1-p

def mark (z : Location) (p t : ℝ) : Prop :=
  if z.2 then turn z.1 t ≤ p else 1-p < turn z.1 t

instance decMark (z : Location) (p t : ℝ) : Decidable (mark z p t) := by
  unfold mark
  split <;> infer_instance

lemma width_unit (z : Location) {p : ℝ} (hp : p ∈ UnitInterval) :
    width z p ∈ UnitInterval := by
  obtain ⟨hp₀,hp₁⟩ := hp
  unfold width
  split <;> constructor <;> linarith

lemma mark_mean {Ω : Type} [Fintype Ω] {μ t : Ω → ℝ} {z : Location} {p : ℝ}
    (hp : p ∈ UnitInterval) (ht : ∀ o, t o ∈ Time) (hm : ∑ o, μ o = 1)
    (hb : ∑ o, μ o * step (t o) z.1 = z.1)
    (hs : ∑ o, μ o * step (t o) (stop z.1 (width z p)) = stop z.1 (width z p)) :
    (∑ o, if mark z p (t o) then μ o else 0) = p := by
  have hh := hit_mean (width_unit _ hp) ht hm hb hs
  cases he : z.2
  · have eq (o : Ω) : (if mark z p (t o) then μ o else 0) =
        μ o - μ o * hit z.1 (width z p) (t o) := by
      simp [mark,width,he,hit,step]
      split_ifs <;> linarith
    simp_rw [eq]
    rw [sum_sub_distrib,hm,hh]
    simp [width,he]
  · simpa [mark,width,he,hit,step] using hh

variable {V : Type} [Fintype V] [DecidableEq V]

def chosen (z : V → Location) (p : V → ℝ) (t : ℝ) :=
  univ.filter (fun i => mark (z i) (p i) t)

theorem hull {F : Finset V → Prop} {p : V → ℝ} (z : V → Location)
    (hp : ∀ i, p i ∈ UnitInterval) (hz : ∀ i, (z i).1 ∈ UnitInterval)
    (hf : ∀ t ∈ Time, F (chosen z p t)) : p ∈ Slice.hull F := by
  classical
  let lo i := (z i).1
  let hi i := stop (z i).1 (width (z i) (p i))
  let A := univ.image lo ∪ univ.image hi
  have ha : ∀ x ∈ A, x ∈ UnitInterval := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hz i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact stop_unit (hz i) (width_unit _ (hp i))
  obtain ⟨Ω,_,μ,t,hn,hm,ht,he⟩ := sampler A ha
  apply (Wedge.hull_law _).mpr
  refine ⟨Ω,inferInstance,μ,fun o => chosen z p (t o),hn,hm,fun o => hf _ (ht o),?_⟩
  intro i
  have h1 : lo i ∈ A := mem_union_left _ (mem_image_of_mem lo (mem_univ i))
  have h2 : hi i ∈ A := mem_union_right _ (mem_image_of_mem hi (mem_univ i))
  simpa [chosen] using mark_mean (z:=z i) (hp i) ht hm (he _ h1) (he _ h2)

end P11.Arc
