module

public import P11.GapBoundary
public import P11.HouseEnergy
public import P11.Compact

@[expose] public section

/-!
# Two-sided clique bounds in fixed ambient dimension

These definitions use independent integral budgets for the selected
and complementary sets, so swapping them has no arithmetic side condition.
-/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace P11.Slice
open Wedge

variable {V J 𝕜 : Type} [Fintype J] [DecidableEq J] [RCLike 𝕜]
    {G : V → V → Prop} {k l : ℕ} {p : V → ℝ}

def bothBox (G : V → V → Prop) (k l : ℕ) : Set (V → ℝ) :=
  {p | p ∈ cliqueBox G k ∧ 1-p ∈ cliqueBox G l}

lemma bothBox.swap (h : p ∈ bothBox G k l) : 1-p ∈ bothBox G l k :=
  ⟨h.2,by simpa using h.1⟩

lemma raw_in_box (h : p ∈ Wedge.raw J 𝕜 G k) : p ∈ cliqueBox G k := by
  classical
  obtain ⟨M,u,hM,hc,ht,hu,ho,hn,hv⟩ := h
  constructor
  · intro v
    have h := hc.re_dotProduct_nonneg (u v)
    rw [sub_mulVec,one_mulVec,dotProduct_sub,hu,hv,map_sub,RCLike.one_re,
      RCLike.ofReal_re] at h
    exact ⟨hn v,sub_nonneg.mp h⟩
  intro T hT
  have hu' (i j : T) : star (u i.val) ⬝ᵥ u j.val = if i = j then 1 else 0 := by
    by_cases he : i = j
    · simp [he,hu]
    rw [ite_eq_right he]
    exact ho _ _ (hT _ i.property _ j.property (fun hij => he (Subtype.ext hij)))
  have hb := House.trace_budget hM (fun i : T => u i.val) hu'
  rw [←sum_attach T p]
  simpa [House.energy,hv,ht] using hb

theorem raw_both_box (h : p ∈ Wedge.raw J 𝕜 G k) :
    p ∈ bothBox G k (Fintype.card J-k) := by
  have hp := raw_in_box h
  have hk := raw_dim h
  refine ⟨hp,raw_in_box (J:=J) (𝕜:=𝕜) ?_⟩
  obtain ⟨M,u,hM,hc,ht,hu,ho,_,hv⟩ := h
  refine ⟨1-M,u,hc,?_,?_,hu,ho,fun v => sub_nonneg.mpr (hp.1 v).2,?_⟩
  · rwa [sub_sub_cancel]
  · rw [trace_sub,trace_one,ht,Nat.cast_sub hk]
  · intro v
    rw [sub_mulVec,one_mulVec,dotProduct_sub,hu,hv,Pi.sub_apply,Pi.one_apply,
      RCLike.ofReal_sub,RCLike.ofReal_one]

variable [Fintype V] [DecidableEq V]

def jointPaint (G : V → V → Prop) (k l : ℕ) (S : Finset V) :=
  Paint G k S ∧ Paint G l Sᶜ

lemma joint_swap (h : p ∈ hull (jointPaint G k l)) :
    1-p ∈ hull (jointPaint G l k) := by
  rw [hull_law] at *
  obtain ⟨Ω,_,μ,S,hn,hm,hs,hp⟩ := h
  refine ⟨Ω,inferInstance,μ,fun o => (S o)ᶜ,hn,hm,
    fun o => ⟨(hs o).2,by simpa using (hs o).1⟩,?_⟩
  intro i
  have he (o : Ω) : (if i ∈ (S o)ᶜ then μ o else 0) =
      μ o - (if i ∈ S o then μ o else 0) := by
    by_cases hi : i ∈ S o <;> simp [hi]
  simp only [he,sum_sub_distrib,hm,hp,Pi.sub_apply,Pi.one_apply]

lemma joint_subset : hull (jointPaint G k l) ⊆ hull (Paint G k) := by
  apply convexHull_mono
  rintro _ ⟨S,hS,rfl⟩
  exact ⟨S,hS.1,rfl⟩

theorem joint_box : hull (jointPaint G k l) ⊆ bothBox G k l :=
  fun _ hp => ⟨paint_subset_box (joint_subset hp),paint_subset_box (joint_subset (joint_swap hp))⟩

lemma positive_atom {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}
    (hm : ∑ o, μ o = 1) : ∃ o, 0 < μ o := by
  by_contra! hn
  have hh := sum_nonpos (s:=univ) (fun i _ => hn i)
  rw [hm] at hh
  norm_num at hh

theorem hull_of_rounding {C : Type} [Fintype C] (hc : Fintype.card C = k)
    (hr : Rounded C G p) : p ∈ hull (Paint G k) := by
  classical
  obtain ⟨Ω,_,μ,σ,hl⟩ := hr
  obtain ⟨a,ha⟩ := positive_atom hl.one
  let t o := if 0 < μ o then o else a
  have hpos (o : Ω) : 0 < μ (t o) := by unfold t; split <;> assumption
  choose S hS hs using fun o => (hl.proper _ (hpos o)).paint hc
  apply (hull_law _).mpr
  refine ⟨Ω,inferInstance,μ,S,hl.nonneg,hl.one,hS,?_⟩
  intro i
  refine Eq.trans (sum_congr rfl ?_) (hl.marg i)
  intro o _
  rcases (hl.nonneg o).eq_or_lt with h|h
  · simp [←h]
  · have he : select (σ o i) = House.binary (S o) i := by
      simpa [t,h] using congrFun (hs o) i
    simp [he,House.binary]

theorem small_hull (hg : Perfect G) (hp : p ∈ cliqueBox G k) (hk : k ≤ 1) :
    p ∈ hull (Paint G k) := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    have hz : House.binary ∅ = p := by
      funext i
      have hc := hp.2 {i} (by simp [House.Clique])
      simp at hc
      simpa [House.binary] using (le_antisymm hc (hp.1 i).1).symm
    exact subset_convexHull ℝ _ ⟨∅,Paint.small hg.no_loop _ (by simp),hz⟩
  · have h1 : k = 1 := by omega
    subst k
    exact hull_of_rounding (C:=Unit) (by simp) (hg.stable (fun i => (hp.1 i).1)
      (fun T hT => by simpa using hp.2 T hT))

end P11.Slice
