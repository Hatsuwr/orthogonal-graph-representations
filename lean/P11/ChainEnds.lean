module

public import P11.ChainBox

@[expose] public section

/-!
# Saturation when one side has at most one color

On every perfect graph, each positive atom of any one-color rounding
law respects the other color budget as soon as all complementary clique
bounds hold in expectation.
-/
open Finset Function
noncomputable section
namespace P11.Slice
open Wedge

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
    {G : V → V → Prop} {k l : ℕ} {p : V → ℝ} {μ : Ω → ℝ} {S : Ω → Finset V}

omit [Fintype V] in
lemma expected_count (hp : ∀ i, (∑ o, if i ∈ S o then μ o else 0) = p i) (T : Finset V) :
    (∑ o, μ o * ((S o ∩ T).card : ℝ)) = ∑ i ∈ T, p i := by
  calc
    _ = ∑ o, ∑ i ∈ T, (if i ∈ S o then μ o else 0) := by
      refine sum_congr rfl fun o _ => ?_
      simp [inter_comm,mul_comm]
    _ = _ := by rw [sum_comm]; simp [hp]

theorem small_atoms (hg : Perfect G) (hb : p ∈ bothBox G k l) (hk : k ≤ 1)
    (hn : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1)
    (hs : ∀ o, Paint G k (S o)) (hp : ∀ i, (∑ o, if i ∈ S o then μ o else 0) = p i)
    (o : Ω) (ho : 0 < μ o) : Paint G l (S o)ᶜ := by
  apply hg.paint_iff.mpr
  intro T ht
  by_contra! h
  have h1 : ((l:ℝ) + 1) ≤ T.card := by
    have h' : l+1 ≤ T.card := h.trans_le (card_le_card inter_subset_right)
    exact_mod_cast h'
  have hb' := hb.2.2 T ht
  simp only [Pi.sub_apply,Pi.one_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hb'
  have hlt : ((S o ∩ T).card : ℝ) < T.card - (l : ℝ) := by
    have he : (S o)ᶜ ∩ T = T \ S o := by ext; simp [and_comm]
    rw [he] at h
    have hc := card_sdiff_add_card_inter T (S o)
    rw [inter_comm]
    rw [lt_sub_iff_add_lt]
    exact_mod_cast (show (T ∩ S o).card + l < T.card by omega)
  have hu (a : Ω) : ((S a ∩ T).card : ℝ) ≤ T.card - (l : ℝ) := by
    have h' : ((S a ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast ((hs a).bound ht).trans hk
    linarith
  have hu' : (∑ i ∈ T, p i) < T.card - (l : ℝ) := by
    rw [←expected_count hp]
    calc
      _ < ∑ a, μ a * (T.card - (l : ℝ)) :=
        sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hu a) (hn a))
          ⟨o,mem_univ _,mul_lt_mul_of_pos_left hlt ho⟩
      _ = _ := by rw [←sum_mul,hm,one_mul]
  linarith

theorem small_joint (hg : Perfect G) (hb : p ∈ bothBox G k l) (hk : k ≤ 1) :
    p ∈ hull (jointPaint G k l) := by
  obtain ⟨Ω,_,μ,S,hn,hm,hs,hp⟩ := (hull_law _).mp (small_hull hg hb.1 hk)
  obtain ⟨a,ha⟩ := positive_atom hm
  let t o := if 0 < μ o then o else a
  have ht (o : Ω) : 0 < μ (t o) := by unfold t; split <;> assumption
  apply (hull_law _).mpr
  refine ⟨Ω,inferInstance,μ,S ∘ t,hn,hm,fun o =>
    ⟨hs _,small_atoms hg hb hk hn hm hs hp _ (ht o)⟩,?_⟩
  intro i
  refine Eq.trans (sum_congr rfl ?_) (hp i)
  intro o _
  rcases (hn o).eq_or_lt with h|h
  · simp [←h]
  · simp [t,h]

theorem one_budget_exact (hg : Perfect G) (h : k ≤ 1 ∨ l ≤ 1) :
    hull (jointPaint G k l) = bothBox G k l := by
  refine Set.Subset.antisymm joint_box ?_
  intro p hp
  rcases h with h|h
  · exact small_joint hg hp h
  · simpa using joint_swap (small_joint hg (bothBox.swap hp) h)

end P11.Slice
