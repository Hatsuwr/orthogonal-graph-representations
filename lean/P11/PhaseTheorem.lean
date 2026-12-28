module

public import P11.PhaseBits

@[expose] public section

/-!
## Signed support theorem for orthogonal rankings

For an ordered transitive comparison relation R avoiding adjacency E,
every rank-k capture profile is dominated in any given linear objective
by a binary marking obeying *both* clique budgets, in the actual ambient
dimension. The ordered relation need only account for non-adjacent pairs.
-/
noncomputable section
open Matrix Finset
namespace P11.Phase
open Wedge
variable {V I C : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]

omit [Fintype V] [DecidableEq V] in
lemma history_witness {G : V → Bool → Mat I} (hG : ∀ i, Split (G i))
    (s : List V) {h : Vec I} (hn : energy h = 1) (w : V → ℝ) :
    ∃ l ∈ histories s, vec G h l ≠ 0 ∧
      accum s (fun i => w i * ip (G i true *ᵥ h) h) ≤ score w l := by
  classical
  let L := (histories s).toFinset.filter (fun l => vec G h l ≠ 0)
  have hl : L.Nonempty := by
    by_contra he
    have hh : accum (histories s) (vec G h) = accum (histories s) (fun _ => 0) := by
      apply accum_congr
      intro i hi
      by_contra hi'
      exact he ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hi'⟩⟩
    rw [accum_zero,vec_total hG] at hh
    rw [hh,← ip_self,ip_zero_l] at hn
    exact zero_ne_one hn
  obtain ⟨l,hmem,hmax⟩ := exists_max_image L (score w) hl
  obtain ⟨ha,hb⟩ := mem_filter.mp hmem
  refine ⟨l,List.mem_toFinset.mp ha,hb,?_⟩
  have hM := supported_bound hG s h w (score w l)
    (fun i hi he => hmax i (mem_filter.mpr ⟨List.mem_toFinset.mpr hi,he⟩))
  rwa [hn,mul_one] at hM

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
lemma order_data {E R : V → V → Prop} {U : Matrix I V ℂ} (hU : Rays E U)
    (ht : ∀ i j k, R i j → R j k → R i k) (he : ∀ i j, R i j → ¬ E i j) :
    OrderData E R (oneColumn U) := by
  refine ⟨?_,?_,ht,he⟩
  · intro i
    ext u v
    cases u; cases v
    rw [Matrix.one_apply_eq]
    exact hU.unit i
  · intro i j hij
    ext u v
    cases u; cases v
    exact hU.orth i j hij

omit [Fintype V] [DecidableEq V] in
lemma state_survives (x : V → Ray I) (P : Matrix I C ℂ) (l : Word V)
    (h : vec (outcome C x) (state P) l ≠ 0) : survives C x l 1 := by
  unfold survives
  rw [Matrix.one_mul]
  intro he
  apply h
  unfold vec
  rw [← anti_state P,mulVec_mulVec,he,zero_mulVec]

/-- Actual ambient dimension. The graph/order hypotheses allow any
incomparability graph in a linear extension of its partial order. -/
theorem ordered_support {E R : V → V → Prop} (ht : ∀ i j k, R i j → R j k → R i k)
    (he : ∀ i j, R i j → ¬ E i j)
    (s : List V) (ho : s.Pairwise (fun i j => E i j ∨ R i j)) (hn : s.Nodup)
    (ha : ∀ i, i ∈ s) {U : Matrix I V ℂ} (hu : Rays E U)
    {P : Matrix I C ℂ} (hp : Pᴴ * P = 1) (w : V → ℝ) :
    ∃ S : Finset V, (∀ T : Finset V, House.Clique E T →
      (T ∩ S).card ≤ Fintype.card C ∧ Fintype.card C + (T \ S).card ≤ Fintype.card I) ∧
      (∑ v, w v * captured (Uᴴ * P) v) ≤ ∑ v ∈ S, w v := by
  have hd := order_data hu ht he
  obtain ⟨l,hl,hv,hb⟩ := history_witness (G:=outcome C (oneColumn U))
    (outcome_split hd.unit) s (state_energy hp) w
  have hm := histories_fst s l hl
  have hn' : (l.map Prod.fst).Nodup := hm.symm ▸ hn
  have ho' : Ordered E R l := (List.pairwise_map (f:=Prod.fst) (R:=fun i j => E i j ∨ R i j) (l:=l)).mp (by rwa [hm])
  have ha' : ∀ i, i ∈ l.map Prod.fst := by rwa [hm]
  refine ⟨marked l,capacities hd ho' hn' ha' (state_survives _ _ _ hv),?_⟩
  have hu' : (s.toFinset : Finset V) = univ := by ext; simp [ha]
  rw [← hu',List.sum_toFinset _ hn,← marked_score hn' w]
  have he' (i : V) : ip (outcome C (oneColumn U) i true *ᵥ state P) (state P) =
      captured (Uᴴ * P) i := by
    rw [ip_sym,ip,outcome,gate,ite_eq_left rfl,ray_marginal hp,Complex.ofReal_re]
  simp only [he'] at hb
  exact hb

#print axioms history_witness
#print axioms ordered_support
end P11.Phase
