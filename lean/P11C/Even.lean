module

public import P11C.Split

@[expose] public section

/-! The even-cycle inequality with the actual determinantal entries of
two complementary families. Only the path edges and the closing edge
need to have orthogonal endpoints. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def filler (a b : Site) : Edge a b where
  u := π/2
  v := π/2
  z := 0
  u0 := by positivity
  v0 := by positivity
  up := le_rfl
  vp := le_rfl
  occ := by simp
  vac := by simp

theorem even_path {m : ℕ} (v : ℕ → Split H) (hm : 1 ≤ m) (par : Even (m+1))
    (path : ∀ i < m, Split.orth 𝕜 (v i) (v (i+1))) (closing : Split.orth 𝕜 (v 0) (v m)) :
    Split.original 𝕜 (v 0) (v m) -
      (∑ i ∈ range m, Split.original 𝕜 (v i) (v (i+1))) ≤
       (benchmark m-((m:ℝ)-1))/4 := by
  let p (i : ℕ) := (v i).site i
  have op (i : ℕ) : Even i ↔ ¬Even (i+1) := by rw [Nat.even_add_one,not_not]
  have cp : Even (0:ℕ) ↔ ¬Even m := by simp [Nat.even_add_one.mp par]
  let e (i : ℕ) : Edge (p i) (p (i+1)) := if h : i < m then
      Split.edge 𝕜 _ _ (op i) (path i h) else filler _ _
  let c : Edge (p 0) (p m) := Split.edge 𝕜 _ _ cp closing
  have ee (i : ℕ) (hi : i ∈ range m) :
      e i = Split.edge 𝕜 _ _ (op i) (path i (mem_range.mp hi)) := by
    unfold e
    rw [dite_eq_left (mem_range.mp hi)]
  have a (i : ℕ) (hi : i ∈ range m) : (e i).shift =
      rayAngle 𝕜 (v i).x (v (i+1)).x + rayAngle 𝕜 (v i).y (v (i+1)).y := by
    rw [ee i hi]
    exact Split.shift _ _ _ _ _
  have b (i : ℕ) (hi : i ∈ range m) :
      (e i).loss = Split.original 𝕜 (v i) (v (i+1)) := by
    rw [ee i hi]
    exact Split.loss _ _ _ _ _
  have h : c.shift ≤ ∑ i ∈ range m, (e i).shift := by
    unfold c
    rw [Split.shift,sum_congr rfl a,sum_add_distrib]
    exact add_le_add (ray_path 𝕜 (fun i => (v i).x) hm) (ray_path 𝕜 (fun i => (v i).y) hm)
  have result := sharp_bound p e c hm h
  unfold c at result
  rwa [Split.loss,sum_congr rfl b] at result

end P11C