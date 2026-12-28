module

public import P11C.Projective

@[expose] public section

/-! From the projected vectors to the projective path inequalities. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem ray_sym (x y : H) : rayAngle 𝕜 x y = rayAngle 𝕜 y x := by
  unfold rayAngle
  rw [← inner_conj_symm (unitDir 𝕜 x) (unitDir 𝕜 y),RCLike.norm_conj]

theorem ray_triangle (x y z : H) :
    rayAngle 𝕜 x z ≤ rayAngle 𝕜 x y+rayAngle 𝕜 y z := by
  by_cases h : y=0
  · rw [h]
    have k (a : H) : rayAngle 𝕜 a 0 = π/2 := by simp [rayAngle,unitDir]
    rw [k,ray_sym 𝕜 0 z,k]
    linarith [ray_hi 𝕜 x z,pi_pos]
  have d := dir_norm 𝕜 h
  let u := unitDir 𝕜 x
  let v := unitDir 𝕜 y
  let w := unitDir 𝕜 z
  have e := norm_inner_le_norm (𝕜:=𝕜) (transverse 𝕜 u v) (transverse 𝕜 w v)
  rw [transverse_ip 𝕜 _ _ _ d, norm_sub_rev] at e
  have q := (norm_sub_norm_le (⟪u,v⟫_𝕜 * ⟪v,w⟫_𝕜) ⟪u,w⟫_𝕜).trans e
  rw [norm_mul] at q
  have m := mul_le_mul (residual_angle 𝕜 x y h) (residual_angle 𝕜 z y h)
    (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (ray_lo 𝕜 x y)
      (by linarith [ray_hi 𝕜 x y,pi_pos]))
  rw [ray_sym 𝕜 z y] at m
  have c : cos (rayAngle 𝕜 x y+rayAngle 𝕜 y z) ≤ cos (rayAngle 𝕜 x z) := by
    rw [cos_add,ray_cos,ray_cos,ray_cos]
    unfold u v w at q
    linarith only [q,m]
  by_contra! t
  have k : rayAngle 𝕜 x z ∈ Set.Icc 0 π :=
    ⟨ray_lo _ _ _,by linarith [ray_hi 𝕜 x z,pi_pos]⟩
  exact (strictAntiOn_cos ⟨add_nonneg (ray_lo _ _ _) (ray_lo _ _ _),t.le.trans k.2⟩
    k t).not_ge c

theorem ray_path (x : ℕ → H) {m : ℕ} (hm : 1 ≤ m) :
    rayAngle 𝕜 (x 0) (x m) ≤ ∑ i ∈ range m, rayAngle 𝕜 (x i) (x (i+1)) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [sum_range_succ]
    exact (ray_triangle 𝕜 _ (x j) _).trans (add_le_add_left ih _)

end P11C