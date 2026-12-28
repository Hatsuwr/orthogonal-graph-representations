module

public import P11C.Frame

@[expose] public section

/-! Equality in the bound for every even cycle, over either field. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜]

def frame (m i : ℕ) : Four 𝕜 :=
  ray 𝕜 ((i:ℝ)*(π/((m:ℝ)+1))/2) ((-1:ℝ)^i)

theorem frame_unit (m i : ℕ) : ‖frame 𝕜 m i‖ = 1 := by
  apply ray_unit
  rw [←pow_mul,mul_comm,pow_mul]
  norm_num

theorem frame_path (m i : ℕ) : ⟪frame 𝕜 m i,frame 𝕜 m (i+1)⟫_𝕜 = 0 := by
  apply ray_orth
  rw [pow_succ,←mul_assoc,←pow_two,←pow_mul,mul_comm i,pow_mul]
  norm_num

theorem frame_close (m : ℕ) (par : Even (m+1)) :
    ⟪frame 𝕜 m 0,frame 𝕜 m m⟫_𝕜 = 0 := by
  apply ray_orth
  rw [pow_zero,one_mul,(Nat.not_even_iff_odd.mp (Nat.even_add_one.mp par)).neg_one_pow]

theorem frame_edge (m i : ℕ) :
    equalBits 𝕜 (occupied 𝕜) (frame 𝕜 m i) (frame 𝕜 m (i+1)) =
      (1-cos (π/((m:ℝ)+1)))/4 := by
  unfold frame
  rw [ray_probability,Nat.cast_add,Nat.cast_one]
  congr 3
  ring

theorem frame_last (m : ℕ) :
    equalBits 𝕜 (occupied 𝕜) (frame 𝕜 m 0) (frame 𝕜 m m) =
      (1+cos (π/((m:ℝ)+1)))/4 := by
  unfold frame
  rw [ray_probability,Nat.cast_zero,zero_mul,zero_div,sub_zero]
  have ht : 2*((m:ℝ)*(π/((m:ℝ)+1))/2) = π-π/((m:ℝ)+1) := by
    field_simp
    ring
  rw [ht,cos_pi_sub,sub_neg_eq_add]

theorem frame_value (m : ℕ) :
    equalBits 𝕜 (occupied 𝕜) (frame 𝕜 m 0) (frame 𝕜 m m) -
     (∑ i ∈ range m, equalBits 𝕜 (occupied 𝕜) (frame 𝕜 m i) (frame 𝕜 m (i+1))) =
       (((m:ℝ)+1)*cos (π/((m:ℝ)+1))-((m:ℝ)-1))/4 := by
  simp only [frame_last,frame_edge,sum_const,card_range,nsmul_eq_mul]
  ring

theorem attained (m : ℕ) (par : Even (m+1)) :
    ∃ (P : Four 𝕜 → Four 𝕜) (x : ℕ → Four 𝕜),
     (∀ a b, ⟪P a,b⟫_𝕜 = ⟪a,P b⟫_𝕜) ∧ (∀ a, P (P a)=P a) ∧
     (∀ i ≤ m, ‖x i‖=1) ∧ (∀ i < m, ⟪x i,x (i+1)⟫_𝕜 = 0) ∧
     ⟪x 0,x m⟫_𝕜 = 0 ∧
     equalBits 𝕜 P (x 0) (x m) -
       (∑ i ∈ range m, equalBits 𝕜 P (x i) (x (i+1))) =
       (((m:ℝ)+1)*cos (π/((m:ℝ)+1))-((m:ℝ)-1))/4 :=
  ⟨occupied 𝕜,frame 𝕜 m,occupied_sym 𝕜,occupied_idem 𝕜,fun i _ => frame_unit 𝕜 m i,
    fun i _ => frame_path 𝕜 m i,frame_close 𝕜 m par,frame_value 𝕜 m⟩

end P11C
