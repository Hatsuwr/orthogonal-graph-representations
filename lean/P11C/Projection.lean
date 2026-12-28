module

public import P11C.Even

@[expose] public section

/-! The path inequality for an orthogonal projection in a real or
complex inner product space. A cycle has m+1 vertices indexed by 0..m.
No assumption is made about any other input values or nonedges. -/
noncomputable section
namespace P11C
open Real Finset
open scoped InnerProductSpace
variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (P : H → H)

def equalBits (x y : H) : ℝ :=
  1-‖P x‖^2-‖P y‖^2+2*‖P x‖^2*‖P y‖^2-2*‖⟪x,P y⟫_𝕜‖^2

variable (sym : ∀ x y, ⟪P x,y⟫_𝕜 = ⟪x,P y⟫_𝕜) (idem : ∀ x, P (P x)=P x)
include sym idem

theorem decompose (x y : H) :
    ⟪P x,P y⟫_𝕜 + ⟪x-P x,y-P y⟫_𝕜 = ⟪x,y⟫_𝕜 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,sym x y,sym x (P y),idem]
  ring

theorem energy (x : H) : ‖P x‖^2+‖x-P x‖^2 = ‖x‖^2 := by
  have t := congrArg RCLike.re (decompose 𝕜 P sym idem x x)
  simpa only [map_add,inner_self_eq_norm_sq] using t

/-- The determinantal equality probabilities after alternating bit
flips obey the sharp excess bound over the path union inequality. Here
equalBits denotes the original equality event, hence the flipped
mismatch. Rigidity and the attaining construction are separate. -/
theorem projection_cycle {m : ℕ} (hm : 3 ≤ m) (par : Even (m+1))
    (x : ℕ → H) (h : ∀ i ≤ m, ‖x i‖=1)
    (path : ∀ i < m, ⟪x i,x (i+1)⟫_𝕜 = 0) (closing : ⟪x 0,x m⟫_𝕜 = 0) :
    equalBits 𝕜 P (x 0) (x m) -
       (∑ i ∈ range m, equalBits 𝕜 P (x i) (x (i+1))) ≤
       (((m:ℝ)+1)*cos (π/((m:ℝ)+1))-((m:ℝ)-1))/4 := by
  let v (i : ℕ) : Split H :=
    ⟨P (x (min i m)), x (min i m)-P (x (min i m)), by
      rw [energy 𝕜 P sym idem,h _ (min_le_right _ _),one_pow]⟩
  have orth (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (e : ⟪x i,x j⟫_𝕜=0) :
      Split.orth 𝕜 (v i) (v j) := by
    simp only [Split.orth,v,min_eq_left hi,min_eq_left hj]
    exact (decompose 𝕜 P sym idem _ _).trans e
  have value (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      Split.original 𝕜 (v i) (v j) = equalBits 𝕜 P (x i) (x j) := by
    simp only [Split.original,v,min_eq_left hi,min_eq_left hj,equalBits]
    rw [sym (x i) (P (x j)),idem]
  have a (i : ℕ) (hi : i ∈ range m) : Split.original 𝕜 (v i) (v (i+1)) =
      equalBits 𝕜 P (x i) (x (i+1)) := value i (i+1) (mem_range.mp hi).le (mem_range.mp hi)
  have e := even_path 𝕜 v (by omega : 1 ≤ m) par
    (fun i hi => orth _ _ hi.le hi (path i hi)) (orth _ _ (Nat.zero_le m) le_rfl closing)
  rw [value _ _ (Nat.zero_le m) le_rfl,sum_congr rfl a] at e
  exact e

end P11C