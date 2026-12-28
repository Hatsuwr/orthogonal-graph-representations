module

public import P11C.Factor

@[expose] public section

/-! The stated bound for a finite positive contraction. -/
noncomputable section
namespace P11C
open Real Finset Matrix
open scoped InnerProductSpace ComplexOrder
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]


omit [DecidableEq ι] in
def probability (P : Matrix ι ι 𝕜) (x y : Vec ι 𝕜) : ℝ :=
  let p := RCLike.re ⟪x,act P x⟫_𝕜
  let q := RCLike.re ⟪y,act P y⟫_𝕜
  1-p-q+2*p*q-2*‖⟪x,act P y⟫_𝕜‖^2

theorem total {A B P : Matrix ι ι 𝕜} (ha : Aᴴ * A = P) (hb : Bᴴ * B = 1-P)
    (x y : Vec ι 𝕜) :
    ⟪act A x,act A y⟫_𝕜+⟪act B x,act B y⟫_𝕜=⟪x,y⟫_𝕜 := by
  rw [ip_factor ha,ip_factor hb,←inner_add_right]
  have h : act P y + act (1-P) y = y := by
    ext i
    simp [act,sub_mulVec]
  rw [h]

theorem contraction_cycle {P : Matrix ι ι 𝕜} (hp : P.PosSemidef) (hP : (1-P).PosSemidef)
    {m : ℕ} (hm : 3 ≤ m) (par : Even (m+1))
    (x : ℕ → Vec ι 𝕜) (h : ∀ i ≤ m, ‖x i‖=1)
    (path : ∀ i < m, ⟪x i,x (i+1)⟫_𝕜 = 0) (closing : ⟪x 0,x m⟫_𝕜 = 0) :
    probability P (x 0) (x m) - (∑ i ∈ range m, probability P (x i) (x (i+1))) ≤
       (((m:ℝ)+1)*cos (π/((m:ℝ)+1))-((m:ℝ)-1))/4 := by
  obtain ⟨A,ha⟩ := factor hp
  obtain ⟨B,hb⟩ := factor hP
  have hunit (i : ℕ) (hi : i ≤ m) : ‖act A (x i)‖^2 + ‖act B (x i)‖^2 = 1 := by
    have hh := congrArg RCLike.re (total ha hb (x i) (x i))
    simpa only [map_add,inner_self_eq_norm_sq,h i hi,one_pow] using hh
  let v (i : ℕ) : Split (Vec ι 𝕜) :=
    ⟨act A (x (min i m)),act B (x (min i m)),hunit _ (min_le_right _ _)⟩
  have orth (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (e : ⟪x i,x j⟫_𝕜=0) :
      Split.orth 𝕜 (v i) (v j) := by
    simp only [Split.orth,v,min_eq_left hi,min_eq_left hj]
    exact (total ha hb _ _).trans e
  have value (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      Split.original 𝕜 (v i) (v j) = probability P (x i) (x j) := by
    simp only [Split.original,v,min_eq_left hi,min_eq_left hj,probability,←ip_factor ha,inner_self_eq_norm_sq]
  have a (i : ℕ) (hi : i ∈ range m) : Split.original 𝕜 (v i) (v (i+1)) =
      probability P (x i) (x (i+1)) := value i (i+1) (mem_range.mp hi).le (mem_range.mp hi)
  have e := even_path 𝕜 v (by omega : 1 ≤ m) par
    (fun i hi => orth _ _ hi.le hi (path i hi)) (orth _ _ (Nat.zero_le m) le_rfl closing)
  rw [value _ _ (Nat.zero_le m) le_rfl,sum_congr rfl a] at e
  exact e

end P11C
