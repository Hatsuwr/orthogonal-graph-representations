module

public import P11.GapCut
public import P11.GapRay

@[expose] public section

/-! Dot 3's integer rows and the exact uniform gap, in dimension four. -/
open Matrix Finset Function
noncomputable section
namespace P11.Ten
open IntegerRay Wedge

/-- A₀, A₁, B₀, B₁, the three short tips and the three long-edge vertices. -/
def u : V → Row :=
  ![![1,0,0,0], ![3,4,0,0], ![0,0,12,5], ![0,0,12,-5], ![0,13,-5,12],
    ![0,13,5,12], ![-52,39,-25,60], ![-52,39,25,60], ![130,65,25,60], ![52,-39,145,10]]

def p : V → ℝ := IntegerRay.value ∘ u

theorem positive : ∀ i, 0 < pair (u i) (u i) := by decide +kernel

/-- Even the converse holds. These ten rows contain no accidental orthogonalities. -/
theorem zero_pattern : ∀ i j, E i j ↔ pair (u i) (u j) = 0 := by decide +kernel

theorem captured : p = ![1/2,1/2,1/2,1/2,25/26,25/26,121/130,81/130,61/78,61/78] := by
  funext i
  fin_cases i <;> norm_num [p,u,IntegerRay.value,Function.comp_apply,num,pair]

theorem total : ∑ i, p i = 7 + 8/195 := by
  rw [captured]
  norm_num [V,Fin.sum_univ_succ]

variable (𝕜 : Type) [RCLike 𝕜]

theorem projector : p ∈ Wedge.projective (Fin 4) 𝕜 E 2 :=
  IntegerRay.projective 𝕜 positive fun i j => (zero_pattern i j).mp

theorem separation (S : Finset V) (h : Small S) :
    (∑ i, House.binary S i) + 8/195 ≤ ∑ i, p i := by
  rw [total,binary_sum,univ_inter]
  have hm : (S.card : ℝ) ≤ 7 := by exact_mod_cast h.cut
  linarith

end P11.Ten