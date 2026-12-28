module

public import P11.GapTheorem
public import P11.GapSecond
public import P11.GapBoundary

@[expose] public section

/-!
# Additional rational witnesses and the clique numbers

These rows clear the denominators separately in the alternative
ten- and eleven-vertex fixtures.
-/
open Finset Function
noncomputable section
namespace P11
open IntegerRay Wedge
namespace Ten

def paint3 : V → Fin 3 := ![0,0,1,1,2,2,2,2,0,1]

theorem clique_number :
    (∀ A, House.Clique E A → A.card ≤ 3) ∧ ∃ A, House.Clique E A ∧ A.card = 3 := by
  have hp : ∀ i j, E i j → paint3 i ≠ paint3 j := by decide +kernel
  have hc : Slice.Paint E 3 univ := ⟨fun i => paint3 i,fun i j => hp i j⟩
  exact ⟨fun A hA => by simpa using hc.bound hA,⟨T,cliques.1,by decide⟩⟩

def equalAngle : V → Row :=
  ![![1,0,0,0],
    ![6004033,4910256,0,0],
    ![0,0,2623,936],
    ![0,0,2623,-936],
    ![0,2785,-936,2623],
    ![0,2785,936,2623],
    ![-4910256,6004033,-2606760,7305055],
    ![-4910256,6004033,2606760,7305055],
    ![124432287,31625609,18247320,51135385],
    ![34371792,-42028231,127823145,12033985]]

def equalProfile : V → ℝ := IntegerRay.value ∘ equalAngle

theorem equal_dots : ∀ i j, E i j ↔ pair (equalAngle i) (equalAngle j) = 0 := by
  decide +kernel

theorem equal_values :
    equalProfile = ![1/2,1/2,1/2,1/2,2704/2785,2704/2785,2704/2785,16376832784/21601086625,574651016613/820841291750,574651016613/820841291750] := by
  funext i
  fin_cases i <;> norm_num [equalProfile,equalAngle,IntegerRay.value,Function.comp_apply,num,pair]

theorem equal_gap :
    GapWitness E 2 equalProfile (fun _ => 1) 7 (29159056934/410420645875) := by
  refine ⟨perfect,symm,verified.upper,verified.tight,?_,?_,by norm_num⟩
  · intro J 𝕜 _ _ _ hd
    have hn : ∀ i, 0 < pair (equalAngle i) (equalAngle i) := by decide +kernel
    exact pad_projective (IntegerRay.projective 𝕜 hn (fun i j => (equal_dots i j).mp))
      (by simpa [IntegerRay.I] using hd)
  · rw [equal_values]
    norm_num [V,score,Fin.sum_univ_succ]

theorem edge_count : ((univ : Finset (V × V)).filter
    (fun ij => ij.1 < ij.2 ∧ E ij.1 ij.2)).card = 16 := by decide +kernel

theorem improved_family {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 0 < m) :
    GapWitness (adj (k-2) m) k
      ((Sum.elim equalProfile (fun _ => 1)) ∘ Sigma.fst)
      (fun _ => 1) (m * (3*k+1)) ((m : ℝ)*(29159056934/410420645875)) := by
  have h := (equal_gap.raise (Fin (k-2)) 3 (by simp [V])).uniformize m hm
  rw [Fintype.card_fin,show 2+(k-2) = k by omega,show 7 + (k-2)*3 = 3*k+1 by omega] at h
  exact h

end Ten

namespace Gap

def paint4 : V → Fin 4 := ![0,0,1,1,2,3,2,2,2,1,1]

theorem clique_number :
    (∀ A, House.Clique E A → A.card ≤ 4) ∧ ∃ A, House.Clique E A ∧ A.card = 4 := by
  have hp : ∀ i j, E i j → paint4 i ≠ paint4 j := by decide +kernel
  have hc : Slice.Paint E 4 univ := ⟨fun i => paint4 i,fun i j => hp i j⟩
  exact ⟨fun A hA => by simpa using hc.bound hA,⟨T,cliques.1,by decide⟩⟩

theorem edge_count : ((univ : Finset (V × V)).filter
    (fun ij => ij.1 < ij.2 ∧ E ij.1 ij.2)).card = 19 := by decide +kernel

def alternative : V → Row :=
  ![![1,0,0,0], ![3,4,0,0], ![0,0,12,5], ![0,0,12,-5], ![-52,39,25,60],
    ![-52,39,-25,-60], ![0,13,-5,12], ![0,13,5,12], ![-52,39,-25,60],
    ![52,-39,145,10], ![52,-39,35,-85]]

def altProfile : V → ℝ := IntegerRay.value ∘ alternative

theorem alt_dots : ∀ i j, E i j ↔ pair (alternative i) (alternative j) = 0 := by
  decide +kernel

theorem alt_values :
    altProfile = ![1/2,1/2,1/2,1/2,81/130,49/130,25/26,25/26,121/130,61/78,353/390] := by
  funext i
  fin_cases i <;> norm_num [altProfile,alternative,IntegerRay.value,Function.comp_apply,num,pair]

theorem alt_gap : GapWitness E 2 altProfile weight' 8 (8/195) := by
  refine ⟨perfect,symm,verified.upper,verified.tight,?_,?_,by norm_num⟩
  · intro J 𝕜 _ _ _ hd
    have hn : ∀ i, 0 < pair (alternative i) (alternative i) := by decide +kernel
    exact pad_projective (IntegerRay.projective 𝕜 hn (fun i j => (alt_dots i j).mp))
      (by simpa [IntegerRay.I] using hd)
  · rw [weight'_eval,alt_values]
    norm_num [base,total]

theorem alt_both : score (fun i => (weight i : ℝ)) altProfile = 6 + 8/195 := by
  rw [weight_eval,alt_values]
  norm_num [base]

end Gap
end P11
