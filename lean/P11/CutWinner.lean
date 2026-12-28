module

public import P11.CutBox

@[expose] public section

/-! A strict three-way comparison for a single uniform objective on each perfect host. -/
noncomputable section
open Finset Function
namespace P11.Decorated
open Wedge
variable {r : ℕ}

theorem binary_bound {S : Finset (V r)} (hS : Slice.Paint (edge r) (2+r) S) :
    S.card ≤ 7 + r*5 := by
  have hb : Box r (House.binary S) := by
    constructor
    · intro i
      rcases bits S i with he|he <;> norm_num [he]
    · intro A h
      rw [P11.binary_sum,inter_comm,Fintype.card_fin]
      exact_mod_cast hS.bound h
  have h := box_upper hb
  rw [P11.binary_sum,univ_inter] at h
  by_contra! hn
  have hc : 7 + r*5 + 1 ≤ S.card := hn
  have hx : ((7 + r*5 + 1 : ℕ):ℝ) ≤ S.card := by exact_mod_cast hc
  push_cast at h hx
  linarith only [h,hx]

def winner (r : ℕ) : Finset (V r) := Ten.winner.disjSum univ

lemma winner_card (r : ℕ) : (winner r).card = 7 + r*5 := by
  simp [winner,J,Ten.winner_size,Nat.mul_comm]

lemma winner_bi {d : ℕ} (hd : (2+r)+2 ≤ d) : BiPaint (edge r) d (2+r) (winner r) := by
  constructor
  · apply (perfect r).paint_iff.mpr
    intro A ha
    obtain ⟨hl,hr⟩ := left_bound ha
    have hx := Ten.winner_red.bound hl
    have he : winner r ∩ A = (Ten.winner ∩ A.toLeft).disjSum A.toRight := by
      ext x
      cases x <;> simp [winner]
    rw [he,card_disjSum]
    exact Nat.add_le_add hx hr
  · refine ⟨fun _ => ⟨0, by omega⟩,?_⟩
    rintro ⟨i|i,hi⟩ ⟨j|j,hj⟩ he <;> simp [winner] at hi hj
    exact (Ten.winner_blue i j hi hj he).elim

def point (r : ℕ) : V r → ℝ :=
  (Sum.elim Ten.equalProfile (fun _ => 1)) ∘ collapse r

def margin : ℝ := 29159056934/410420645875

theorem witness (r : ℕ) : GapWitness (edge r) (2+r) (point r) (fun _ => 1)
    (7+r*5) margin := by
  refine ⟨perfect r,symm,?_,?_,?_,?_,by norm_num [margin]⟩
  · intro S h
    simpa using binary_bound h
  · intro d hd
    exact ⟨winner r,winner_bi hd,by simp [winner_card]⟩
  · intro I 𝕜 _ _ _ hd
    have h := Ten.equal_gap.raise (Fin r) 5 (by simp [Ten.V])
    rw [Fintype.card_fin] at h
    exact pull_projective (h.actual I 𝕜 hd) (collapse r) preserves
  · have h : ∑ i, Ten.equalProfile i = 7+margin := by
      simpa [score,margin] using Ten.equal_gap.evaluation
    simp [point,score,collapse,Fintype.sum_sum_type,h,J]
    ring

#print axioms witness
end P11.Decorated
