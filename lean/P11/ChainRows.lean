module

public import P11.ChainGraph
public import P11.GapRay

@[expose] public section

/-!
# Stereographic directions for the alternating path

The j-th core direction has integral representative
(L²−j², 2Lj), of length L²+j². A tip is the sum of the
two unit perpendiculars with both denominators cleared.
-/
open Finset Function
noncomputable section
namespace P11.Chain
open IntegerRay

variable {L : ℕ}

def h (L i : ℕ) : ℤ := (L : ℤ)^2 - (i : ℤ)^2
def v (L i : ℕ) : ℤ := 2 * L * i
def len (L i : ℕ) : ℤ := (L : ℤ)^2 + (i : ℤ)^2

def coreRow (i : Node L) : Row :=
  if part i then ![h L i,v L i,0,0] else ![0,0,h L i,v L i]

def tipRow (i : Fin L) : Row :=
  let s := len L i
  let t := len L (i.val+1)
  if part i.castSucc then
    ![-v L i*t,h L i*t,-v L (i.val+1)*s,h L (i.val+1)*s]
  else
    ![-v L (i.val+1)*s,h L (i.val+1)*s,-v L i*t,h L i*t]

def longRow : Fin 3 → Row := ![![0,1,-1,0],![0,2,2,3],![3,2,2,0]]

def row : X L → Row
  | .inl i => coreRow i
  | .inr (.inl j) => tipRow j
  | .inr (.inr j) => longRow j

def profile (L : ℕ) : X L → ℝ := IntegerRay.value ∘ row

lemma different (i : Fin L) : part i.succ = !part i.castSucc := by
  by_cases h0 : i.val % 2 = 0
  · simp [part,h0,show (i.val+1)%2 ≠ 0 by omega]
  · simp [part,h0,show (i.val+1)%2 = 0 by omega]

lemma len_positive (hL : 0 < L) (i : ℕ) : 0 < len L i := by
  unfold len
  positivity

lemma core_sq (i : Node L) : pair (coreRow i) (coreRow i) = (len L i)^2 := by
  cases hp : part i <;> simp [pair,coreRow,hp,h,v,len] <;> ring

lemma tip_sq (i : Fin L) :
    pair (tipRow i) (tipRow i) = 2 * (len L i * len L (i.val+1))^2 := by
  cases hp : part i.castSucc <;> simp [pair,tipRow,hp,h,v,len] <;> ring

lemma core_num (i : Node L) : num (coreRow i) = (len L i)^2 := by
  cases hp : part i <;> simp [num,coreRow,hp,h,v,len] <;> ring

lemma tip_num (i : Fin L) :
    num (tipRow i) = 4 * (len L i * len L (i.val+1)) *
      (len L i * len L (i.val+1) - (L : ℤ)^2) := by
  cases hp : part i.castSucc <;> simp [num,tipRow,hp,h,v,len] <;> ring

theorem row_nonzero (hL : 0 < L) : ∀ i : X L, 0 < pair (row i) (row i) := by
  rintro (i|j|k)
  · rw [row,core_sq]
    have h0 := len_positive hL i
    positivity
  · rw [row,tip_sq]
    have h0 := len_positive hL j
    have h1 := len_positive hL (j.val+1)
    positivity
  · fin_cases k <;> norm_num [row,pair,longRow]

lemma pair_comm (x y : Row) : pair x y = pair y x := by
  simp [pair,mul_comm]

lemma core_orth (i j : Node L) (hne : part i ≠ part j) :
    pair (coreRow i) (coreRow j) = 0 := by
  cases hu : part i <;> cases hw : part j <;>
    simp [pair,coreRow,hu,hw] at hne ⊢

lemma tip_orth (j : Fin L) (i : Node L) (he : i = j.castSucc ∨ i = j.succ) :
    pair (coreRow i) (tipRow j) = 0 := by
  rcases he with rfl|rfl <;> cases hv : part j.castSucc <;>
    simp [pair,coreRow,tipRow,different,hv] <;> ring

lemma long_orth (ho : L%2=1) (i : Node L) (j : Fin 3) (he : attached i j) :
    pair (coreRow i) (longRow j) = 0 := by
  rcases he with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    norm_num [coreRow,longRow,pair,h,v,part,ho]

theorem prescribed_dots (G : Core L) : ∀ i j, G.adj i j → pair (row i) (row j) = 0 := by
  rintro (i|i|i) (j|j|j) he
  · exact core_orth _ _ (G.cross _ _ he)
  · exact tip_orth j i he
  · exact long_orth G.odd i j he
  · rw [pair_comm]
    exact tip_orth i j he
  · contradiction
  · contradiction
  · rw [pair_comm]
    exact long_orth G.odd j i he
  · contradiction
  · fin_cases i <;> fin_cases j <;> norm_num [Core.adj] at he <;>
      norm_num [row,pair,longRow]

theorem projector (G : Core L) (𝕜 : Type) [RCLike 𝕜] :
    profile L ∈ Wedge.projective (Fin 4) 𝕜 G.adj 2 :=
  IntegerRay.projective 𝕜 (row_nonzero G.positive) (prescribed_dots G)

theorem center_value (hL : 0 < L) (i : Node L) : profile L (node i) = 1/2 := by
  have hs : 0 < (len L i : ℝ) := by exact_mod_cast len_positive hL i
  simp only [profile,Function.comp_apply,node,row,IntegerRay.value,core_num,core_sq]
  push_cast
  field_simp

theorem short_value (hL : 0 < L) (i : Fin L) :
    profile L (tip i) = 1 - (L : ℝ)^2 / ((len L i : ℝ) * len L (i.val+1)) := by
  have hs : 0 < (len L i : ℝ) := by exact_mod_cast len_positive hL i
  have ht : 0 < (len L (i.val+1) : ℝ) := by exact_mod_cast len_positive hL (i.val+1)
  simp only [profile,Function.comp_apply,tip,row,IntegerRay.value,tip_num,tip_sq]
  push_cast
  field_simp
  ring

theorem long_values :
    profile L (c L) = 1/2 ∧ profile L (d L) = 29/34 ∧ profile L (e L) = 29/34 := by
  norm_num [profile,Function.comp_apply,c,d,e,aux,row,IntegerRay.value,longRow,num,pair]

lemma lower_len (L j : ℕ) : (L : ℝ)^2 ≤ (len L j : ℝ) := by
  unfold len
  push_cast
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem short_lower (hL : 0 < L) (i : Fin L) :
    1 - 1 / (L : ℝ)^2 ≤ profile L (tip i) := by
  rw [short_value hL]
  apply sub_le_sub_left
  have hs : 0 < (len L i : ℝ) := by exact_mod_cast len_positive hL i
  have ht : 0 < (len L (i.val+1) : ℝ) := by exact_mod_cast len_positive hL (i.val+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul (lower_len _ _) (lower_len _ _) (sq_nonneg _) hs.le

end P11.Chain
