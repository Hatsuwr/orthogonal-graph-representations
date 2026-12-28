module

public import P11.CutTriangle

@[expose] public section

/-! Chord-aware bound on a five-cycle. Only the four correlations along
a signed square require an analytic estimate. -/
noncomputable section
open Matrix Finset
namespace P11.Cut
open Phase

variable {I V : Type} [Fintype I]

lemma ip_scal (a : ℝ) (x y : Vec I) :
    ip ((a:ℂ) • x) y = a * ip x y := by
  rw [ip,star_smul,smul_dotProduct,smul_eq_mul]
  simp [ip]

lemma energy_add (a b : Vec I) :
    energy (a + b) = energy a + energy b + 2 * ip a b := by
  rw [←ip_self,ip_add_l,ip_add_r,ip_add_r,ip_self,ip_self,ip_sym b a]
  ring

lemma energy_sub (a b : Vec I) :
    energy (a - b) = energy a + energy b - 2 * ip a b := by
  rw [←ip_self,ip_sub_l,ip_sub_r,ip_sub_r,ip_self,ip_self,ip_sym b a]
  ring

lemma square (x y : Vec I) (hx : energy x = 1) :
    0 ≤ 2 + energy y + 2 * Real.sqrt 2 * ip x y := by
  have h := energy_nonneg ((Real.sqrt 2 : ℂ) • x + y)
  rw [energy_add,← ip_self ((Real.sqrt 2 : ℂ) • x),ip_scal,
    ip_sym x,ip_scal,ip_self,hx,ip_scal] at h
  nlinarith only [h,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem chsh (a b c d : Vec I) (ha : energy a = 1) (hb : energy b = 1)
    (hc : energy c = 1) (hd : energy d = 1) :
    -(2 * Real.sqrt 2) ≤ ip a b + ip b c + ip c d - ip a d := by
  have h₁ := square b (a+c) hb
  have h₂ := square d (c-a) hd
  rw [energy_add,ha,hc,ip_add_r,ip_sym b a] at h₁
  rw [energy_sub,hc,ha,ip_sub_r,ip_sym d c,ip_sym d a,ip_sym c a] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2 * Real.sqrt 2)
  nlinarith only [h₁,h₂,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable [DecidableEq I] {E : V → V → Prop} {Q : V → Mat I} {h : Vec I}
  {k : ℕ} {p : V → ℝ}

def Pack (E : V → V → Prop) (k : ℕ) (L : List V) (i j : V) :=
  (L ++ [i,j]).Pairwise E ∧ L.length + 1 = k

lemma Pack.edge {L : List V} {i j : V} (g : Pack E k L i j) : E i j :=
  (List.pairwise_cons.mp (List.pairwise_append.mp g.1).2.1).1 _ (by simp)

lemma Model.bound (H : Model E k p Q h) {i j : V} {L : List V} (g : Pack E k L i j) :
    (p i + p j)/2 + accum L p ≤ (k:ℝ) - 1 + (1 - ip (vec Q h i) (vec Q h j))/4 := by
  have h₀ := g.2
  have ht := H.cut L i j g.1 (by omega)
  have he : (L.length:ℝ)+1 = (k:ℝ) := by exact_mod_cast h₀
  linarith

theorem Model.five (H : Model E k p Q h)
    {a b c d z : V} {L₁ L₂ L₃ L₄ L₅ : List V}
    (e₁ : Pack E k L₁ a b) (e₂ : Pack E k L₂ b c) (e₃ : Pack E k L₃ c d)
    (e₄ : Pack E k L₄ d z) (e₅ : Pack E k L₅ a z) (chord : E a d) :
    p a + p b + p c + p d + p z + accum L₁ p + accum L₂ p +
      accum L₃ p + accum L₄ p + accum L₅ p ≤ 5*(k:ℝ) - 7/2 + Real.sqrt 2/2 := by
  have h₁ := H.perimeter chord e₅.edge e₄.edge
  have h₂ := chsh _ _ _ _ (H.norm a) (H.norm b) (H.norm c) (H.norm d)
  linarith only [H.bound e₁,H.bound e₂,H.bound e₃,H.bound e₄,H.bound e₅,h₁,h₂]

#print axioms chsh
#print axioms Model.five
end P11.Cut
