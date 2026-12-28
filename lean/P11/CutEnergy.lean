module

public import P11.PhasePaths

@[expose] public section

/-! An arbitrary system of commuting (along edges) orthogonal measurements.
A forbidden joint outcome costs at least the corresponding joint weight.
All energies are finite sums in the realification of a complex space. -/
noncomputable section
open Matrix Finset
namespace P11.Cut
open Phase
variable {I V : Type} [Fintype I] [DecidableEq I]

structure Model (E : V → V → Prop) (k : ℕ) (p : V → ℝ) (Q : V → Mat I) (h : Vec I) : Prop where
  adj : ∀ i, (Q i)ᴴ = Q i
  sq : ∀ i, Q i * Q i = Q i
  comm : ∀ i j, E i j → Q i * Q j = Q j * Q i
  unit : energy h = 1
  expect : ∀ i, ip h (Q i *ᵥ h) = p i
  zero : ∀ L : List V, L.Pairwise E → k < L.length → (L.map Q).prod *ᵥ h = 0

variable {E : V → V → Prop} {Q : V → Mat I} {h : Vec I} {k : ℕ} {p : V → ℝ}

omit [DecidableEq I] in
lemma ip_sub_l (u v w : Vec I) : ip (u-v) w = ip u w - ip v w := by
  simp [ip,sub_dotProduct]

omit [DecidableEq I] in
lemma ip_sub_r (u v w : Vec I) : ip u (v-w) = ip u v - ip u w := by
  simp [ip,dotProduct_sub]

lemma Model.adjoint (H : Model E k p Q h) (i : V) (v w : Vec I) :
    ip (Q i *ᵥ v) w = ip v (Q i *ᵥ w) := by
  rw [ip,star_mulVec,← dotProduct_mulVec,H.adj,ip]

lemma Model.orth (H : Model E k p Q h) (i : V) (v : Vec I) :
    energy (Q i *ᵥ v) = ip v (Q i *ᵥ v) := by
  rw [← ip_self,H.adjoint,mulVec_mulVec,H.sq]

lemma Model.split (H : Model E k p Q h) (i : V) (v : Vec I) :
    energy (Q i *ᵥ v) + energy (v - Q i *ᵥ v) = energy v := by
  rw [←ip_self (v - Q i *ᵥ v),ip_sub_l,ip_sub_r,ip_sub_r,ip_self,ip_self,
    ip_sym (Q i *ᵥ v) v,H.orth]
  ring

lemma Model.shrink (H : Model E k p Q h) (L : List V) (v : Vec I) :
    energy ((L.map Q).prod *ᵥ v) ≤ energy v := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,← mulVec_mulVec]
    exact (le_of_le_of_eq (le_add_of_nonneg_right (energy_nonneg _)) (H.split i _)).trans ih

lemma Model.commute_list (H : Model E k p Q h) (i : V) (L : List V) (he : ∀ j ∈ L, E i j) :
    Q i * (L.map Q).prod = (L.map Q).prod * Q i := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons,List.prod_cons,← Matrix.mul_assoc,H.comm i j (he j (by simp)),
      Matrix.mul_assoc,ih (fun v hv => he v (by simp [hv])),← Matrix.mul_assoc]

lemma Model.loss (H : Model E k p Q h) (L : List V) (i j : V)
    (hc : (L ++ [i,j]).Pairwise E) :
    energy (Q i *ᵥ Q j *ᵥ h) ≤
      energy (((L ++ [i,j]).map Q).prod *ᵥ h) + accum L (fun z => 1 - p z) := by
  induction L with
  | nil => simp [Matrix.mulVec_mulVec]
  | cons z L ih =>
    rw [List.cons_append,List.pairwise_cons] at hc
    let A := ((L ++ [i,j]).map Q).prod
    have h₁ := H.split z (A *ᵥ h)
    have h₂ : (A *ᵥ h) - Q z *ᵥ (A *ᵥ h) = A *ᵥ (h - Q z *ᵥ h) := by
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      exact congrArg (fun X => A *ᵥ h - X *ᵥ h) (H.commute_list z _ hc.1)
    rw [h₂] at h₁
    have h₃ := H.shrink (L++[i,j]) (h-Q z *ᵥ h)
    have h₄ := H.split z h
    rw [H.unit,H.orth,H.expect] at h₄
    rw [List.cons_append,List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,accum_cons]
    unfold A at h₁
    linarith only [ih hc.2,h₁,h₃,h₄]

lemma Model.both (H : Model E k p Q h) (L : List V) (i j : V)
    (hc : (L ++ [i,j]).Pairwise E) (hk : k < L.length + 2) :
    ip (Q i *ᵥ h) (Q j *ᵥ h) ≤ accum L (fun z => 1 - p z) := by
  have hij := (List.pairwise_cons.mp (List.pairwise_append.mp hc).2.1).1 j (by simp)
  have he : energy (Q i *ᵥ Q j *ᵥ h) = ip (Q i *ᵥ h) (Q j *ᵥ h) := by
    rw [H.orth,H.adjoint j,Matrix.mulVec_mulVec,← H.comm i j hij,
      ← Matrix.mulVec_mulVec,show Q j *ᵥ Q j *ᵥ h = Q j *ᵥ h by
        rw [Matrix.mulVec_mulVec,H.sq],H.adjoint i]
  have hl := H.loss L i j hc
  rw [H.zero _ hc (by simpa using hk),he,← ip_self (0 : Vec I),ip_zero_l,zero_add] at hl
  exact hl

#print axioms Model.both
end P11.Cut
