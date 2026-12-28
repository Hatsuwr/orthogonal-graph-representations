module

public import P11.CutEnergy

@[expose] public section

/-! The triangle inequality forced by commuting observables improves the
odd-cycle relaxation, and the remaining four terms form a CHSH expression. -/
noncomputable section
open Matrix Finset
namespace P11.Cut
open Phase
variable {I V : Type} [Fintype I] [DecidableEq I]

structure Proj (A : Mat I) : Prop where
  adj : Aᴴ = A
  sq : A * A = A

variable {A B D : Mat I}

omit [DecidableEq I] in
lemma Proj.mul (ha : Proj A) (hb : Proj B) (hc : A * B = B * A) :
    Proj (A * B) := by
  constructor
  · rw [conjTranspose_mul,ha.adj,hb.adj,hc]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc A B A,←hc,← Matrix.mul_assoc,
      ha.sq,Matrix.mul_assoc,hb.sq]

lemma Proj.compl (ha : Proj A) : Proj (1-A) := by
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,ha.adj]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,ha.sq,sub_self,sub_zero]

omit [DecidableEq I] in
lemma Proj.positive (ha : Proj A) (h : Vec I) : 0 ≤ ip h (A *ᵥ h) := by
  have he : energy (A *ᵥ h) = ip h (A *ᵥ h) := by
    rw [← ip_self,ip,star_mulVec,← dotProduct_mulVec,ha.adj,mulVec_mulVec,ha.sq,ip]
  exact (energy_nonneg _).trans_eq he

omit [DecidableEq I] in
lemma Proj.triple (ha : Proj A) (hb : Proj B) (hd : Proj D)
    (hab : A*B=B*A) (had : A*D=D*A) (hbd : B*D=D*B) (h : Vec I) :
    0 ≤ ip h (A *ᵥ B *ᵥ D *ᵥ h) := by
  rw [mulVec_mulVec,mulVec_mulVec]
  apply ((ha.mul hb hab).mul hd _).positive
  rw [Matrix.mul_assoc,hbd,← Matrix.mul_assoc,had,Matrix.mul_assoc]

lemma neg_comm (h : A*B=B*A) : (1-A)*(1-B) = (1-B)*(1-A) := by
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h]
  abel

variable {E : V → V → Prop} {Q : V → Mat I} {h : Vec I} {k : ℕ} {p : V → ℝ}

lemma Model.triangle (H : Model E k p Q h) {i j z : V} (hij : E i j) (hiz : E i z)
    (hjz : E j z) :
    p i + p j + p z ≤ 1 + ip (Q i *ᵥ h) (Q j *ᵥ h) +
      ip (Q i *ᵥ h) (Q z *ᵥ h) + ip (Q j *ᵥ h) (Q z *ᵥ h) := by
  have pr (x) : Proj (Q x) := ⟨H.adj x,H.sq x⟩
  have h₁ := (pr i).triple (pr j) (pr z) (H.comm _ _ hij) (H.comm _ _ hiz) (H.comm _ _ hjz) h
  have h₂ := (pr i).compl.triple (pr j).compl (pr z).compl
    (neg_comm (H.comm _ _ hij)) (neg_comm (H.comm _ _ hiz)) (neg_comm (H.comm _ _ hjz)) h
  simp only [sub_mulVec,one_mulVec,mulVec_sub,ip_sub_r,ip_self,H.unit,H.expect] at h₂
  rw [H.adjoint,H.adjoint,H.adjoint]
  linarith only [h₁,h₂]

def vec (Q : V → Mat I) (h : Vec I) (i : V) : Vec I :=
  h - (Q i *ᵥ h + Q i *ᵥ h)

lemma Model.inner (H : Model E k p Q h) (i j : V) :
    ip (vec Q h i) (vec Q h j) = 1 - 2*p i - 2*p j + 4*ip (Q i *ᵥ h) (Q j *ᵥ h) := by
  unfold vec
  simp only [ip_sub_l,ip_sub_r,ip_add_l,ip_add_r,ip_self,H.unit,H.expect]
  rw [ip_sym (Q i *ᵥ h) h,H.expect]
  ring

lemma Model.norm (H : Model E k p Q h) (i : V) : energy (vec Q h i) = 1 := by
  rw [← ip_self,H.inner,ip_self,H.orth,H.expect]
  ring

lemma Model.perimeter (H : Model E k p Q h) {i j z : V}
    (hij : E i j) (hiz : E i z) (hjz : E j z) :
    -1 ≤ ip (vec Q h i) (vec Q h j) + ip (vec Q h i) (vec Q h z) +
      ip (vec Q h j) (vec Q h z) := by
  rw [H.inner,H.inner,H.inner]
  linarith only [H.triangle hij hiz hjz]

lemma Model.cut (H : Model E k p Q h) (L : List V) (i j : V)
    (hc : (L ++ [i,j]).Pairwise E) (hk : k < L.length + 2) :
    (p i + p j)/2 + accum L p ≤ L.length + (1 - ip (vec Q h i) (vec Q h j))/4 := by
  have he : accum L (fun _ => (1:ℝ)) = L.length := by simp [accum]
  have hb := H.both L i j hc hk
  rw [accum_sub L (fun _ => (1:ℝ)) p,he] at hb
  rw [H.inner]
  linarith

#print axioms Model.perimeter
#print axioms Model.cut
end P11.Cut
