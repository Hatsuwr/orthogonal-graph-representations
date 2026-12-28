module

public import P11.Radical

@[expose] public section

/-! Real rays in two planes and the rank-two diagonal-plane projector. -/
open Finset Matrix
noncomputable section
namespace P11.Four

def rays : Matrix Point Vertex ℝ := Matrix.of fun x v =>
  if x.1 = v.1 then dir v x.2 else 0

def handle : Matrix Point Bool ℝ := Matrix.of fun x j =>
  if x.2 = j then eta else 0

lemma gram (v w : Vertex) : (raysᵀ * rays) v w = if v.1 = w.1 then ip v w else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases hv : v.1 <;> cases hw : w.1 <;> simp [ip,rays,hv,hw]

theorem real_rays : RealRays adj rays := by
  constructor
  · intro v
    simp [gram,ip_self]
  · rintro ⟨i,x,a⟩ ⟨j,y,b⟩ h
    rw [gram]
    rcases h with hn|⟨he,hn⟩
    · rw [ite_eq_right hn]
    · change x=y at he
      subst y
      split
      · next h =>
        change i=j at h
        subst j
        exact ip_orth _ _ hn
      · rfl

theorem real_handle : handleᵀ * handle = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases i <;> cases j <;> norm_num [handle,Matrix.one_apply] <;> nlinarith [eta_sq]

lemma coefficients (v : Vertex) (i : Bool) :
    (raysᵀ * handle) v i = eta * dir v i := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases hv : v.1 <;> cases i <;> simp [rays,handle,hv,mul_comm]

def K : Matrix Vertex Vertex ℂ := kernel (cpx rays) (cpx handle)

theorem K_entry (v w : Vertex) : K v w = (↑(ip v w / 2) : ℂ) := by
  rw [K, cpx_kernel,cpx_apply]
  congr 1
  rw [Matrix.mul_apply,ip,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply,coefficients,coefficients]
  calc
    _ = eta^2 * (dir v i * dir w i) := by ring
    _ = _ := by rw [eta_sq]; ring

theorem K_self (v : Vertex) : K v v = (1:ℂ)/2 := by
  rw [K_entry,ip_self]
  norm_num

theorem K_symm (v w : Vertex) : K v w = K w v := by
  rw [K_entry, K_entry, ip_symm]

theorem all_halves (v : Vertex) :
    captured ((cpx rays)ᴴ * cpx handle) v = 1/2 := by
  rw [cpx_adj,cpx_mul,cpx_captured,capturedR]
  have h := ip_self v
  simp only [ip,←sq] at h
  simp_rw [coefficients,mul_pow,eta_sq,← Finset.mul_sum,h,mul_one]

def pairDet (v w : Vertex) := (1 - ip v w ^ 2) / 4

lemma pairDet_K (v w : Vertex) :
    (↑(pairDet v w) : ℂ) = K v v * K w w - K v w * K w v := by
  rw [K_self,K_self,K_symm w v,K_entry,pairDet]
  push_cast
  ring

lemma pairDet_same (b t : Bool) :
    pairDet (b,t,false) (b,t,true) = 1/4 := by
  simp [pairDet, ip_orth b t (by decide : false ≠ true)]

lemma pairDet_mixed (c : Setting) (i j : Bool) :
    pairDet (false,c.1,i) (true,c.2,j) =
    if ((i == j) == (c.1 && c.2)) then (1+eta)/8 else (1-eta)/8 := by
  rw [pairDet, cross_sq]
  split <;> ring

lemma pairDet_symm (v w : Vertex) : pairDet v w = pairDet w v := by
  rw [pairDet,pairDet,ip_symm]

end P11.Four
