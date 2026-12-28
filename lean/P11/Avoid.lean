module

public import P11.DPP
public import P11.Colors

@[expose] public section

/-!
# Projection DPP inclusion formula

Deleting any specified family of coefficient rows gives the joint avoidance
probability. Complementation turns it into the inclusion formula.
-/
open Matrix Finset Function
noncomputable section
namespace P11
variable {I C B : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  [Fintype B] [DecidableEq B]

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
lemma atoms_mul (e : B → I) (W : Matrix I C ℂ) :
    (atoms e)ᴴ * W = W.submatrix e id := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single_of_mem (e i) (mem_univ _)]
  · simp [atoms]
  · intro k _ hk
    simp [atoms,hk]

omit [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq B] in
lemma atoms_apply_left (e : B → I) (he : Injective e) (W : Matrix B C ℂ) (i : B) (j : C) :
    (atoms e * W) (e i) j = W i j := by
  rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
  · simp [atoms]
  · intro k _ hk
    simp [atoms, he.eq_iff, Ne.symm hk]

omit [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq B] in
lemma atoms_apply_out (e : B → I) (W : Matrix B C ℂ) {i : I} (hi : i ∉ Set.range e) (j : C) :
    (atoms e * W) i j = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  simp [atoms,show i ≠ e k from fun h => hi ⟨_,h.symm⟩]

def miss (W : Matrix I C ℂ) (e : B → I) :=
  W - atoms e * ((atoms e)ᴴ * W)

omit [Fintype C] [DecidableEq C] [DecidableEq B] in
theorem miss_in (W : Matrix I C ℂ) {e : B → I} (he : Injective e) (i : B) (a : C) :
    miss W e (e i) a = 0 := by
  rw [miss,Matrix.sub_apply, atoms_apply_left e he, atoms_mul]
  exact sub_self _

omit [Fintype C] [DecidableEq C] [DecidableEq B] in
theorem miss_out (W : Matrix I C ℂ) {e : B → I} {i : I} (hi : i ∉ Set.range e) (a : C) :
    miss W e i a = W i a := by
  rw [miss,Matrix.sub_apply,atoms_apply_out _ _ hi,sub_zero]

omit [DecidableEq B] in
theorem miss_sample (W : Matrix I C ℂ) {e : B → I} (he : Injective e) (s : C → I) :
    sample (miss W e) s = sample W s * ∏ i, (if e i ∈ Set.range s then 0 else 1 : ℝ) := by
  by_cases h : ∃ i, e i ∈ Set.range s
  · obtain ⟨i,hi⟩ := h
    have hz : (∏ k, (if e k ∈ Set.range s then 0 else 1 : ℝ)) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    have hm : amplitude (miss W e) s = 0 := by
      obtain ⟨a,ha⟩ := hi
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro j
      simp [ha,miss_in W he]
    rw [hz,mul_zero]
    simp [sample,hm]
  · have ht (a : C) : s a ∉ Set.range e :=
      fun ⟨i,hi⟩ => h ⟨i,a,hi.symm⟩
    have hk : (miss W e).submatrix s id = W.submatrix s id := by
      ext a b
      exact miss_out _ (ht a) _
    push Not at h
    simp [h,sample,amplitude,hk]

omit [Fintype C] in
theorem miss_gram (W : Matrix I C ℂ) (hW : Wᴴ * W = 1) {e : B → I} (he : Injective e) :
    (miss W e)ᴴ * miss W e = 1 - (W.submatrix e id)ᴴ * W.submatrix e id := by
  let D := atoms e
  have hD : Dᴴ * D = 1 := by
    ext i j
    simp [D,atoms_dot,he.eq_iff,Matrix.one_apply]
  have ht : Dᴴ * miss W e = 0 := by
    change Dᴴ * (W - D * (Dᴴ * W)) = 0
    rw [Matrix.mul_sub,← Matrix.mul_assoc, hD,Matrix.one_mul,sub_self]
  have hs : (miss W e)ᴴ * miss W e = Wᴴ * miss W e := by
    change (W - D * (Dᴴ * W))ᴴ * miss W e = _
    rw [conjTranspose_sub,Matrix.sub_mul,conjTranspose_mul,Matrix.mul_assoc,
      ht,Matrix.mul_zero,sub_zero]
  rw [hs,miss,Matrix.mul_sub,hW,← Matrix.mul_assoc, ← atoms_mul e W,
     Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem miss_total (W : Matrix I C ℂ) (hW : Wᴴ * W = 1) {e : B → I} (he : Injective e) :
    (↑(∑ s, sample (miss W e) s) : ℂ) =
      (1 - (W * Wᴴ).submatrix e e).det := by
  rw [sample_total, miss_gram W hW he,Matrix.det_one_sub_mul_comm]
  rfl

def hit (s : C → I) (i : I) : ℝ := if i ∈ Set.range s then 1 else 0

theorem sample_dpp (W : Matrix I C ℂ) (hW : Wᴴ * W = 1) :
    Determinantal (sample W) hit (W * Wᴴ) := by
  have havoid : Determinantal (sample W) (fun s i => 1 - hit s i) (1 - W * Wᴴ) := by
    intro X _ _ e he
    have hs : (1 - W * Wᴴ).submatrix e e = 1 - (W * Wᴴ).submatrix e e := by
      change (1 : Matrix I I ℂ).submatrix e e - _ = _
      rw [Matrix.submatrix_one _ he]
      rfl
    have hterm (s : C → I) (x : X) :
        1 - hit s (e x) = if e x ∈ Set.range s then 0 else 1 := by
      unfold hit
      split <;> norm_num
    rw [hs, ← miss_total W hW he]
    simp_rw [miss_sample W he, hterm]
  simpa only [sub_sub_cancel] using havoid.compl

end P11