module

public import P11.Anchor

@[expose] public section

/-!
# Isometric extension of finite Gram data by complex Householder transforms

The original ambient space and the row dimension of a factor can differ.
An explicit extension uses their orthogonal sum. No nonsingularity is needed.
-/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace P11
variable {V I J C : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype C] [DecidableEq C]

lemma align_one (x y : Matrix I Unit ℂ) (h : xᴴ * x = yᴴ * y) :
    ∃ H : Matrix I I ℂ, Hᴴ * H = 1 ∧ H * x = y ∧
      ∀ z : Matrix I Unit ℂ, xᴴ * z = yᴴ * z → H * z = z := by
  by_cases he : x = y
  · exact ⟨1,by simp,by simp [he],fun _ _ => by simp⟩
  let w := x - y
  let s := wᴴ * x
  have hsum : wᴴ * w = s + sᴴ := by
    unfold s w
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_sub,
      Matrix.sub_mul,Matrix.mul_sub,h]
    abel
  have hn : s () () ≠ 0 := by
    intro h0
    have hz : s = 0 := by ext i j; exact h0
    rw [hz,conjTranspose_zero,zero_add] at hsum
    exact he (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hsum))
  let t : Matrix Unit Unit ℂ := Matrix.of fun _ _ => (s () ())⁻¹
  have ht : t * s = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Fintype.sum_unique]
    exact inv_mul_cancel₀ hn
  have ht' : s * t = 1 := mul_eq_one_comm.mp ht
  have hh : tᴴ * (wᴴ * w) * t = tᴴ + t := by
    have eq : tᴴ * sᴴ = 1 := by rw [←conjTranspose_mul,ht',conjTranspose_one]
    rw [hsum,Matrix.mul_add,Matrix.add_mul,eq,Matrix.one_mul,
      Matrix.mul_assoc,ht',Matrix.mul_one]
  let B := w * t * wᴴ
  have hB : Bᴴ * B = Bᴴ + B := by
    have hmt : Bᴴ = w * tᴴ * wᴴ := by simp [B,Matrix.mul_assoc]
    rw [hmt]
    calc
      _ = w * (tᴴ * (wᴴ * w) * t) * wᴴ := by simp only [B, Matrix.mul_assoc]
      _ = _ := by rw [hh,Matrix.mul_add,Matrix.add_mul]
  refine ⟨1-B,?_,?_,?_⟩
  · rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hB]
    abel
  · have hx : B * x = w := by
      rw [show B = w * t * wᴴ from rfl,Matrix.mul_assoc,Matrix.mul_assoc,ht,Matrix.mul_one]
    rw [Matrix.sub_mul,Matrix.one_mul,hx]
    unfold w
    abel
  · intro z hz
    have hz' : wᴴ * z = 0 := by rw [show w = x-y from rfl,conjTranspose_sub,
      Matrix.sub_mul,hz,sub_self]
    rw [Matrix.sub_mul,Matrix.one_mul,show B = w * t * wᴴ from rfl,
      Matrix.mul_assoc,hz',Matrix.mul_zero,sub_zero]

def oneColumn (U : Matrix I V ℂ) (x : V) := cols U (fun _ : Unit => x)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma oneColumn_mul (A : Matrix J I ℂ) (U : Matrix I V ℂ) (v : V) :
    oneColumn (A * U) v = A * oneColumn U v := rfl

omit [DecidableEq I] [DecidableEq J] in
lemma oneColumn_eq {A : Matrix I V ℂ} {B : Matrix J V ℂ} (h : Aᴴ * A = Bᴴ * B) (u v : V) :
    (oneColumn A u)ᴴ * oneColumn A v = (oneColumn B u)ᴴ * oneColumn B v :=
  congrArg (fun M : Matrix V V ℂ => cols (M.submatrix (fun _ : Unit => u) id) (fun _ : Unit => v)) h

variable {U : Matrix I V ℂ} {W : Matrix J V ℂ}

theorem align_on {A : Matrix J I ℂ} (hA : Aᴴ * A = 1) (h : Uᴴ * U = Wᴴ * W)
    (S : Finset V) : ∃ B : Matrix J I ℂ, Bᴴ * B = 1 ∧
      ∀ v ∈ S, oneColumn (B * U) v = oneColumn W v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨A,hA,by simp⟩
  | @insert v S _ ih =>
    obtain ⟨B,hB,hs⟩ := ih
    have hgram : (B * U)ᴴ * (B * U) = Wᴴ * W := by
      rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,
        hB,Matrix.mul_one,h]
    obtain ⟨H,hH,hv,hfix⟩ := align_one _ _ (oneColumn_eq hgram v v)
    refine ⟨H * B,iso_composite hH hB,?_⟩
    intro x hx
    rw [Matrix.mul_assoc,oneColumn_mul H]
    rcases mem_insert.mp hx with rfl | hx
    · exact hv
    · have hi := oneColumn_eq hgram v x
      rw [hs _ hx] at hi
      rw [hs _ hx]
      exact hfix _ hi

theorem isometry_of_equal_gram [Fintype V] (h : Uᴴ * U = Wᴴ * W) :
    ∃ A : Matrix (J ⊕ I) I ℂ, Aᴴ * A = 1 ∧ A * U = Matrix.fromRows W 0 := by
  let A : Matrix (J ⊕ I) I ℂ := Matrix.fromRows 0 1
  let R : Matrix (J ⊕ I) V ℂ := Matrix.fromRows W 0
  have ha : Aᴴ * A = 1 := by
    have he : Aᴴ = Matrix.fromCols 0 1 := by
      ext i j
      cases j <;> simp [A,Matrix.one_apply,eq_comm]
    rw [he,show A = Matrix.fromRows 0 1 from rfl,fromCols_mul_fromRows]
    simp
  have hr : Uᴴ * U = Rᴴ * R := by
    have he : Rᴴ = Matrix.fromCols Wᴴ 0 := by
      ext i j
      cases j <;> simp [R]
    rw [he,show R = Matrix.fromRows W 0 from rfl,fromCols_mul_fromRows,h]
    simp
  obtain ⟨B,hB,ht⟩ := align_on ha hr univ
  refine ⟨B,hB,?_⟩
  ext i v
  exact congrArg (fun M : Matrix (J ⊕ I) Unit ℂ => M i ()) (ht v (mem_univ _))

variable {P : Matrix I C ℂ} {E : V → V → Prop}

omit [Fintype C] [DecidableEq C] [DecidableEq J] in
lemma preserve_handle {A : Matrix J I ℂ} (hA : Aᴴ * A = 1) (U : Matrix I V ℂ)
    (P : Matrix I C ℂ) : (A * U)ᴴ * (A * P) = Uᴴ * P := by
  rw [conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,hA,Matrix.mul_one]

omit [DecidableEq J] in
lemma Rays.transport {A : Matrix J I ℂ} (h : Rays E U) (hA : Aᴴ * A = 1) :
    Rays E (A * U) := by
  have he := preserve_handle hA U U
  exact ⟨fun v => by rw [he,h.unit],fun v w hv => by rw [he,h.orth _ _ hv]⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Clusters.pad_zero [DecidableEq V] {S : Finset V} {B : Finset (Finset V)}
    (h : Clusters E W S B) : Clusters E (Matrix.fromRows W (0 : Matrix I V ℂ)) S B := by
  induction h with
  | empty => constructor
  | bag _ ht hd ha ih =>
    apply ih.bag ht hd
    intro v hv w hw he i
    cases i with
    | inl j => exact ha _ hv _ hw he j
    | inr j => exact fun _ => rfl

variable [Fintype V]

omit [DecidableEq I] [DecidableEq J] in
theorem factor_clusters [DecidableEq V] {B : Finset (Finset V)}
    (hU : Rays E U) (hP : Pᴴ * P = 1) (h : Uᴴ * U = Wᴴ * W)
    (hb : Clusters E W univ B) : Rounded C E (captured (Uᴴ * P)) := by
  classical
  obtain ⟨A,hA,he⟩ := isometry_of_equal_gram h
  have hb' : Clusters E (A * U) univ B := by rw [he]; exact hb.pad_zero
  rw [←preserve_handle hA U P]
  exact hb'.rounded (hU.transport hA) (iso_composite hA hP)

omit [DecidableEq I] [DecidableEq J] in
theorem independent_factor (hU : Rays E U) (hP : Pᴴ * P = 1)
    (h : Uᴴ * U = Wᴴ * W) (hi : IndependentRows E W) :
    Rounded C E (captured (Uᴴ * P)) := by
  classical
  obtain ⟨B,hb⟩ := hi.singletons univ
  exact factor_clusters hU hP h hb

omit [DecidableEq I] [DecidableEq J] in
theorem independent_columns {B : Matrix V J ℂ} (hU : Rays E U) (hP : Pᴴ * P = 1)
    (h : Uᴴ * U = B * Bᴴ) (hi : ∀ v w, E v w → ∀ j, B v j ≠ 0 → B w j = 0) :
    Rounded C E (captured (Uᴴ * P)) := by
  apply independent_factor hU hP (W:=Bᴴ) (by simpa using h)
  intro v w hv j
  simpa using hi _ _ hv j

end P11