module

public import P11.PadExtension

@[expose] public section

/-! Rank duality for ordinary one-coordinate rounding in fixed dimension. -/
open Matrix Finset Function
noncomputable section
namespace P11

variable {I V W C D Ω : Type} [Fintype I] [Fintype C] [Fintype D]
  {E : V → V → Prop} {F : W → W → Prop} {e : V → W}

lemma Rays.full_clique [DecidableEq C] {U : Matrix I V ℂ}
    (hU : Rays E U) {P : Matrix I C ℂ} (hP : Pᴴ * P = 1)
    {S : Finset V} (hc : Clique E S) (hn : S.card = Fintype.card I) :
    ∑ v ∈ S, captured (Uᴴ * P) v = (Fintype.card C : ℝ) := by
  classical
  let R := restrictCols U S
  have hR : R * Rᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq ((Fintype.card_coe S).trans hn))).mp (hU.on_clique hc)
  have hi : (Rᴴ * P)ᴴ * (Rᴴ * P) = 1 :=
    iso_composite (A:=Rᴴ) (by rw [conjTranspose_conjTranspose,hR]) hP
  rw [← sum_coe_sort S (captured (Uᴴ * P))]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_natCast]
  change ∑ v : S, (captured (Rᴴ * P) v : ℂ) = _
  simp_rw [← kernel_diag]
  change (kernel R P).trace = _
  rw [kernel,trace_mul_comm,hi,trace_one]

variable [Fintype Ω] {μ : Ω → ℝ} {σ : Ω → W → Option D} {p : W → ℝ}

lemma Law.saturated (h : Law F p μ σ)
    {S : Finset W} (hc : Clique F S) (hn : ∑ v ∈ S, p v = (Fintype.card D : ℝ))
    {o : Ω} (ho : 0 < μ o) : ∑ v ∈ S, select (σ o v) = (Fintype.card D : ℝ) := by
  let f i := μ i * (Fintype.card D - ∑ v ∈ S, select (σ i v))
  have hf (i : Ω) : 0 ≤ f i := by
    rcases (h.nonneg i).eq_or_lt with hm|hm
    · simp [f,←hm]
    · exact mul_nonneg hm.le (sub_nonneg.mpr ((h.proper i hm).clique_bound hc))
  have h0 : ∑ i, f i = 0 := by
    simp only [f,mul_sub,sum_sub_distrib, ← sum_mul,h.one,one_mul,mul_sum]
    rw [sum_comm]
    simp only [h.marg,hn,sub_self]
  have he : f o = 0 :=
    le_antisymm ((single_le_sum (f:=f) (fun i _ => hf i) (mem_univ o)).trans_eq h0) (hf o)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ho.ne')).symm

lemma Law.old_bound (h : Law F p μ σ) (he : Injective e)
    (hsize : Fintype.card C + Fintype.card D = Fintype.card I)
    (hc : ∀ X : Finset V, Clique E X →
      ∃ Y : Finset W, Clique F Y ∧ Y.card = Fintype.card I ∧ ∀ x ∈ X, e x ∈ Y)
    (hs : ∀ Y : Finset W, Clique F Y → Y.card = Fintype.card I →
      ∑ v ∈ Y, p v = (Fintype.card D : ℝ))
    {o : Ω} (ho : 0 < μ o) : Obeys C E (fun v => opposite (σ o (e v))) := by
  classical
  intro X hX hx
  obtain ⟨Y,hY,hn,hy⟩ := hc X hX
  have hfull := h.saturated hY (hs Y hY hn) ho
  have hsub : X.image e ⊆ Y := by
    intro y h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hy x hx
  have hh : (X.card : ℝ) ≤ Fintype.card C := calc
    (X.card : ℝ) = ∑ _ ∈ X, (1 : ℝ) := by simp
    _ = ∑ x ∈ X, select (opposite (σ o (e x))) := (sum_congr rfl hx).symm
    _ = ∑ v ∈ X.image e, select (opposite (σ o v)) := by rw [sum_image he.injOn]
    _ ≤ ∑ v ∈ Y, select (opposite (σ o v)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => select_nonneg _)
    _ = _ := by simp [select_opposite,sum_sub_distrib,hfull,hn,←hsize]
  exact_mod_cast hh

variable {𝕜 : Type} [RCLike 𝕜] {ι : 𝕜 →+* ℂ}
  [DecidableEq C] [DecidableEq D]

/-- All ordinary captures of the indicated field, dimension and rank on
all finite perfect graphs allow exact one-coordinate rounding. -/
def ExactIn (ι : 𝕜 →+* ℂ) (I C : Type) [Fintype I] [Fintype C] [DecidableEq C] : Prop :=
  ∀ (V : Type) [Fintype V] (E : V → V → Prop) (U : Matrix I V 𝕜) (P : Matrix I C 𝕜),
    Perfect E → Rays E (U.map ι) → Pᴴ * P = 1 →
    Rounded C E (captured ((U.map ι)ᴴ * (P.map ι)))

theorem ExactIn.other (h : ExactIn ι I D) (hι : RespectsStar ι)
    (hsize : Fintype.card C + Fintype.card D = Fintype.card I) : ExactIn ι I C := by
  classical
  intro V _ E U P hg hU hP
  obtain ⟨Q,hQ⟩ := complete_frame hP hsize
  obtain ⟨W,_,F,T,e,he,ht,hg',hT,hc⟩ := enlarged_exists hι hg hU
  obtain ⟨Ω,_,μ,σ,hs⟩ := h W F T Q hg' hT hQ.right
  have hq := hQ.map hι
  obtain ⟨τ,hl,_⟩ := hg.realize hs.nonneg hs.one (fun _ ho =>
    hs.old_bound he hsize hc (fun _ hy hn => hT.full_clique hq.right hy hn) ho)
  have heq : (fun v => ∑ o, μ o * select (opposite (σ o (e v)))) =
      captured ((U.map ι)ᴴ * (P.map ι)) := by
    funext v
    simp only [select_opposite,mul_sub,mul_one,sum_sub_distrib,hs.one,hs.marg]
    have hw : captured ((T.map ι)ᴴ * (Q.map ι)) (e v) =
        captured ((U.map ι)ᴴ * (Q.map ι)) v := by
      simp [captured,Matrix.mul_apply,ht]
    rw [hw]
    exact sub_eq_of_eq_add (hq.capture_sum hU v).symm
  rw [heq] at hl
  exact ⟨Ω,inferInstance,μ,τ,hl⟩

theorem ordinary_dual (hι : RespectsStar ι)
    (hsize : Fintype.card C + Fintype.card D = Fintype.card I) :
    ExactIn ι I C ↔ ExactIn ι I D :=
  ⟨fun h => h.other hι ((Nat.add_comm _ _).trans hsize), fun h => h.other hι hsize⟩

theorem real_dual (hsize : Fintype.card C + Fintype.card D = Fintype.card I) :
    ExactIn Complex.ofRealHom I C ↔ ExactIn Complex.ofRealHom I D :=
  ordinary_dual real_star hsize

theorem complex_dual (hsize : Fintype.card C + Fintype.card D = Fintype.card I) :
    ExactIn (RingHom.id ℂ) I C ↔ ExactIn (RingHom.id ℂ) I D :=
  ordinary_dual complex_star hsize

end P11