module

public import P11.Moments

@[expose] public section
open Matrix Finset Function
noncomputable section
namespace P11

variable {Ω X : Type} [Fintype Ω] {μ : Ω → ℝ} {z : Ω → X → ℝ} {K : Matrix X X ℂ}

lemma Determinantal.single (h : Determinantal μ z K) (i : X) :
    (↑(∑ o, μ o * z o i) : ℂ) = K i i := by
  have hu := h Unit (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _)
  simpa [Matrix.det_unique] using hu

lemma Determinantal.pair (h : Determinantal μ z K) {i j : X} (hn : i ≠ j) :
    (↑(∑ o, μ o * (z o i * z o j)) : ℂ) = K i i * K j j - K i j * K j i := by
  let f (a : Fin 2) : X := if a=0 then i else j
  have hf : Injective f := by
    intro a b hab
    have nh : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
    rcases nh a with rfl|rfl <;> rcases nh b with rfl|rfl <;>
      simp [f,hn,Ne.symm hn] at hab ⊢
  have hp := h (Fin 2) f hf
  simpa [Matrix.det_fin_two, Fin.prod_univ_two,f] using hp

namespace Four

variable {c : Setting} {g : Ω → Pair}

def contextK (c : Setting) := Four.K.submatrix (context c) (context c)

def witnesses (μ : Ω → ℝ) (g : Ω → Pair) (c : Setting) :=
  Determinantal μ (fun o (i : Point) => bit (g o) i.1 i.2) (contextK c)

lemma witness_single (h : witnesses μ g c) (b i : Bool) :
    ∑ o, μ o * bit (g o) b i = 1/2 := by
  have hh := Determinantal.single h (b,i)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  exact hh.trans (K_self _)

lemma witness_pair (h : witnesses μ g c) {x y : Point} (hn : x ≠ y) :
    ∑ o, μ o * (bit (g o) x.1 x.2 * bit (g o) y.1 y.2) =
      pairDet (context c x) (context c y) := by
  apply Complex.ofReal_injective
  rw [pairDet_K]
  exact Determinantal.pair h hn

theorem moments_of_dpp (h : witnesses μ g c) : Moments μ g c := by
  refine ⟨witness_single h,?_,?_⟩
  · intro b
    have hh := witness_pair h (x := (b,false)) (y := (b,true)) (by simp)
    exact hh.trans (pairDet_same b (if b then c.2 else c.1))
  · intro i j
    exact witness_pair h (x := (false,i)) (y := (true,j)) (by simp)

theorem unique_dpp (hp : ∀ o, 0 ≤ μ o) (hm : ∑ o, μ o = 1)
    (h : witnesses μ g c) : pm μ g = target eta c :=
  (moments_of_dpp h).identify hp hm

def pick4 (s : Point → Bool) : Pair :=
  ((s (false,false),s (false,true)),(s (true,false),s (true,true)))

lemma bit_pick (s : Point → Bool) (i : Point) :
    bit (pick4 s) i.1 i.2 = if s i then 1 else 0 := by
  obtain ⟨x,y⟩ := i
  cases x <;> cases y <;> rfl

lemma context_rays (c : Setting) :
    (cols (cpx rays) (context c))ᴴ * cols (cpx rays) (context c) = 1 := by
  ext i j
  rw [cols_gram, Matrix.one_apply]
  split
  · next h => subst j; exact real_rays.lift.unit _
  · next h => exact real_rays.lift.orth _ _ (context_adj c i j h)

/-- The table is the actual projection sampling law. This proves all its
inclusion probabilities, including empty and higher-order subfamilies. -/
theorem target_dpp (c : Setting) : witnesses (target eta c) id c := by
  let U := cols (cpx rays) (context c)
  let W := Uᴴ * cpx handle
  have hU : Uᴴ * U = 1 := context_rays c
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hW : Wᴴ * W = 1 := by
    unfold W
    exact iso_composite (A := Uᴴ) (by rw [conjTranspose_conjTranspose,hU']) (cpx_handle real_handle)
  let a (s : Bool → Point) (i : Point) := decide (i ∈ Set.range s)
  let f s := pick4 (a s)
  have hw : witnesses (sample W) f c := by
    have he : (fun s (i : Point) => bit (f s) i.1 i.2) = hit := by
      funext s i
      rw [show bit (f s) i.1 i.2 = _ from bit_pick (a s) i]
      simp [a,hit]
    unfold witnesses
    rw [he]
    exact sample_dpp _ hW
  have hp := unique_dpp (sample_nonneg W) (sample_one W hW) hw
  intro B _ _ e he
  rw [← hp, pm_eval (sample W) f (fun z => ∏ x, bit (id z) (e x).1 (e x).2)]
  exact hw B e he

end Four
end P11
