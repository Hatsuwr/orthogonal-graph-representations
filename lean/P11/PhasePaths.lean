module

public import P11.PhaseInequality

@[expose] public section

/-! General ordered binary orthogonal measurements. Histories may have
signed or complex interference. Only the entire family is summed. -/
noncomputable section
open Matrix
namespace P11.Phase
variable {V I T : Type} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type) := Matrix I I ℂ

structure Split (A : Bool → Mat I) : Prop where
  add : A false + A true = 1
  orth : ∀ b c : Bool, b ≠ c → (A b)ᴴ * A c = 0

lemma Split.orth_ip {A : Bool → Mat I} (h : Split A)
    (x y : Vec I) {b c : Bool} (hbc : b ≠ c) :
    ip (A b *ᵥ x) (A c *ᵥ y) = 0 := by
  rw [ip,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h.orth _ _ hbc]
  simp

lemma Split.same_ip {A : Bool → Mat I} (h : Split A) (x y : Vec I) :
    ip (A false *ᵥ x) (A false *ᵥ y) + ip (A true *ᵥ x) (A true *ᵥ y) = ip x y := by
  have he : ∀ z, A false *ᵥ z + A true *ᵥ z = z :=
    fun z => by rw [← add_mulVec,h.add,one_mulVec]
  have ha := congrArg₂ ip (he x) (he y)
  rw [ip_add_l,ip_add_r,ip_add_r,h.orth_ip x y (by decide : false ≠ true),
    h.orth_ip x y (by decide : true ≠ false),zero_add,add_zero] at ha
  exact ha

abbrev Word (V : Type) := List (V × Bool)

def histories : List V → List (Word V)
  | [] => [[]]
  | i::s => ((histories s).map ((i,false) :: ·)) ++ ((histories s).map ((i,true) :: ·))

def score (w : V → ℝ) (l : Word V) :=
  accum l (fun z => if z.2 then w z.1 else 0)
def productM (G : V → Bool → Mat I) (l : Word V) :=
  (l.map (fun z => G z.1 z.2)).prod
def vec (G : V → Bool → Mat I) (h : Vec I) (l : Word V) := productM G l *ᵥ h

lemma history_cons {M : Type} [AddCommMonoid M] (i : V) (s : List V) (f : Word V → M) :
    accum (histories (i::s)) f = accum (histories s) (fun l => f ((i,false)::l)+f ((i,true)::l)) := by
  rw [histories,accum_append,accum_map,accum_map,accum_add]

@[simp] lemma score_f (w : V → ℝ) (i : V) (l : Word V) :
    score w ((i,false)::l) = score w l := by simp [score]
@[simp] lemma score_t (w : V → ℝ) (i : V) (l : Word V) :
    score w ((i,true)::l) = w i + score w l := by simp [score]
@[simp] lemma vec_cons (G : V → Bool → Mat I) (h : Vec I) (i : V) (b : Bool) (l : Word V) :
    vec G h ((i,b)::l) = G i b *ᵥ vec G h l := by
  simp [vec,productM,mulVec_mulVec]

@[simp] lemma vec_nil (G : V → Bool → Mat I) (h : Vec I) : vec G h [] = h := by
  simp [vec,productM]

variable {G : V → Bool → Mat I}

lemma histories_fst (s : List V) (l : Word V) (hl : l ∈ histories s) :
    l.map Prod.fst = s := by
  induction s generalizing l with
  | nil => simp [histories] at hl; simp [hl]
  | cons i s ih =>
    rw [histories,List.mem_append] at hl
    rcases hl with h|h <;> obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h <;>
      simp [ih _ ht]

theorem vec_total (hG : ∀ i, Split (G i)) (s : List V) (h : Vec I) :
    accum (histories s) (vec G h) = h := by
  induction s with
  | nil => simp [histories]
  | cons i s ih =>
    rw [history_cons]
    have he (l : Word V) : G i false *ᵥ vec G h l + G i true *ᵥ vec G h l = vec G h l := by
      rw [← add_mulVec,(hG i).add,one_mulVec]
    simpa only [vec_cons,he] using ih

/-- Orthogonality cancels the whole contribution of all unequal score pairs
at each lag. This holds for an arbitrary test of the real score lag. -/
theorem autocorrelation (hG : ∀ i, Split (G i)) (s : List V) (h : Vec I)
    (w : V → ℝ) (φ : ℝ → ℝ) :
    twiceSum (histories s) (fun u v => φ (score w u - score w v) * ip (vec G h u) (vec G h v)) =
      φ 0 * energy h := by
  induction s with
  | nil => simp [histories,twiceSum,ip_self]
  | cons i s ih =>
    refine Eq.trans ?_ ih
    unfold twiceSum
    rw [history_cons]
    apply accum_congr
    intro u _
    rw [history_cons,history_cons,← accum_add]
    apply accum_congr
    intro v _
    simp only [score_f,score_t,vec_cons,add_sub_add_left_eq_sub,
      (hG i).orth_ip (vec G h u) (vec G h v) (by decide : true ≠ false),
      (hG i).orth_ip (vec G h u) (vec G h v) (by decide : false ≠ true),mul_zero,
      add_zero,zero_add,← mul_add,(hG i).same_ip]

omit [DecidableEq I] in
lemma mulvec_accum (A : Mat I) (s : List T) (f : T → Vec I) :
    A *ᵥ accum s f = accum s (fun t => A *ᵥ f t) := by
  induction s <;> simp_all [mulVec_add]

theorem moment (hG : ∀ i, Split (G i)) (s : List V) (h : Vec I) (w : V → ℝ) :
    accum (histories s) (fun u => score w u * ip (vec G h u) h) =
      accum s (fun i => w i * ip (G i true *ᵥ h) h) := by
  induction s with
  | nil => simp [histories,score]
  | cons i s ih =>
    rw [history_cons,accum_cons,← ih]
    have he : G i true *ᵥ h = accum (histories s) (fun l => G i true *ᵥ vec G h l) := by
      rw [← mulvec_accum,vec_total hG]
    conv => rhs; lhs; rhs; lhs; rw [he]
    rw [ip_accum_l,← accum_mul,← accum_add]
    apply accum_congr
    intro l _
    have hf : ip (G i false *ᵥ vec G h l) h + ip (G i true *ᵥ vec G h l) h = ip (vec G h l) h := by
      rw [← ip_add_l,← add_mulVec,(hG i).add,one_mulVec]
    rw [score_f,score_t,vec_cons,vec_cons,← hf]
    ring

theorem supported_bound (hG : ∀ i, Split (G i)) (s : List V) (h : Vec I) (w : V → ℝ)
    (M : ℝ) (hM : ∀ l ∈ histories s, vec G h l ≠ 0 → score w l ≤ M) :
    accum s (fun i => w i * ip (G i true *ᵥ h) h) ≤ M * energy h := by
  have ha := autocorrelation hG s h w (fun x => |x|)
  rw [abs_zero,zero_mul] at ha
  have hb := bound_by_support _ _ _ M ha hM
  rwa [vec_total hG,moment hG] at hb

#print axioms autocorrelation
#print axioms supported_bound
end P11.Phase
