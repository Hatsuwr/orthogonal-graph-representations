module

public import P11.WedgeWord
public import P11.PhasePaths

@[expose] public section

/-! Pushing unused ray factors past a residual clique word.
The binary alternatives at discarded positions need only the identity
and the one-ray reflection. No positivity for operator products is assumed. -/
noncomputable section
open Matrix
namespace P11.Phase
open Wedge
variable {I C V : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
abbrev Ray (I : Type) := Matrix I Unit ℂ
abbrev RWord (I : Type) := List (Ray I × Bool)

def outcome (C : Type) [Fintype C] [DecidableEq C] (x : V → Ray I)
    (i : V) (b : Bool) := gate C (x i) b

lemma outcome_split {x : V → Ray I} (hu : ∀ v, (x v)ᴴ * x v = 1) (i : V) :
    Split (outcome C x i) := by
  refine ⟨gate_add _,?_⟩
  intro b c hbc
  unfold outcome
  exact gate_orth (hu i) hbc

def move (A : Mat I) (l : RWord I) : RWord I :=
  l.map (fun z => (A*z.1,z.2))

lemma move_word {A : Mat I} (hA : Aᴴ * A = 1) (l : RWord I) :
    word C (move A l) * lift C A = lift C A * word C l := by
  induction l with
  | nil => simp [word,move]
  | cons z l ih =>
    change gate C (A*z.1) z.2 * word C (move A l) * lift C A =
      lift C A * (gate C z.1 z.2 * word C l)
    rw [Matrix.mul_assoc,ih,← Matrix.mul_assoc,gate_lift hA,Matrix.mul_assoc]

lemma move_nonzero {A : Mat I} (hA : Aᴴ * A = 1) {l : RWord I} {B : Mat (C → I)}
    (h : B * lift C A * word C l * anti C I ≠ 0) :
    B * word C (move A l) * anti C I ≠ 0 := by
  intro he
  apply h
  rw [Matrix.mul_assoc B (lift C A),← move_word hA,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (lift C A),lift_anti,← anti_lift,← Matrix.mul_assoc,he,Matrix.zero_mul]

lemma mul_gate_zero (B D : Mat (C → I)) (x : Ray I) (b : Bool)
    (h₀ : B * D = 0) (h₁ : B * lift C (reflect x) * D = 0) :
    B * gate C x b * D = 0 := by
  have hy : B * yes C x * D = 0 := by
    rw [yes,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      h₀,h₁,sub_zero,smul_zero]
  cases b with
  | true => exact hy
  | false => simp only [gate,Bool.false_eq_true,ite_false,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,h₀,hy,sub_zero]

lemma reflection_option (B D : Mat (C → I)) (x : Ray I) (b : Bool)
    (h : B * gate C x b * D ≠ 0) :
    B * D ≠ 0 ∨ B * lift C (reflect x) * D ≠ 0 := by
  by_contra! hn
  exact h (mul_gate_zero B D x b hn.1 hn.2)

lemma reflect_isometry {x : Ray I} (hx : xᴴ * x = 1) :
    (reflect x)ᴴ * reflect x = 1 := by
  rw [reflect_adj,reflect_sq hx]

lemma fixed_vec {x y : Ray I} (h : xᴴ * y = 0) : reflect x * y = y := by
  rw [reflect,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_zero,
    sub_zero,sub_zero]

lemma fixed_covec {x y : Ray I} (h : yᴴ * x = 0) : yᴴ * reflect x = yᴴ := by
  rw [reflect,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,Matrix.zero_mul,
    sub_zero,sub_zero]

structure ClearWord (l : RWord I) : Prop where
  pair : l.Pairwise (fun (a b : Ray I × Bool) => a.1ᴴ * b.1 = (0 : Matrix Unit Unit ℂ))
  unit : ∀ z ∈ l, z.1ᴴ * z.1 = 1

lemma ClearWord.move {l : RWord I} (hl : ClearWord l) {A : Mat I} (ha : Aᴴ * A = 1) :
    ClearWord (move A l) := by
  constructor
  · rw [Phase.move,List.pairwise_map]
    refine hl.pair.imp ?_
    intro x y h
    change (A*x.1)ᴴ * (A*y.1) = 0
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,h]
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    change (A*t.1)ᴴ * (A*t.1) = 1
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,hl.unit t ht]

omit [DecidableEq I] in
lemma move_bits (l : RWord I) (A : Mat I) :
    (move A l).map Prod.snd = l.map Prod.snd := by
  simp [move,Function.comp_def]

structure OrderData (E R : V → V → Prop) (x : V → Ray I) : Prop where
  unit : ∀ i, (x i)ᴴ * x i = 1
  edge : ∀ i j, E i j → (x i)ᴴ * x j = 0
  trans : ∀ i j k, R i j → R j k → R i k
  sep : ∀ i j, R i j → ¬ E i j

def Guards (E R : V → V → Prop) (x : V → Ray I) (K : Set V)
    (s : Word V) (l : RWord I) : Prop :=
  ∀ i, (∀ z ∈ s, E i z.1 ∨ R i z.1) → (∀ z ∈ s, z.1 ∈ K → E i z.1) →
    ∀ z ∈ l, (x i)ᴴ * z.1 = 0

variable {x : V → Ray I} {E R : V → V → Prop} {K : Set V} {s : Word V} {l : RWord I}

omit [DecidableEq I] in
lemma Guards.skip {v : V} {b : Bool} (hs : Guards E R x K s l) :
    Guards E R x K ((v,b)::s) l := by
  intro i h₁ h₂
  exact hs i (fun z hz => h₁ z (List.mem_cons_of_mem _ hz))
    (fun z hz => h₂ z (List.mem_cons_of_mem _ hz))

/-- The only path step. If earlier i connects to v in the forward relation
and a later retained ray must be orthogonal to i, transitivity forces v to be
orthogonal to it too. Thus reflecting past v preserves the required zeros. -/
lemma Guards.turn {v : V} {b : Bool} (hs : Guards E R x K s l) (ho : OrderData E R x)
    (hv : ∀ z ∈ s, E v z.1 ∨ R v z.1) :
    Guards E R x K ((v,b)::s) (move (reflect (x v)) l) := by
  intro i h₁ h₂ z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  change (x i)ᴴ * (reflect (x v) * t.1) = 0
  have he := hs.skip i h₁ h₂ t ht
  rcases h₁ (v,b) (by simp) with h | h
  · rw [← Matrix.mul_assoc,fixed_covec (ho.edge i v h),he]
  · have h₂' (u) (hu : u ∈ s) (hk : u.1 ∈ K) : E v u.1 := by
      rcases hv u hu with hu' | hu'
      · exact hu'
      · exact (ho.sep i u.1 (ho.trans i v u.1 h hu')
          (h₂ u (List.mem_cons_of_mem _ hu) hk)).elim
    rw [fixed_vec (hs v hv h₂' t ht),he]

end P11.Phase
