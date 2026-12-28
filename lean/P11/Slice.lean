module

public import P11.MarginalRound
public import P11.HouseBox

@[expose] public section

/-!
A crossing argument for any family containing every vertex of one
hypersimplex. The two-family consequence requires no exchange axiom or
closure under taking subsets. It is valid for every pair of color budgets
whose sum is at least the number of vertices.
-/
noncomputable section
open Finset
namespace P11.Slice
open House
variable {V : Type} [Fintype V] [DecidableEq V]

def hull (F : Finset V → Prop) : Set (V → ℝ) :=
  convexHull ℝ {p | ∃ S, F S ∧ binary S = p}

def cube (V : Type) : Set (V → ℝ) := {p | ∀ x, 0 ≤ p x ∧ p x ≤ 1}

omit [Fintype V] [DecidableEq V] in
theorem cube_convex : Convex ℝ (cube V) := by
  intro p hp q hq a b ha hb hab i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hp i).1) (mul_nonneg hb (hq i).1),
    (add_le_add (mul_le_mul_of_nonneg_left (hp i).2 ha)
      (mul_le_mul_of_nonneg_left (hq i).2 hb)).trans_eq (by simpa using hab)⟩

omit [Fintype V] in
theorem binary_mem_cube (S : Finset V) : binary S ∈ cube V := by
  intro x; unfold binary; split <;> simp

omit [Fintype V] in
theorem hull_cube (F : Finset V → Prop) : hull F ⊆ cube V := by
  apply convexHull_min _ cube_convex
  rintro p ⟨S,_,rfl⟩
  exact binary_mem_cube S

omit [Fintype V] in
theorem binary_mem {F : Finset V → Prop} {S : Finset V} (h : F S) : binary S ∈ hull F :=
  subset_convexHull ℝ _ ⟨S,h,rfl⟩

omit [DecidableEq V] in
lemma sum_mix (p q : V → ℝ) (a b : ℝ) :
    (∑ i, (a • p + b • q) i) = a * (∑ i, p i) + b * (∑ i, q i) := by
  simp [sum_add_distrib,mul_sum]

omit [DecidableEq V] in
lemma cross {D : Set (V → ℝ)} {k : ℝ} (hc : Convex ℝ D)
    (hh : ∀ p ∈ cube V, (∑ i, p i) = k → p ∈ D)
    {p q : V → ℝ} (hp : p ∈ cube V) (hq : q ∈ cube V)
    (hp' : p ∈ D) (hu : k < ∑ i, p i) (hv : (∑ i, q i) < k)
    {a b : ℝ} (hb : 0 ≤ b) (hab : a+b = 1)
    (hs : k ≤ ∑ i, (a • p + b • q) i) : a • p + b • q ∈ D := by
  let u := ∑ i, p i
  let v := ∑ i, q i
  change k < u at hu
  change v < k at hv
  rw [sum_mix] at hs
  change k ≤ a*u+b*v at hs
  let r := (u-k)/(u-v)
  have hd : 0 < u-v := by linarith
  have hr : 0 < r := div_pos (sub_pos.mpr hu) hd
  have he : r*(u-v)=u-k := div_mul_cancel₀ _ hd.ne'
  have hr1 : r ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hbr : b ≤ r := (le_div_iff₀ hd).mpr (by nlinarith [congrArg (fun z => z*u) hab])
  let z := (1-r) • p + r • q
  have hz : z ∈ D := by
    apply hh z (cube_convex hp hq (sub_nonneg.mpr hr1) hr.le (by ring))
    rw [sum_mix]
    change (1-r)*u + r*v = k
    nlinarith
  have hx : a • p + b • q = (1-b/r) • p + (b/r) • z := by
    unfold z
    rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hr.ne',← add_assoc,← add_smul,
      mul_sub,mul_one,div_mul_cancel₀ _ hr.ne']
    rw [show 1-b/r+(b/r-b) = a by linarith]
  rw [hx]
  exact hc hp' hz (sub_nonneg.mpr ((div_le_one hr).mpr hbr)) (div_nonneg hb hr.le) (by ring)

omit [DecidableEq V] in
theorem cut_convex {D : Set (V → ℝ)} {k : ℝ} (hc : Convex ℝ D)
    (hh : ∀ p ∈ cube V, (∑ i, p i) = k → p ∈ D) :
    Convex ℝ {p | p ∈ cube V ∧ (k ≤ ∑ i, p i → p ∈ D)} := by
  rintro p ⟨hp,hu⟩ q ⟨hq,hv⟩ a b ha hb hab
  refine ⟨cube_convex hp hq ha hb hab,?_⟩
  intro hs
  rcases eq_or_lt_of_le hs with he|hgt
  · exact hh _ (cube_convex hp hq ha hb hab) he.symm
  rw [sum_mix] at hgt
  by_cases h₁ : k < ∑ i, p i
  · by_cases h₂ : k ≤ ∑ i, q i
    · exact hc (hu h₁.le) (hv h₂) ha hb hab
    exact cross hc hh hp hq (hu h₁.le) h₁ (lt_of_not_ge h₂) hb hab hs
  by_cases h₂ : k < ∑ i, q i
  · by_cases h₃ : k ≤ ∑ i, p i
    · exact hc (hu h₃) (hv h₂.le) ha hb hab
    rw [add_comm] at hs ⊢
    exact cross hc hh hq hp (hv h₂.le) h₂ (lt_of_not_ge h₃) ha (add_comm _ _ |>.trans hab) hs
  exact (not_le_of_gt hgt ((add_le_add (mul_le_mul_of_nonneg_left (le_of_not_gt h₁) ha)
    (mul_le_mul_of_nonneg_left (le_of_not_gt h₂) hb)).trans_eq
      (by rw [← add_mul,hab,one_mul]))).elim

theorem truncation {F : Finset V → Prop} {k : ℕ}
    (hF : ∀ S : Finset V, S.card = k → F S)
    {p : V → ℝ} (hp : p ∈ hull F) (hs : (k:ℝ) ≤ ∑ i, p i) :
    p ∈ hull (fun S => F S ∧ k ≤ S.card) := by
  let D := hull (fun S => F S ∧ k ≤ S.card)
  have hD : Convex ℝ D := convex_convexHull _ _
  have hh (q : V → ℝ) (hq : q ∈ cube V) (he : (∑ i, q i) = k) : q ∈ D :=
    Transport.hypersimplex hq he D hD (fun S h => binary_mem ⟨hF S h,h.ge⟩)
  have hl : hull F ⊆ {q | q ∈ cube V ∧ ((k:ℝ) ≤ ∑ i, q i → q ∈ D)} := by
    apply convexHull_min _ (cut_convex hD hh)
    rintro q ⟨S,hS,rfl⟩
    refine ⟨binary_mem_cube S,?_⟩
    intro he
    rw [Transport.binary_sum] at he
    exact binary_mem ⟨hS,Nat.cast_le.mp he⟩
  exact (hl hp).2 hs


omit [Fintype V] [DecidableEq V] in
lemma compl_convex {D : Set (V → ℝ)} (hc : Convex ℝ D) :
    Convex ℝ {p : V → ℝ | 1 - p ∈ D} := by
  intro p hp q hq a b ha hb hab
  change 1 - (a • p + b • q) ∈ D
  have he : 1 - (a • p + b • q) = a • (1-p) + b • (1-q) := by
    funext v
    simp only [Pi.sub_apply,Pi.one_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith
  rw [he]
  exact hc hp hq ha hb hab

lemma binary_compl (S : Finset V) : 1 - binary S = binary Sᶜ := by
  funext i
  by_cases h : i ∈ S <;> simp [binary,h]

omit [Fintype V] in
lemma imply_hull {F G : Finset V → Prop} (h : ∀ S, F S → G S) : hull F ⊆ hull G := by
  apply convexHull_min _ (convex_convexHull _ _)
  rintro p ⟨S,hS,rfl⟩
  exact binary_mem (h _ hS)

lemma complement_mem {F G : Finset V → Prop} (h : ∀ S, F S → G Sᶜ)
    {p} (hp : p ∈ hull F) : 1-p ∈ hull G := by
  have hs : hull F ⊆ {x : V → ℝ | 1-x ∈ hull G} := by
    apply convexHull_min _ (compl_convex (convex_convexHull _ _))
    rintro q ⟨S,hS,rfl⟩
    change 1 - binary S ∈ hull G
    rw [binary_compl]
    exact binary_mem (h _ hS)
  exact hs hp

/-- The two-sided family is exact when the guaranteed cardinality levels
reach one another. No perfection or downward-closure hypothesis. -/
theorem two_sided {F G : Finset V → Prop} {k l : ℕ}
    (hk : Fintype.card V ≤ k + l)
    (hF : ∀ S : Finset V, S.card ≤ k → F S)
    (hG : ∀ S : Finset V, S.card ≤ l → G S) :
    hull (fun S => F S ∧ G Sᶜ) = {p | p ∈ hull F ∧ 1-p ∈ hull G} := by
  ext p
  constructor
  · intro hp
    exact ⟨imply_hull (fun S h => h.1) hp,complement_mem (fun S h => h.2) hp⟩
  rintro ⟨hp,hq⟩
  let t := Fintype.card V - l
  have ht : t ≤ k := by unfold t; omega
  by_cases h : (t:ℝ) ≤ ∑ i, p i
  · have hs := truncation (k:=t) (F:=F) (fun S he => hF S (he.le.trans ht)) hp h
    apply imply_hull (F:=fun S => F S ∧ t ≤ S.card) _ hs
    intro S hS
    refine ⟨hS.1,hG Sᶜ ?_⟩
    rw [card_compl]
    unfold t at hS
    omega
  · have h' : (l:ℝ) ≤ ∑ i, (1-p : V → ℝ) i := by
      have h₀ := sum_nonneg (s:=univ) (f:=p) (fun i _ => (hull_cube _ hp i).1)
      have hl : l ≤ Fintype.card V := by
        by_contra hh
        rw [show t = 0 by unfold t; omega,Nat.cast_zero] at h
        contradiction
      rw [show t = Fintype.card V-l from rfl,Nat.cast_sub hl] at h
      simp only [Pi.sub_apply,Pi.one_apply,sum_sub_distrib,sum_const,card_univ,
        nsmul_eq_mul,mul_one]
      linarith
    have hs := truncation (k:=l) (F:=G) (fun S he => hG S he.le) hq h'
    have he : 1 - (1-p) ∈ hull (fun S => F S ∧ G Sᶜ) := by
      apply complement_mem (F:=fun S => G S ∧ l ≤ S.card) _ hs
      intro S hS
      refine ⟨hF Sᶜ ?_,by simpa using hS.1⟩
      rw [card_compl]
      omega
    rwa [sub_sub_cancel] at he

#print axioms truncation
#print axioms two_sided
end P11.Slice
