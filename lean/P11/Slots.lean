module

public import P11.Compact

@[expose] public section

/-!
# Rounding integer intervals by one periodic offset

A point in a block of n consecutive slots obtains the block index as its
color. A vertex may own any set of slots with no repeated residue modulo n.
Adjacent vertices need only have disjoint slot sets.
-/
open Finset Function
noncomputable section
namespace P11

variable {V C : Type} [Fintype C] {E : V → V → Prop} {n : ℕ}

lemma periodic_mod {a b : ℕ}
    (ha : a < b + n) (hb : b < a + n) (he : a % n = b % n) : a = b := by
  have h₁ := Nat.mod_add_div a n
  have h₂ := Nat.mod_add_div b n
  rcases lt_trichotomy (a/n) (b/n) with h|h|h
  · have hh := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at hh
    omega
  · rw [h] at h₁
    omega
  · have hh := Nat.mul_le_mul_left n h
    rw [Nat.mul_succ] at hh
    omega

theorem slots_round (hn : 0 < n) {m : V → ℕ}
    (s : ∀ v, Fin (m v) → ℕ)
    (hs : ∀ v i, s v i < n * Fintype.card C)
    (hi : ∀ v, Injective (fun i => s v i % n))
    (hd : ∀ v w, E v w → ∀ i j, s v i ≠ s w j) :
    Rounded C E (fun v => (m v : ℝ) / n) := by
  classical
  let time (v : V) (i : Fin (m v)) : Fin n := ⟨s v i % n,Nat.mod_lt _ hn⟩
  let block (v : V) (i : Fin (m v)) : Fin (Fintype.card C) :=
    ⟨s v i / n,(Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm];apply hs)⟩
  let T v := univ.image (time v)
  have tm (v : V) : Injective (time v) :=
    fun _ _ h => hi v (congrArg Fin.val h)
  have rep (v : V) (a : Fin n) (ha : a ∈ T v) : ∃ i, time v i = a := by
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    exact ⟨i,he⟩
  let τ (a : Fin n) (v : V) := if ha : a ∈ T v then
    some ((Fintype.equivFin C).symm (block v (rep v a ha).choose)) else none
  let μ (_ : Fin n) := (n:ℝ)⁻¹
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine ⟨Fin n,inferInstance,μ,τ,?_,?_,?_,?_⟩
  · intro i; unfold μ; positivity
  · simp [μ,hn']
  · intro a _ v w he c hv hw
    unfold τ at hv hw
    split at hv <;> try contradiction
    split at hw <;> try contradiction
    rename_i hx hy
    let i := (rep v a hx).choose
    let j := (rep w a hy).choose
    have hm : s v i % n = s w j % n :=
      congrArg Fin.val ((rep v a hx).choose_spec.trans (rep w a hy).choose_spec.symm)
    have hb : s v i / n = s w j / n := congrArg Fin.val
      ((Fintype.equivFin C).symm.injective (Option.some.inj (hv.trans hw.symm)))
    apply hd _ _ he i j
    have h1 := Nat.mod_add_div (s v i) n
    rw [hm,hb,Nat.mod_add_div] at h1
    exact h1.symm
  · intro v
    have hu (a : Fin n) : select (τ a v) = if a ∈ T v then (1:ℝ) else 0 := by
      by_cases h : a ∈ T v <;> simp [τ,h,select]
    simp only [hu,μ,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter]
    simp [T,card_image_of_injective _ (tm v),div_eq_mul_inv,mul_comm]

theorem intervals_round (hn : 0 < n) {m : V → ℕ} (a : V → ℕ)
    (hs : ∀ v, a v + m v ≤ n * Fintype.card C)
    (hm : ∀ v, m v ≤ n)
    (hd : ∀ v w, E v w → a v + m v ≤ a w ∨ a w + m w ≤ a v) :
    Rounded C E (fun v => (m v : ℝ) / n) := by
  apply slots_round hn (fun v i => a v + i.val)
  · intro v i
    exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (hs v)
  · intro v i j he
    have h := hm v
    exact Fin.ext (Nat.add_left_cancel (periodic_mod (by omega) (by omega) he))
  · intro v w he i j
    have h := hd v w he
    omega

end P11