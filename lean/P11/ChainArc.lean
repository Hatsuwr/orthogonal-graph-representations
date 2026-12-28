module

public import P11.ChainThreshold

@[expose] public section

/-!
# Covering a triangle by circular arcs

Two incident edges may require minimum binary intersections. The third
arc ends at the start of the first one. All three can meet only when
their lengths sum to more than two. A point can miss all three only
when the sum is less than one.
-/
open Finset Function
noncomputable section
namespace P11.Arc

def back (b x : ℝ) := if x ≤ b then b-x else b+1-x

lemma back_unit {b x : ℝ} (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) :
    back b x ∈ UnitInterval := by
  obtain ⟨h₀,h₁⟩ := hb
  obtain ⟨h₂,h₃⟩ := hx
  unfold back
  split <;> constructor <;> linarith

lemma turn_back {b x t : ℝ} (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval)
    (ht : t ∈ Time) :
    turn (back b x) t = if turn b t ≤ 1-x then turn b t + x else turn b t + x - 1 := by
  obtain ⟨h₀,h₁⟩ := hb
  obtain ⟨h₂,h₃⟩ := hx
  obtain ⟨h₄,h₅⟩ := ht
  unfold turn back
  split_ifs <;> linarith

lemma turn_positive {b t : ℝ} (hb : b ∈ UnitInterval) (ht : t ∈ Time) :
    0 < turn b t ∧ turn b t ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := hb
  obtain ⟨h₂,h₃⟩ := ht
  unfold turn
  split <;> constructor <;> linarith

lemma reverse_mark {b x t : ℝ} (hb : b ∈ UnitInterval)
    (hx : x ∈ UnitInterval) (ht : t ∈ Time) :
    mark (b,false) x t ↔ mark (back b x,true) x t := by
  obtain ⟨h₀,h₁⟩ := turn_positive hb ht
  change 1-x < turn b t ↔ turn (back b x) t ≤ x
  rw [turn_back hb hx ht]
  split <;> constructor <;> intro hh <;> linarith

def Triangle (u v w : Location) (x y z : ℝ) :=
  ∀ t ∈ Time,
    (mark u x t → mark v y t → mark w z t → 2 < x+y+z) ∧
    (¬ mark u x t → ¬ mark v y t → ¬ mark w z t → x+y+z < 1)

variable {b x y z : ℝ} {u v w : Location}

theorem aligned (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) :
    Triangle (b,false) (b,true) (back b x,false) x y z := by
  intro t ht
  change (1-x < turn b t → turn b t ≤ y → 1-z < turn (back b x) t → _) ∧
    (¬ 1-x < turn b t → ¬ turn b t ≤ y → ¬ 1-z < turn (back b x) t → _)
  rw [turn_back hb hx ht]
  split <;> constructor <;> intro hx' hy hz <;> linarith

lemma Triangle.swap (h : Triangle u v w x y z) : Triangle v u w y x z := by
  intro t ht
  obtain ⟨h1,h0⟩ := h t ht
  rw [add_comm y x]
  exact ⟨fun b a c => h1 a b c,fun b a c => h0 a b c⟩

lemma Triangle.bring (h : Triangle u v w x y z) : Triangle w u v z x y := by
  intro t ht
  obtain ⟨h1,h0⟩ := h t ht
  rw [show z+x+y = x+y+z by ring]
  exact ⟨fun c a b => h1 a b c,fun c a b => h0 a b c⟩

theorem across (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) (hy : y ∈ UnitInterval) :
    Triangle (b,false) (back b x,false) (back (back b x) y,false) x y z := by
  intro t ht
  rw [reverse_mark hb hx ht]
  exact (aligned (back_unit hb hx) hy).swap t ht

def privateTip (u : Location) (x y : ℝ) : Location :=
  (back u.1 (if u.2 then y else x),false)

lemma privateTip_unit (hu : u.1 ∈ UnitInterval) (hx : x ∈ UnitInterval) (hy : y ∈ UnitInterval) :
    (privateTip u x y).1 ∈ UnitInterval := by
  apply back_unit hu
  split <;> assumption

theorem private_triangle (hu : u.1 ∈ UnitInterval) (hx : x ∈ UnitInterval)
    (hy : y ∈ UnitInterval) (hs : u.1 = v.1) (hd : u.2 ≠ v.2) :
    Triangle (privateTip u x y) u v z x y := by
  rcases u with ⟨a,i⟩
  rcases v with ⟨b,j⟩
  change a = b at hs
  subst b
  cases i <;> cases j
  · exact (hd rfl).elim
  · exact (aligned hu hx).bring
  · exact (aligned hu hy).swap.bring
  · exact (hd rfl).elim

end P11.Arc
