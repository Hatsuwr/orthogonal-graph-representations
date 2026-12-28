module

public import P11.ChainArc

@[expose] public section

/-!
# Discrepancy of consecutive circular intervals

The difference between the indicator of an arc and its length is a
difference of two circular coordinates. On any chain of consecutive
arcs these differences telescope to a number strictly between −1 and 1.
-/
open Finset Function
noncomputable section
namespace P11.Arc

variable {a b t x y z : ℝ}

def charge (u : Location) (x t : ℝ) : ℝ := (if mark u x t then 1 else 0) - x

def Balanced (r : ℝ) := -1 < r ∧ r < 1

lemma charge_back (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) (ht : t ∈ Time) :
    charge (b,false) x t = turn b t - turn (back b x) t := by
  change ((if 1-x < turn b t then 1 else 0) - x) = _
  rw [turn_back hb hx ht]
  split_ifs <;> linarith

lemma charge_forward (hy : y ∈ UnitInterval) (ht : t ∈ Time) :
    charge (b,true) y t = turn (stop b y) t - turn b t := by
  change hit b y t - y = _
  rw [hit_eq hy ht]
  unfold step turn
  split_ifs <;> linarith

lemma charge_reverse (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) (ht : t ∈ Time) :
    charge (back b x,true) x t = turn b t - turn (back b x) t := by
  rw [←charge_back hb hx ht]
  unfold charge
  simp only [reverse_mark hb hx ht]

lemma difference (ha : a ∈ UnitInterval) (hb : b ∈ UnitInterval) (ht : t ∈ Time) :
    Balanced (turn a t - turn b t) := by
  obtain ⟨h₁,h₂⟩ := turn_positive ha ht
  obtain ⟨h₃,h₄⟩ := turn_positive hb ht
  constructor <;> linarith

lemma triple (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) (hy : y ∈ UnitInterval)
    (hz : z ∈ UnitInterval) (ht : t ∈ Time) :
    Balanced (charge (b,false) x t + charge (b,true) y t + charge (back b x,false) z t) := by
  have hu := back_unit hb hx
  rw [charge_back hb hx ht,charge_forward hy ht,charge_back hu hz ht]
  convert difference (stop_unit hb hy) (back_unit hu hz) ht using 1
  ring

lemma zero_charge {u : Location} (hu : u.1 ∈ UnitInterval) (ht : t ∈ Time) :
    charge u 0 t = 0 := by
  obtain ⟨hi,hj⟩ := turn_positive hu ht
  have hh : ¬ mark u 0 t := by
    unfold mark
    split <;> linarith
  simp [charge,hh]

end P11.Arc
