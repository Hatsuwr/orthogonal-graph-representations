module

public import P11.ArcWalk

@[expose] public section

/-! A four-arc chain and either neighboring private triangle. -/
open Finset Function
noncomputable section
namespace P11.Arc

variable {a b t x y z : ℝ}

lemma successive (hb : b ∈ UnitInterval) (hx : x ∈ UnitInterval) (hy : y ∈ UnitInterval)
    (hz : z ∈ UnitInterval) (ht : t ∈ Time) :
    Balanced (charge (b,false) x t + charge (back b x,false) y t +
      charge (back (back b x) y,false) z t) := by
  have hu := back_unit hb hx
  have hv := back_unit hu hy
  rw [charge_back hb hx ht,charge_back hu hy ht,charge_back hv hz ht]
  convert difference hb (back_unit hv hz) ht using 1
  ring

lemma four_chain (ha : a ∈ UnitInterval) (hx : x ∈ UnitInterval)
    (hy : y ∈ UnitInterval) (hz : z ∈ UnitInterval) (ht : t ∈ Time) :
    let s := back 0 x
    let r := back s a
    let u := back (back r y) z
    Balanced (charge (s,false) a t + charge (s,true) x t +
      charge (r,false) y t + charge (u,true) z t) := by
  have h0 : (0 : ℝ) ∈ UnitInterval := ⟨le_rfl,zero_le_one⟩
  have hs := back_unit h0 hx
  have hr := back_unit hs ha
  have hv := back_unit hr hy
  dsimp only
  rw [charge_back hs ha ht,charge_reverse h0 hx ht,charge_back hr hy ht,charge_reverse hv hz ht]
  convert difference h0 (back_unit hv hz) ht using 1
  ring

end P11.Arc
