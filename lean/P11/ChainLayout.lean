module

public import P11.ChainBag
public import P11.ChainRows
public import P11.ChainArc

@[expose] public section

/-!
# Arc placements after any proper induced deletion

A missing short triangle cuts the alternating path, allowing one
anchor on each side of the cut. Otherwise one of the two long tips
has lost its triangle and the whole short path uses a single anchor.
-/
open Finset Function
noncomputable section
namespace P11.Chain
open Arc

variable {L : ℕ} {A : Finset (X L)} {p : X L → ℝ}

def Fits (A : Finset (X L)) (p : X L → ℝ) (z : X L → Location) :=
  (∀ i, (z i).1 ∈ UnitInterval) ∧ ∀ v x y, Bag v x y → v ∈ A → x ∈ A → y ∈ A →
    Triangle (z v) (z x) (z y) (p v) (p x) (p y)

def active (A : Finset (X L)) (i : Fin L) :=
  tip i ∈ A ∧ node i.castSucc ∈ A ∧ node i.succ ∈ A

lemma missing (ha : A ≠ univ) :
    (∃ i, ¬ active A i) ∨
    ¬(d L ∈ A ∧ a L ∈ A ∧ c L ∈ A) ∨ ¬(e L ∈ A ∧ b L ∈ A ∧ c L ∈ A) := by
  by_contra hn
  push Not at hn
  obtain ⟨hs,⟨hd,_,hc⟩,⟨he,hb,_⟩⟩ := hn
  apply ha
  apply eq_univ_of_forall
  rintro (i|j|k)
  · by_cases hi : i.val < L
    · exact (hs ⟨i.val,hi⟩).2.1
    · have heq : i = Fin.last L := Fin.ext (by simp; omega)
      subst i
      exact hb
  · exact (hs _).1
  · fin_cases k
    · exact hc
    · exact hd
    · exact he

theorem layout (hp : ∀ i, p i ∈ UnitInterval)
    (B : Node L → Location) (C D H : Location)
    (hu : ∀ i, (B i).1 ∈ UnitInterval) (hc : C.1 ∈ UnitInterval)
    (hd : D.1 ∈ UnitInterval) (he : H.1 ∈ UnitInterval)
    (hs : ∀ i : Fin L, active A i →
      (B i.castSucc).1 = (B i.succ).1 ∧ (B i.castSucc).2 ≠ (B i.succ).2)
    (h₀ : Triangle C (B 0) (B (Fin.last L)) (p (c L)) (p (a L)) (p (b L)))
    (h₁ : (d L ∈ A ∧ a L ∈ A ∧ c L ∈ A) →
      Triangle D (B 0) C (p (d L)) (p (a L)) (p (c L)))
    (h₂ : (e L ∈ A ∧ b L ∈ A ∧ c L ∈ A) →
      Triangle H (B (Fin.last L)) C (p (e L)) (p (b L)) (p (c L))) :
    ∃ z, Fits A p z := by
  let f i := privateTip (B (Fin.castSucc i)) (p (node i.castSucc)) (p (node i.succ))
  refine ⟨Sum.elim B (Sum.elim f ![C,D,H]),?_,?_⟩
  · rintro (i|j|k)
    · exact hu _
    · exact privateTip_unit (hu _) (hp _) (hp _)
    · fin_cases k
      · exact hc
      · exact hd
      · exact he
  · intro v x y h hv hx hy
    cases h with
    | short i =>
      obtain ⟨h₁,h₂⟩ := hs i ⟨hv,hx,hy⟩
      exact private_triangle (hu _) (hp _) (hp _) h₁ h₂
    | center => exact h₀
    | left => exact h₁ ⟨hv,hx,hy⟩
    | right => exact h₂ ⟨hv,hx,hy⟩

lemma anchor_zero : (0 : ℝ) ∈ UnitInterval := ⟨le_rfl,zero_le_one⟩

theorem broken_short (hp : ∀ i, p i ∈ UnitInterval)
    (ho : L%2=1) (j : Fin L) (hj : ¬ active A j) : ∃ z, Fits A p z := by
  let t := back 0 (p (c L))
  have ht : t ∈ UnitInterval := back_unit anchor_zero (hp _)
  let B (i : Node L) : Location := (if i.val ≤ j.val then 0 else t,part i)
  have ha : B 0 = (0,true) := by simp [B,part]
  have hb : B (Fin.last L) = (t,false) := by simp [B,part,ho,j.isLt]
  refine layout hp B (0,false) (t,false) (back t (p (b L)),false)
    ?_ anchor_zero ht (back_unit ht (hp _)) ?_ ?_ ?_ ?_
  · intro i
    simp only [B]
    split <;> first | exact anchor_zero | exact ht
  · intro i hi
    have hne : i.val ≠ j.val := fun hh => hj (Fin.ext hh ▸ hi)
    constructor
    · simp only [B,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> first | rfl | omega
    · simp [B,different]
  · rw [ha,hb]
    exact aligned anchor_zero (hp _)
  · intro _
    rw [ha]
    exact (aligned anchor_zero (hp _)).swap.bring
  · intro _
    rw [hb]
    exact (across anchor_zero (hp _) (hp _)).swap.bring

theorem broken_left (hp : ∀ i, p i ∈ UnitInterval)
    (ho : L%2=1) (hh : ¬(d L ∈ A ∧ a L ∈ A ∧ c L ∈ A)) : ∃ z, Fits A p z := by
  let t := back 0 (p (b L))
  have ht := back_unit anchor_zero (hp (b L))
  let B (i : Node L) : Location := (0,part i)
  have ha : B 0 = (0,true) := by simp [B,part]
  have hb : B (Fin.last L) = (0,false) := by simp [B,part,ho]
  refine layout hp B (t,false) (0,false) (back t (p (c L)),false)
    (fun _ => anchor_zero) ht anchor_zero (back_unit ht (hp _)) ?_ ?_ (fun h => (hh h).elim) ?_
  · intro i _
    simp [B,different]
  · rw [ha,hb]
    exact (aligned anchor_zero (hp _)).swap.bring
  · intro _
    rw [hb]
    exact (across anchor_zero (hp _) (hp _)).bring

theorem broken_right (hp : ∀ i, p i ∈ UnitInterval)
    (ho : L%2=1) (hh : ¬(e L ∈ A ∧ b L ∈ A ∧ c L ∈ A)) : ∃ z, Fits A p z := by
  let t := back 0 (p (a L))
  have ht := back_unit anchor_zero (hp (a L))
  let B (i : Node L) : Location := (0,!part i)
  have ha : B 0 = (0,false) := by simp [B,part]
  have hb : B (Fin.last L) = (0,true) := by simp [B,part,ho]
  refine layout hp B (t,false) (back t (p (c L)),false) (0,false)
    (fun _ => anchor_zero) ht (back_unit ht (hp _)) anchor_zero ?_ ?_ ?_ (fun h => (hh h).elim)
  · intro i _
    simp [B,different]
  · rw [ha,hb]
    exact (aligned anchor_zero (hp _)).bring
  · intro _
    rw [ha]
    exact (across anchor_zero (hp _) (hp _)).bring

theorem placements (G : Core L) (hp : ∀ i, p i ∈ UnitInterval)
    (ha : A ≠ univ) : ∃ z, Fits A p z := by
  rcases missing ha with ⟨i,hi⟩|h|h
  · exact broken_short hp G.odd i hi
  · exact broken_left hp G.odd h
  · exact broken_right hp G.odd h

end P11.Chain
