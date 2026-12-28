module

public import P11.ChainBag
public import P11.GapCut

@[expose] public section

/-!
# The chained uniform inequality

One further CHSH inequality extends an odd path by two edges.
The proof applies pointwise, with no law on markings postulated.
-/
open Finset Function
noncomputable section
namespace P11.Chain
open House

def Bit (x : ℝ) := x = 0 ∨ x = 1

lemma binary_path (x z : ℕ → ℝ) (hx : ∀ i, Bit (x i)) (n : ℕ)
    (he : ∀ i < 2*n+1, x i * x (i+1) ≤ 1 - z i) :
    (∑ i ∈ range (2*n+1), (x i + z i)) + x 0 * x (2*n+1) ≤
      ((2*n+1 : ℕ) : ℝ) + n + x 0 := by
  induction n with
  | zero =>
    norm_num
    linarith only [he 0 (by omega)]
  | succ n ih =>
    let m := 2*n+1
    have ih' := ih (fun i hi => he i (by omega))
    have hm : 2*n.succ+1 = m+1+1 := by omega
    rw [hm,sum_range_succ,sum_range_succ]
    have hch := chsh _ _ _ _ (hx (m+1)) (hx 0) (hx m) (hx (m+1+1))
    have ha := he m (by omega)
    have hb := he (m+1) (by omega)
    dsimp [m] at *
    push_cast at *
    linarith only [ih',ha,hb,hch]

variable {L : ℕ}

def atNode (p : X L → ℝ) (i : ℕ) :=
  if hi : i < L+1 then p (node ⟨i,hi⟩) else 0

def atTip (p : X L → ℝ) (i : ℕ) :=
  if hi : i < L then p (tip ⟨i,hi⟩) else 0

lemma first (p : X L → ℝ) : atNode p 0 = p (a L) := by
  simp [atNode,a]

lemma last (p : X L → ℝ) : atNode p L = p (b L) := by
  simp [atNode,b,Fin.last]

lemma split_sum (p : X L → ℝ) :
    (∑ i, p i) = (∑ i ∈ range L, (atNode p i + atTip p i)) +
      p (b L) + p (c L) + p (d L) + p (e L) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have h0 : (∑ i : Node L, p (node i)) =
      (∑ i ∈ range L, atNode p i) + p (b L) := by
    rw [sum_fin_eq_sum_range]
    change (∑ i ∈ range (L+1), atNode p i) = _
    rw [sum_range_succ,last]
  have h1 : (∑ i : Fin L, p (tip i)) = ∑ i ∈ range L, atTip p i :=
    sum_fin_eq_sum_range _
  have h2 : (∑ i : Fin 3, p (aux i)) = p (c L) + p (d L) + p (e L) := by
    simp [Fin.sum_univ_succ,c,d,e,add_assoc]
  rw [h0,h1,h2,sum_add_distrib]
  ring

variable {S : Finset (X L)} {G : Core L}

lemma selected_three {v x y : X L} (hp : Slice.Paint G.adj 2 S) (h : Bag v x y) :
    binary S v + binary S x + binary S y ≤ 2 := by
  have hb := hp.bound (h.clique G)
  rw [inter_comm] at hb
  have hc : ∑ i ∈ ({v,x,y} : Finset _), binary S i ≤ 2 := by
    rw [binary_sum]
    exact_mod_cast hb
  obtain ⟨h₀,h₁,h₂⟩ := h.distinct G
  simpa [h₀,h₁,h₂,add_assoc] using hc

lemma short_cost (hp : Slice.Paint G.adj 2 S) (j : ℕ) (hj : j < L) :
    atNode (binary S) j * atNode (binary S) (j+1) ≤ 1 - atTip (binary S) j := by
  let i : Fin L := ⟨j,hj⟩
  have h := selected_three hp (.short i)
  simp only [atNode,atTip,dite_eq_left hj,dite_eq_left (Nat.lt_succ_of_lt hj),
    dite_eq_left (Nat.succ_lt_succ hj)]
  change binary S (node i.castSucc) * binary S (node i.succ) ≤ 1 - binary S (tip i)
  rcases bits S (node i.castSucc) with hi|hi <;> rcases bits S (node i.succ) with ht|ht <;>
    rw [hi,ht] at h ⊢ <;> linarith only [h,bit_le S (tip i)]

lemma long_cost (hp : Slice.Paint G.adj 2 S) :
    binary S (c L) + binary S (d L) + binary S (e L) - 3 +
      binary S (a L) + binary S (b L) ≤ binary S (a L) * binary S (b L) := by
  have hd := selected_three hp .left
  have he := selected_three hp .right
  rcases bits S (a L) with hi|hi <;> rcases bits S (b L) with hj|hj <;>
    rw [hi,hj] <;> rw [hi] at hd <;> rw [hj] at he <;>
    linarith only [he,hd,bit_le S (c L),bit_le S (d L),bit_le S (e L)]

def bound (L : ℕ) := 3*(L/2)+4

theorem cut (hp : Slice.Paint G.adj 2 S) : S.card ≤ bound L := by
  have ho : 2 * (L/2) + 1 = L := by
    have h := G.odd
    omega
  have hx : ∀ i, Bit (atNode (binary S) i) := by
    intro i
    unfold atNode
    split
    · exact bits S _
    · exact Or.inl rfl
  have hu := binary_path _ (atTip (binary S)) hx (L/2) (fun i hi =>
    short_cost hp i (by omega))
  rw [ho,first,last] at hu
  have hb : bound L = L + L/2 + 3 := by unfold bound; omega
  have hs : ∑ i, binary S i ≤ (bound L : ℝ) := by
    rw [split_sum,hb]
    push_cast
    linarith only [hu,long_cost hp]
  rw [binary_sum,univ_inter] at hs
  exact_mod_cast hs

end P11.Chain