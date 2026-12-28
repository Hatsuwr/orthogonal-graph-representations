module

public import P11.GapGraph
public import P11.GapCut

@[expose] public section

/-!
# Two linear cuts for the eleven-vertex perfect graph

All arguments take place pointwise on binary profiles, before taking
convex hulls. The one-sided inequality permits an unsaturated four-clique.
-/
open Finset Function
noncomputable section
namespace P11.Gap
open House Wedge

def Small (S : Finset V) := ∀ A, House.Clique E A → (A ∩ S).card ≤ 2

def base (x : V → ℝ) :=
  x 0 + x 1 + x 2 + x 6 + x 7 + x 8 + x 9 + x 10

def total (x : V → ℝ) := x 1 + x 3 + x 4 + x 5

def weight : V → ℕ := ![1,1,1,0,0,0,1,1,1,1,1]
def weight' : V → ℕ := ![1,2,1,1,1,1,1,1,1,1,1]

lemma weight_eval (x : V → ℝ) : score (fun i => (weight i : ℝ)) x = base x := by
  simp [V,weight,score,Fin.sum_univ_succ,base]
  ring

lemma weight'_eval (x : V → ℝ) : score (fun i => (weight' i : ℝ)) x = base x + total x := by
  simp [V,weight',score,Fin.sum_univ_succ,base,total]
  ring

variable {S : Finset V}

lemma triangle (S : Finset V) (i j k : V)
    (h : binary S i + binary S j + binary S k ≤ 2) :
    binary S i * binary S j ≤ 1 - binary S k := by
  rcases bits S i with hi|hi <;> rcases bits S j with hj|hj <;>
    rw [hi,hj] at h ⊢ <;> linarith only [h,bit_le S k]

lemma four (S : Finset V) (h : total (binary S) ≤ 2) :
    binary S 1 - binary S 1 * binary S 3 - binary S 1 * binary S 4 -
      binary S 1 * binary S 5 ≤ 2 - total (binary S) := by
  unfold total at *
  rcases bits S 1 with hi|hi <;> rw [hi] at h ⊢ <;> linarith only [h]

lemma total_card (S : Finset V) : total (binary S) = ((T ∩ S).card : ℝ) := by
  rw [←binary_sum]
  norm_num [total,T,add_assoc]

lemma Small.triangle_at (h : Small S) (i j k : V) (hc : P11.Clique E {i,j,k})
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    binary S i * binary S j ≤ 1 - binary S k := by
  have hb : (({i,j,k} ∩ S).card : ℝ) ≤ 2 := by exact_mod_cast h _ hc
  rw [←binary_sum] at hb
  apply triangle
  simpa [hij,hik,hjk,add_assoc] using hb

theorem Small.cut (h : Small S) : base (binary S) + total (binary S) ≤ 8 := by
  obtain ⟨ht,h₀,h₁,h₂,h₃,h₄⟩ := cliques
  have ht' : total (binary S) ≤ 2 := by
    rw [total_card]
    exact_mod_cast h _ ht
  have hf := four S ht'
  have hc := chsh _ _ _ _ (bits S 0) (bits S 1) (bits S 2) (bits S 3)
  have a := h.triangle_at 0 2 6 h₀ (by decide) (by decide) (by decide)
  have b := h.triangle_at 0 3 7 h₁ (by decide) (by decide) (by decide)
  have c := h.triangle_at 1 2 8 h₂ (by decide) (by decide) (by decide)
  have d := h.triangle_at 1 4 9 h₃ (by decide) (by decide) (by decide)
  have e := h.triangle_at 1 5 10 h₄ (by decide) (by decide) (by decide)
  unfold base
  linarith only [hf,hc,a,b,c,d,e]

theorem upper (hp : Slice.Paint E 2 S) : ∑ i ∈ S, weight' i ≤ 8 := by
  have h : Small S := fun _ hc => by rw [inter_comm]; exact hp.bound hc
  have hb := h.cut
  rw [←weight'_eval,score_binary] at hb
  exact_mod_cast hb

theorem upper_both (h : Budget E 4 2 S) : ∑ i ∈ S, weight i ≤ 6 := by
  have hb : Small S := fun _ hc => (h _ hc).1
  have hc := hb.cut
  have ht := (h T cliques.1).2
  have hsize : T.card = 4 := by decide
  have ha : 2 ≤ (T ∩ S).card := by
    have hh := card_sdiff_add_card_inter T S
    omega
  rw [←weight_eval,score_binary,total_card] at hc
  have hh : (2 : ℝ) ≤ (T ∩ S).card := by exact_mod_cast ha
  have hs : (∑ i ∈ S, (weight i : ℝ)) ≤ 6 := by linarith only [hc,hh]
  exact_mod_cast hs

def winner : Finset V := {1,3,6,7,8,9,10}

def color : V → Fin 2 := ![0,0,1,1,0,1,0,0,1,1,1]

theorem winner_bi {d : ℕ} (hd : 4 ≤ d) : BiPaint E d 2 winner := by
  have hr : ∀ i j, i ∈ winner → j ∈ winner → E i j → color i ≠ color j := by decide +kernel
  have hb : ∀ i j, i ∉ winner → j ∉ winner → E i j → color i ≠ color j := by decide +kernel
  refine ⟨⟨fun i => color i,fun i j => hr i j i.property j.property⟩,?_⟩
  have h : 2 ≤ d-2 := by omega
  refine ⟨fun i => Fin.castLE h (color i),fun i j e he => ?_⟩
  exact hb i j (mem_compl.mp i.property) (mem_compl.mp j.property) e
    (Fin.ext (congrArg (fun x : Fin (d-2) => x.val) he))

theorem winner_score :
    (∑ i ∈ winner, weight i) = 6 ∧ (∑ i ∈ winner, weight' i) = 8 := by
  decide +kernel

end P11.Gap