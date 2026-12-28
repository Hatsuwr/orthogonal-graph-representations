module

public import P11.RayPathReduce

@[expose] public section

/-! Decoding the surviving binary history into a vertex set. -/
noncomputable section
open Matrix Finset
namespace P11.Phase
open Wedge

variable {V : Type} [Fintype V] [DecidableEq V] {s : Word V}

def marked (s : Word V) : Finset V := ((s.filter Prod.snd).map Prod.fst).toFinset

omit [Fintype V] in
lemma marked_iff (hn : (s.map Prod.fst).Nodup) {z : V × Bool} (hz : z ∈ s) :
    z.1 ∈ marked s ↔ z.2 = true := by
  rw [marked,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨u,hu,he⟩
    have h := List.mem_filter.mp hu
    exact (congrArg Prod.snd (List.inj_on_of_nodup_map hn h.1 hz he)).symm.trans h.2
  · exact fun h => ⟨z,List.mem_filter.mpr ⟨hz,h⟩,rfl⟩

omit [Fintype V] in
lemma marked_score (hn : (s.map Prod.fst).Nodup) (w : V → ℝ) :
    score w s = ∑ i ∈ marked s, w i := by
  have hn' : ((s.filter Prod.snd).map Prod.fst).Nodup :=
    hn.sublist (List.filter_sublist.map Prod.fst)
  rw [marked,List.sum_toFinset w hn']
  clear hn hn'
  induction s with
  | nil => rfl
  | cons z s ih =>
    obtain ⟨v,b⟩ := z
    cases b <;> simp [ih]

omit [Fintype V] in
lemma kept_eq (hn : (s.map Prod.fst).Nodup) (K : Finset V) :
    kept K s = ((s.map Prod.fst).filter (fun i => decide (i ∈ K))).map
      (fun i => decide (i ∈ marked s)) := by
  rw [kept,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro z hz
  have he := marked_iff hn (List.mem_filter.mp hz).1
  change z.2 = decide (z.1 ∈ marked s)
  simp [he]

omit [Fintype V] in
lemma kept_counts (hn : (s.map Prod.fst).Nodup) (ha : ∀ i, i ∈ s.map Prod.fst) (K : Finset V) :
    ((kept K s).filter id).length = (K ∩ marked s).card ∧
      ((kept K s).filter (! ·)).length = (K \ marked s).card := by
  let t := (s.map Prod.fst).filter (fun i => decide (i ∈ K))
  have ht : t.toFinset = K := by ext i; simp [t,ha i]
  have ht' : t.Nodup := hn.filter _
  rw [kept_eq hn K]
  change ((t.map _).filter _).length = _ ∧ ((t.map _).filter _).length = _
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map,
    ← List.toFinset_card_of_nodup (ht'.filter _),← List.toFinset_card_of_nodup (ht'.filter _),
    List.toFinset_filter t,List.toFinset_filter t,ht]
  constructor <;> apply congrArg Finset.card <;> ext i <;> simp

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [Fintype I] [DecidableEq I] in
lemma selected_length (l : RWord I) :
    (l.filter Prod.snd).length = ((l.map Prod.snd).filter id).length ∧
      (l.filter (fun a => !a.2)).length = ((l.map Prod.snd).filter (! ·)).length := by
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map]
  exact ⟨rfl,rfl⟩

omit [Fintype V] in
lemma capacities {x : V → Ray I} {E R : V → V → Prop} (ho : OrderData E R x)
    (hs : Ordered E R s) (hn : (s.map Prod.fst).Nodup)
    (ha : ∀ i, i ∈ s.map Prod.fst)
    (hb : survives C x s 1) (K : Finset V) (hk : House.Clique E K) :
    (K ∩ marked s).card ≤ Fintype.card C ∧
      Fintype.card C + (K \ marked s).card ≤ Fintype.card I := by
  obtain ⟨l,hl,_,he,hne⟩ := isolate ho hk s hs hn _ hb
  rw [Matrix.one_mul] at hne
  obtain ⟨h₁,h₂⟩ := word_capacity hl.pair hl.unit hne
  have hc := kept_counts hn ha K
  rw [(selected_length l).1,he,hc.1] at h₁
  rw [(selected_length l).2,he,hc.2] at h₂
  exact ⟨h₁,h₂⟩

end P11.Phase
