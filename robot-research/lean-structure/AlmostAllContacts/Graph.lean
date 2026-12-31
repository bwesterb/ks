import AlmostAllContacts.Statement
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The counting arguments, for graphs

`G` is the graph of the missing contacts.  `m G S` is the number of its edges inside `S`.
-/

namespace AlmostAllContacts
open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open Classical in
/-- The number of edges inside `S`. -/
noncomputable def m (G : SimpleGraph V) (S : Finset V) : ℕ := (S.sym2.filter fun z => z ∈ G.edgeSet).card

/-- An edge inside `S`. -/
def Ed (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop := u ∈ S ∧ v ∈ S ∧ G.Adj u v

/-- `n` different edges: `n ≤ m`; and if `m ≤ n`, there are no others. -/
lemma le_m {S : Finset V} (l : List (V × V)) (h : ∀ p ∈ l, Ed G S p.1 p.2) (hn : (l.map fun p => s(p.1, p.2)).Nodup) :
    l.length ≤ m G S ∧ (m G S ≤ l.length → ∀ u v, Ed G S u v → ∃ p ∈ l, s(p.1, p.2) = s(u, v)) := by
  classical
  have h1 : (l.map fun p => s(p.1, p.2)).toFinset ⊆ S.sym2.filter fun z => z ∈ G.edgeSet := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    obtain ⟨a, b, c⟩ := h p hp
    simp [a, b, c]
  have h2 : (l.map fun p => s(p.1, p.2)).toFinset.card = l.length := by rw [List.toFinset_card_of_nodup hn, List.length_map]
  refine ⟨by rw [← h2]; exact card_le_card h1, fun h3 u v huv => ?_⟩
  have h4 := eq_of_subset_of_card_le h1 (by rw [h2]; exact h3)
  have : s(u, v) ∈ S.sym2.filter fun z => z ∈ G.edgeSet := by simp [huv.1, huv.2.1, huv.2.2]
  rw [← h4] at this
  obtain ⟨p, hp, e⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
  exact ⟨p, hp, e⟩

/-- Deleting a vertex with `k` different neighbours. -/
lemma m_erase {S : Finset V} {v : V} (hv : v ∈ S) (l : List V) (h : ∀ u ∈ l, u ∈ S ∧ G.Adj v u) (hn : l.Nodup) :
    m G (S.erase v) + l.length ≤ m G S := by
  classical
  have h1 : (l.map fun u => s(v, u)).toFinset ⊆ S.sym2.filter fun z => z ∈ G.edgeSet := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    obtain ⟨a, b⟩ := h p hp
    simp [a, b, hv]
  have h3 : ((S.erase v).sym2.filter fun z => z ∈ G.edgeSet) ⊆ S.sym2.filter fun z => z ∈ G.edgeSet :=
    filter_subset_filter _ (Finset.sym2_mono (erase_subset _ _))
  have hd : Disjoint ((S.erase v).sym2.filter fun z => z ∈ G.edgeSet) (l.map fun u => s(v, u)).toFinset := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz')
    simp at hz
  have h2 : (l.map fun u => s(v, u)).toFinset.card = l.length := by
    rw [List.toFinset_card_of_nodup, List.length_map]
    refine hn.map_on ?_
    intro a _ b _ hab
    exact Sym2.congr_right.1 hab
  unfold m
  rw [← h2, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset h3 h1)

/-- `n` vertices whose edges are exactly the pairs in `H`. -/
def Has (G : SimpleGraph V) (n : ℕ) (H : List (ℕ × ℕ)) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ i j, i ≠ j → (G.Adj (f i) (f j) ↔ InList H i j)

/-- The listed vertices come first, the others follow in any order. -/
lemma has_of {S : Finset V} {n : ℕ} (hS : S.card = n) (l : List V) (hl : l.Nodup) (hlS : ∀ v ∈ l, v ∈ S) (H : List (ℕ × ℕ))
    (h1 : ∀ p ∈ H, ∃ u v, l[p.1]? = some u ∧ l[p.2]? = some v ∧ G.Adj u v)
    (h2 : ∀ u v, Ed G S u v → ∃ p ∈ H, ∃ a b, l[p.1]? = some a ∧ l[p.2]? = some b ∧ s(a, b) = s(u, v)) : Has G n H := by
  classical
  obtain ⟨L, hL1, hL2, hL3⟩ : ∃ L : List V, L.Nodup ∧ L.length = n ∧ (∀ v, v ∈ l ++ L.drop l.length ↔ v ∈ S) ∧ l <+: L := by
    refine ⟨l ++ (S \ l.toFinset).toList, ?_, ?_, ?_, List.prefix_append _ _⟩
    · refine List.nodup_append.2 ⟨hl, nodup_toList _, ?_⟩
      intro a ha b hb hab
      subst hab
      simp [ha] at hb
    · rw [List.length_append, length_toList, card_sdiff_of_subset (fun v hv => hlS v (List.mem_toFinset.1 hv)), hS,
        List.toFinset_card_of_nodup hl]
      have := card_le_card (fun v hv => hlS v (List.mem_toFinset.1 hv) : l.toFinset ⊆ S)
      rw [List.toFinset_card_of_nodup hl, hS] at this
      omega
    · intro v
      rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
      by_cases hv : v ∈ l
      · simp [hv, hlS v hv]
      · simp [hv]
  obtain ⟨hL3, L', rfl⟩ := hL3
  rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append] at hL3
  have get : ∀ {k : ℕ} {u : V}, l[k]? = some u → ∀ i : Fin n, (l ++ L')[i.val]? = some u ↔ i.val = k := by
    intro k u hk i
    have hk' : k < l.length := (List.getElem?_eq_some_iff.1 hk).1
    have e : (l ++ L')[k]? = some u := by rw [List.getElem?_append_left hk']; exact hk
    constructor
    · intro h
      obtain ⟨a, ha⟩ := List.getElem?_eq_some_iff.1 h
      obtain ⟨b, hb⟩ := List.getElem?_eq_some_iff.1 e
      exact (List.Nodup.getElem_inj_iff hL1).1 (ha.trans hb.symm)
    · intro h; rw [h]; exact e
  have some' : ∀ i : Fin n, (l ++ L')[i.val]? = some ((l ++ L')[i.val]'(by rw [hL2]; exact i.2)) := fun i =>
    List.getElem?_eq_getElem _
  refine ⟨fun i => (l ++ L')[i.val]'(by rw [hL2]; exact i.2), ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL1).1 hij)
  · intro i j hij
    constructor
    · intro h
      have mem : ∀ k : Fin n, (l ++ L')[k.val]'(by rw [hL2]; exact k.2) ∈ S := fun k => (hL3 _).1 (List.getElem_mem _)
      obtain ⟨p, hp, a, b, ha, hb, e⟩ := h2 _ _ ⟨mem i, mem j, h⟩
      rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        have h3 := (get ha i).1 (by rw [some' i, ← e1])
        have h4 := (get hb j).1 (by rw [some' j, ← e2])
        rw [h3, h4]; exact hp
      · right
        have h3 := (get ha j).1 (by rw [some' j, ← e1])
        have h4 := (get hb i).1 (by rw [some' i, ← e2])
        rw [h3, h4]; exact hp
    · have key : ∀ i j : Fin n, (i.val, j.val) ∈ H → G.Adj ((l ++ L')[i.val]'(by rw [hL2]; exact i.2)) ((l ++ L')[j.val]'(by rw [hL2]; exact j.2)) := by
        intro i j h
        obtain ⟨u, v, hu, hv, huv⟩ := h1 _ h
        have e1 := (some' i).symm.trans ((get hu i).2 rfl)
        have e2 := (some' j).symm.trans ((get hv j).2 rfl)
        rw [Option.some.inj e1, Option.some.inj e2]; exact huv
      rintro (h | h)
      · exact key i j h
      · exact (key j i h).symm

/-! ### Eight vertices -/

/-- What the seven-base theorem and the search for eight bases exclude. -/
structure Ex8 (G : SimpleGraph V) : Prop where
  c7 : ¬Has G 7 []
  c8 : ¬Has G 8 twoOfEight

structure Ex8' (G : SimpleGraph V) : Prop extends Ex8 G where
  a : ¬Has G 8 pathAndEdge
  b : ¬Has G 8 path4
  c : ¬Has G 8 triangle

lemma seven (h : ¬Has G 7 []) {S : Finset V} (hS : S.card = 7) : ∃ u v, Ed G S u v := by
  by_contra hn
  push Not at hn
  exact h (has_of hS [] (by simp) (by simp) [] (by simp) fun u v huv => absurd huv (hn u v))

lemma seven_erase (h : ¬Has G 7 []) {S : Finset V} (hS : S.card = 8) {w : V} (hw : w ∈ S) :
    ∃ u v, Ed G S u v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨u, v, h1, h2, h3⟩ := seven h (S := S.erase w) (by rw [card_erase_of_mem hw, hS])
  exact ⟨u, v, ⟨mem_of_mem_erase h1, mem_of_mem_erase h2, h3⟩, ne_of_mem_erase h1, ne_of_mem_erase h2⟩

/-- **Eight bases miss at least three contacts.** -/
theorem eight_ge (h : Ex8 G) {S : Finset V} (hS : S.card = 8) : 3 ≤ m G S := by
  by_contra hlt
  obtain ⟨x, hx⟩ : S.Nonempty := by rw [← card_pos, hS]; norm_num
  obtain ⟨u, v, huv, -, -⟩ := seven_erase h.c7 hS hx
  obtain ⟨a, b, hab, hau, hbu⟩ := seven_erase h.c7 hS huv.1
  have nuv := huv.2.2.ne
  have nab := hab.2.2.ne
  by_cases hv : a = v ∨ b = v
  · obtain ⟨c, d, hcd, hcv, hdv⟩ := seven_erase h.c7 hS huv.2.1
    have := (le_m (G := G) (S := S) [(u, v), (a, b), (c, d)] (by simp [huv, hab, hcd]) (by simp [Sym2.eq_iff]; grind)).1
    simp at this; omega
  · push Not at hv
    have h2 := le_m (G := G) (S := S) [(u, v), (a, b)] (by simp [huv, hab]) (by simp [Sym2.eq_iff]; grind)
    refine h.c8 (has_of hS [u, v, a, b] (by simp; grind) (by simp [huv.1, huv.2.1, hab.1, hab.2.1]) _ ?_ ?_)
    · simp [twoOfEight, huv.2.2, hab.2.2]
    · intro p q hpq
      obtain ⟨z, hz, e⟩ := h2.2 (by simp; omega) p q hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨(0, 1), by simp [twoOfEight], u, v, by simp, by simp, e⟩
      · exact ⟨(2, 3), by simp [twoOfEight], a, b, by simp, by simp, e⟩

/-- **If eight bases miss exactly three contacts, these have six different ends.** -/
theorem eight_matching (h : Ex8' G) {S : Finset V} (hS : S.card = 8) (hm : m G S ≤ 3) {a b c : V} (hac : a ≠ c)
    (hab : Ed G S a b) (hcb : Ed G S c b) : False := by
  obtain ⟨x, y, hxy, hxb, hyb⟩ := seven_erase h.c7 hS hab.2.1
  have nab := hab.2.2.ne
  have ncb := hcb.2.2.ne
  have nxy := hxy.2.2.ne
  have yx : Ed G S y x := ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
  -- the last edge leaves the path
  have K : ∀ {a c x y : V}, a ≠ c → Ed G S a b → Ed G S c b → Ed G S x y → x ≠ b → y ≠ b →
      (∀ u v, Ed G S u v → s(a, b) = s(u, v) ∨ s(c, b) = s(u, v) ∨ s(x, y) = s(u, v)) → x = c → False := by
    intro a c x y hac hab hcb hxy hxb hyb hall hxc
    subst hxc
    have nab := hab.2.2.ne
    have ncb := hcb.2.2.ne
    have nxy := hxy.2.2.ne
    by_cases hya : y = a
    · subst hya
      refine h.c (has_of hS [y, b, x] (by simp; grind) (by simp [hab.1, hab.2.1, hcb.1]) _ ?_ ?_)
      · simp [triangle, hab.2.2, hcb.2.2.symm, hxy.2.2.symm]
      · intro p q hpq
        rcases hall p q hpq with e | e | e
        · exact ⟨(0, 1), by simp [triangle], y, b, by simp, by simp, e⟩
        · exact ⟨(1, 2), by simp [triangle], b, x, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
        · exact ⟨(0, 2), by simp [triangle], y, x, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
    · refine h.b (has_of hS [a, b, x, y] (by simp; grind) (by simp [hab.1, hab.2.1, hcb.1, hxy.2.1]) _ ?_ ?_)
      · simp [path4, hab.2.2, hcb.2.2.symm, hxy.2.2]
      · intro p q hpq
        rcases hall p q hpq with e | e | e
        · exact ⟨(0, 1), by simp [path4], a, b, by simp, by simp, e⟩
        · exact ⟨(1, 2), by simp [path4], b, x, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
        · exact ⟨(2, 3), by simp [path4], x, y, by simp, by simp, e⟩
  have h2 := (le_m (G := G) (S := S) [(a, b), (c, b), (x, y)] (by simp [hab, hcb, hxy]) (by simp [Sym2.eq_iff]; grind)).2 (by simpa using hm)
  have hall : ∀ u v, Ed G S u v → s(a, b) = s(u, v) ∨ s(c, b) = s(u, v) ∨ s(x, y) = s(u, v) := by
    intro u v huv; simpa using h2 u v huv
  by_cases h1 : x = c
  · exact K hac hab hcb hxy hxb hyb hall h1
  by_cases h3 : y = c
  · exact K hac hab hcb yx hyb hxb (fun u v e => by rw [Sym2.eq_swap (a := y)]; exact hall u v e) h3
  by_cases h4 : x = a
  · exact K hac.symm hcb hab hxy hxb hyb (fun u v e => by have := hall u v e; tauto) h4
  by_cases h5 : y = a
  · exact K hac.symm hcb hab yx hyb hxb (fun u v e => by rw [Sym2.eq_swap (a := y)]; have := hall u v e; tauto) h5
  refine h.a (has_of hS [a, b, c, x, y] (by simp; grind) (by simp [hab.1, hab.2.1, hcb.1, hxy.1, hxy.2.1]) _ ?_ ?_)
  · simp [pathAndEdge, hab.2.2, hcb.2.2.symm, hxy.2.2]
  · intro p q hpq
    rcases hall p q hpq with e | e | e
    · exact ⟨(0, 1), by simp [pathAndEdge], a, b, by simp, by simp, e⟩
    · exact ⟨(1, 2), by simp [pathAndEdge], b, c, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
    · exact ⟨(3, 4), by simp [pathAndEdge], x, y, by simp, by simp, e⟩

end AlmostAllContacts
