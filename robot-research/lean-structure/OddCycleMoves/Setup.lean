import OddCycleMoves.Shape

/-! # Setting up the class (section 2) -/

open scoped Classical
open SimpleGraph Finset

namespace OddCycleMoves

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-- The number of bases through `v`. -/
noncomputable def mul (B : Finset (Finset V)) (v : V) : ℕ := #{t ∈ B | v ∈ t}

/-- An independent selection that meets every base. -/
def Colouring (G : SimpleGraph V) (B : Finset (Finset V)) (S : Finset V) : Prop := (∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) ∧ ∀ t ∈ B, ∃ v ∈ S, v ∈ t

/-- **The systems of the text**, as graphs: the bases are all triangles of the graph, there is no four-cycle, every ray is in a base, and there is no colouring. -/
structure Sys (G : SimpleGraph V) (B : Finset (Finset V)) : Prop where
  clique : ∀ t ∈ B, #t = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w
  all : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∃ t ∈ B, a ∈ t ∧ b ∈ t ∧ c ∈ t
  sq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False
  covered : ∀ v, ∃ t ∈ B, v ∈ t
  none : ¬∃ S, Colouring G B S

/-- Flat: every ray is in at most two bases. -/
def Flat (B : Finset (Finset V)) : Prop := ∀ v, mul B v ≤ 2

/-- `c` is a proper labelling with three labels off the set `H` of holes. -/
def Proper (G : SimpleGraph V) (H : Finset V) (c : V → Fin 3) : Prop := ∀ v w, v ∉ H → w ∉ H → G.Adj v w → c v ≠ c w

/-- The class of the label `j`. -/
noncomputable def cls (H : Finset V) (c : V → Fin 3) (j : Fin 3) : Finset V := {r | r ∉ H ∧ c r = j}

/-- The bases where the label `j` fails. -/
noncomputable def bad (B : Finset (Finset V)) (H : Finset V) (c : V → Fin 3) (j : Fin 3) : Finset (Finset V) := {t ∈ B | ∀ r ∈ t, r ∉ H → c r ≠ j}

/-- **An exact transversal**: every base has exactly one ray of `D`. -/
def Exact (B : Finset (Finset V)) (D : Finset V) : Prop := ∀ t ∈ B, #(t ∩ D) = 1

/-- `K = G - D`; the vertices of `D` are kept as isolated ones. -/
def rem (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ D ∧ b ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-! ### Counting failures -/

theorem Sys.eq (S : Sys G B) {s t : Finset V} (hs : s ∈ B) (ht : t ∈ B) {a b : V} (ab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  refine eq_of_subset_of_card_le (fun c cs => ?_) (by rw [(S.clique s hs).1, (S.clique t ht).1])
  by_cases ca : c = a
  · exact ca ▸ at'
  by_cases cb : c = b
  · exact cb ▸ bt
  obtain ⟨d, dt, nd⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t) (by rw [card_pair ab, (S.clique t ht).1]; norm_num)
  simp only [mem_insert, mem_singleton, not_or] at nd
  by_contra ct
  exact S.sq a c b d ab (fun e => ct (e ▸ dt)) ((S.clique s hs).2 a as c cs (Ne.symm ca)) ((S.clique s hs).2 c cs b bs cb) ((S.clique t ht).2 b bt d dt (Ne.symm nd.2))
    ((S.clique t ht).2 d dt a at' nd.1)

theorem sum_mul (B : Finset (Finset V)) (H : Finset V) : ∑ h ∈ H, mul B h = ∑ t ∈ B, #(t ∩ H) := by
  unfold mul
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter]; congr 1; ext z; simp only [mem_filter, mem_inter]; tauto

/-- **The number of failures** is the number of bases at the holes, counted with multiplicity. -/
theorem Sys.failures (S : Sys G B) {H : Finset V} {c : V → Fin 3} (p : Proper G H c) : ∑ j, #(bad B H c j) = ∑ h ∈ H, mul B h := by
  rw [sum_mul]
  unfold bad
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← card_filter]
  have e : (univ.filter fun j : Fin 3 => ∀ r ∈ t, r ∉ H → c r ≠ j) = univ \ (t \ H).image c := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
    exact ⟨fun h r hr => h r hr.1 hr.2, fun h r h1 h2 => h r ⟨h1, h2⟩⟩
  rw [e, card_sdiff_of_subset (subset_univ _), card_image_of_injOn fun r hr s hs k => ?_, card_univ, Fintype.card_fin]
  · have := card_sdiff_add_card_inter t H
    rw [(S.clique t ht).1] at this; omega
  · have hr := mem_sdiff.1 hr; have hs := mem_sdiff.1 hs
    by_contra n
    exact p r s hr.2 hs.2 ((S.clique t ht).2 r hr.1 s hs.1 n) k

theorem Sys.fails (S : Sys G B) {H : Finset V} {c : V → Fin 3} (p : Proper G H c) (j : Fin 3) : 1 ≤ #(bad B H c j) := by
  by_contra k
  have k := card_eq_zero.1 (by omega : #(bad B H c j) = 0)
  refine S.none ⟨cls H c j, fun v hv w hw a => ?_, fun t ht => ?_⟩
  · have hv := (mem_filter.1 hv).2; have hw := (mem_filter.1 hw).2
    exact p v w hv.1 hw.1 a (hv.2.trans hw.2.symm)
  · by_contra n
    have : t ∈ bad B H c j := mem_filter.2 ⟨ht, fun r rt rH e => n ⟨r, mem_filter.2 ⟨mem_univ _, rH, e⟩, rt⟩⟩
    rw [k] at this; exact notMem_empty _ this

/-- **The first sentence of section 1**: there is no proper labelling whose holes lie in at most two bases in all; so none without a hole, none with one hole in a flat system. -/
theorem Sys.three_le (S : Sys G B) {H : Finset V} {c : V → Fin 3} (p : Proper G H c) : 3 ≤ ∑ h ∈ H, mul B h := by
  rw [← S.failures p, Fin.sum_univ_three]
  have := S.fails p 0; have := S.fails p 1; have := S.fails p 2; omega

theorem Sys.class_inter (S : Sys G B) {H : Finset V} {c : V → Fin 3} (p : Proper G H c) (j : Fin 3) {t : Finset V} (ht : t ∈ B) :
    #(t ∩ cls H c j) = if t ∈ bad B H c j then 0 else 1 := by
  split_ifs with h
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro r hr
    obtain ⟨rt, hr⟩ := mem_inter.1 hr
    have hr := (mem_filter.1 hr).2
    exact (mem_filter.1 h).2 r rt hr.1 hr.2
  · have : ∃ r ∈ t, r ∉ H ∧ c r = j := by
      by_contra k
      push Not at k
      exact h (mem_filter.2 ⟨ht, k⟩)
    obtain ⟨r, rt, rH, e⟩ := this
    refine card_eq_one.2 ⟨r, eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨rt, mem_filter.2 ⟨mem_univ _, rH, e⟩⟩, fun s hs => ?_⟩⟩
    obtain ⟨st, hs⟩ := mem_inter.1 hs
    have hs := (mem_filter.1 hs).2
    by_contra n
    exact p s r hs.1 rH ((S.clique t ht).2 s st r rt n) (hs.2.trans e.symm)

theorem inter_insert' {t C : Finset V} {h : V} (hC : h ∉ C) : #(t ∩ insert h C) = (if h ∈ t then 1 else 0) + #(t ∩ C) := by
  split_ifs with k
  · rw [inter_insert_of_mem k, card_insert_of_notMem fun q => hC (mem_inter.1 q).2, add_comm]
  · rw [inter_insert_of_notMem k, zero_add]

theorem notMem_cls {H : Finset V} {c : V → Fin 3} {j : Fin 3} {h : V} (hh : h ∈ H) : h ∉ cls H c j := fun k => (mem_filter.1 k).2.1 hh

/-- If the label `j` fails exactly on the bases of the hole `h`, its class with `h` is an exact transversal. -/
theorem Sys.exact (S : Sys G B) {H : Finset V} {c : V → Fin 3} (p : Proper G H c) {j : Fin 3} {h : V} (hh : h ∈ H) (e : bad B H c j = {t ∈ B | h ∈ t}) :
    Exact B (insert h (cls H c j)) := by
  intro t ht
  rw [inter_insert' (notMem_cls hh), S.class_inter p j ht]
  by_cases k : h ∈ t
  · rw [if_pos k, if_pos (by rw [e]; exact mem_filter.2 ⟨ht, k⟩)]
  · rw [if_neg k, if_neg (by rw [e]; exact fun q => k (mem_filter.1 q).2)]

/-! ### Recolouring components -/

/-- If connected members of `R` have equal labels, all of `R` can be given one label. -/
theorem flip {W : Type} {K : SimpleGraph W} {v : W} {c : W → Bool} (o : Off K v c) (R : Finset W) (hv : v ∉ R)
    (h : ∀ a ∈ R, ∀ b ∈ R, ∀ p : K.Walk a b, v ∉ p.support → c a = c b) : ∃ c', Off K v c' ∧ ∀ a ∈ R, c' a = true := by
  let P : W → Prop := fun u => ∃ a ∈ R, c a = false ∧ ∃ p : K.Walk a u, v ∉ p.support
  have step : ∀ a b, K.Adj a b → b ≠ v → P a → P b := fun a b k bv ⟨r, hr, e, p, hp⟩ =>
    ⟨r, hr, e, p.concat k, fun q => by
      simp only [Walk.support_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at q
      rcases q with q | q
      exacts [hp q, bv q.symm]⟩
  refine ⟨fun u => if P u then !c u else c u, fun a b k av bv => ?_, fun a ha => ?_⟩
  · have n := o a b k av bv
    show (if P a then !c a else c a) ≠ if P b then !c b else c b
    by_cases pa : P a
    · rw [if_pos pa, if_pos (step a b k bv pa)]
      revert n; cases c a <;> cases c b <;> decide
    · rw [if_neg pa, if_neg fun pb => pa (step b a k.symm av pb)]; exact n
  · show (if P a then !c a else c a) = true
    by_cases pa : P a
    · obtain ⟨r, hr, e, p, hp⟩ := pa
      have := h r hr a ha p hp
      rw [if_pos ⟨r, hr, e, p, hp⟩, ← this, e]; rfl
    · rw [if_neg pa]
      by_contra n
      have n : c a = false := by revert n; cases c a <;> decide
      exact pa ⟨a, ha, n, .nil, fun q => hv ((Walk.mem_support_nil_iff.1 q) ▸ ha)⟩

/-- The required neighbours of `v`. -/
noncomputable def req (B : Finset (Finset V)) (D : Finset V) (v : V) : Finset V := {a | a ∉ D ∧ a ≠ v ∧ ∃ t ∈ B, v ∈ t ∧ a ∈ t}

/-- **Two required neighbours on opposite sides of one component** of `K - v`; then they are the only possible ends of moves at `v`. -/
def Opposite (G : SimpleGraph V) (B : Finset (Finset V)) (D : Finset V) (v : V) : Prop :=
  ∃ a ∈ req B D v, ∃ b ∈ req B D v, ∃ p : (rem G D).Walk a b, v ∉ p.support ∧ Odd p.length

theorem opposite_of (D : Finset V) {v : V} {c : V → Bool} (o : Off (rem G D) v c) (h : ¬∃ c', Off (rem G D) v c' ∧ ∀ a ∈ req B D v, c' a = true) : Opposite G B D v := by
  by_contra k
  refine h (flip o _ (fun q => (mem_filter.1 q).2.2.1 rfl) fun a ha b hb p hp => ?_)
  by_contra n
  have := o.parity p hp
  rw [if_neg n] at this
  exact k ⟨a, ha, b, hb, p, hp, Nat.odd_iff.2 this⟩

theorem Sys.req_adj (S : Sys G B) {D : Finset V} {v a : V} (vD : v ∉ D) (h : a ∈ req B D v) : (rem G D).Adj v a := by
  obtain ⟨aD, av, t, ht, vt, at'⟩ := (mem_filter.1 h).2
  exact ⟨(S.clique t ht).2 v vt a at' av.symm, vD, aD⟩

/-- **Every move at `v` is a required pair.** -/
theorem Opposite.common (S : Sys G B) {D : Finset V} {v w : V} (vD : v ∉ D) (o : Opposite G B D v) (h : Common (rem G D) v w) : ∃ t ∈ B, v ∈ t ∧ w ∈ t := by
  obtain ⟨a, ha, b, hb, p, hp, odd⟩ := o
  have va := S.req_adj vD ha; have vb := S.req_adj vD hb
  obtain ⟨z, q, q1, q2, q3, -⟩ := odd_cycle _ (Walk.cons va (p.concat vb.symm)) rfl (by
    rw [Walk.length_cons, Walk.length_concat]; rw [Nat.odd_iff] at *; omega)
  have m := q3 _ (h.2 z q q1 q2)
  simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at m
  have fin : ∀ a ∈ req B D v, w = a → ∃ t ∈ B, v ∈ t ∧ w ∈ t := fun a ha e => by obtain ⟨-, -, t, ht⟩ := (mem_filter.1 ha).2; exact e ▸ ⟨t, ht⟩
  rcases m with m | m | m
  · rcases Sym2.eq_iff.1 m with ⟨-, e⟩ | ⟨-, e⟩
    · exact fin a ha e
    · exact absurd e.symm h.1.ne
  · exact absurd (p.fst_mem_support_of_mem_edges m) hp
  · rcases Sym2.eq_iff.1 m with ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e.symm h.1.ne
    · exact fin b hb e

end OddCycleMoves
