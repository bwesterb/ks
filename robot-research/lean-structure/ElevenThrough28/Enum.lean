import ElevenThrough28.Checker
import Mathlib

/-!
# What the enumeration proves

`level_complete`: if the check `levelOk` holds for all graphs of a level, then every graph with one more edge, maximum degree three and no cycle
of length 3 or 4 is one of the next level, up to the names of the vertices.
-/

namespace ElevenThrough28

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- The graph of a list of codes. -/
def AdjL (es : List ℕ) (i j : ℕ) : Prop := 11 * i + j ∈ es ∨ 11 * j + i ∈ es

theorem AdjL.symm {es : List ℕ} {i j : ℕ} (h : AdjL es i j) : AdjL es j i := Or.symm h

/-- A code list: codes of pairs `i < j < 11`, all different. -/
structure Codes (es : List ℕ) : Prop where
  lt : ∀ c ∈ es, c / 11 < c % 11 ∧ c < 121
  nodup : es.Nodup

theorem okCodes_sound : ∀ (es : List ℕ) (l : ℕ), okCodes l es = true → Codes es ∧ ∀ c ∈ es, l ≤ c
  | [], _, _ => ⟨⟨by simp, by simp⟩, by simp⟩
  | c :: es, l, h => by
    simp only [okCodes, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨⟨h5, h6⟩, h7⟩ := okCodes_sound es _ h4
    refine ⟨⟨by simpa using ⟨⟨h2, h3⟩, h5⟩, List.nodup_cons.2 ⟨fun h => by have := h7 _ h; omega, h6⟩⟩, ?_⟩
    simpa using ⟨h1, fun a ha => by have := h7 a ha; omega⟩

theorem codesOk_sound {L w : ℕ} : ∀ n, codesOk L w n = true → ∀ i < n, Codes (dec w (gr L i))
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [codesOk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    exacts [codesOk_sound n h.2 i h', (okCodes_sound _ _ h.1).1]

theorem code_inj {a b c d : ℕ} (hb : b < 11) (hd : d < 11) (h : 11 * a + b = 11 * c + d) : a = c ∧ b = d := by omega

theorem Codes.irrefl {es : List ℕ} (C : Codes es) {i : ℕ} (hi : i < 11) : ¬AdjL es i i := fun h => by
  have := C.lt (11 * i + i) (by rcases h with h | h <;> exact h); omega

/-! ### Bits -/

theorem testBit_one_shift (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem mat_sound : ∀ (es : List ℕ) (A : ℕ), (∀ c ∈ es, c < 121) → ∀ i j, i < 11 → j < 11 →
    ((mat es A).testBit (11 * i + j) = true ↔ A.testBit (11 * i + j) = true ∨ AdjL es i j)
  | [], A, _, i, j, _, _ => by simp [mat, AdjL]
  | c :: es, A, h, i, j, hi, hj => by
    rw [mat, force_eq, mat_sound es _ (fun c hc => h c (List.mem_cons_of_mem _ hc)) i j hi hj]
    simp only [Nat.testBit_or, testBit_one_shift, Bool.or_eq_true, decide_eq_true_eq, AdjL, List.mem_cons]
    have := h c (by simp)
    have e1 : 11 * (c % 11) + c / 11 = 11 * i + j ↔ 11 * j + i = c := by omega
    rw [e1, eq_comm (a := c)]
    tauto

theorem nbs_sound (A S : ℕ) (j : ℕ) : ∀ (n acc : ℕ), ((nbs A S n acc).testBit j = true ↔
    acc.testBit j = true ∨ ∃ i < n, S.testBit i = true ∧ j < 11 ∧ A.testBit (11 * i + j) = true)
  | 0, acc => by simp [nbs]
  | n + 1, acc => by
    have e : (∃ i < n + 1, S.testBit i = true ∧ j < 11 ∧ A.testBit (11 * i + j) = true) ↔
        (∃ i < n, S.testBit i = true ∧ j < 11 ∧ A.testBit (11 * i + j) = true) ∨ (S.testBit n = true ∧ j < 11 ∧ A.testBit (11 * n + j) = true) := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        exacts [Or.inl ⟨i, h', h⟩, Or.inr h]
      · rintro (⟨i, hi, h⟩ | h)
        exacts [⟨i, by omega, h⟩, ⟨n, by omega, h⟩]
    rw [e]
    unfold nbs
    split_ifs with hs
    · rw [force_eq, nbs_sound A S j n]
      have : (A >>> (11 * n) % 2048).testBit j = true ↔ j < 11 ∧ A.testBit (11 * n + j) = true := by
        rw [show 2048 = 2 ^ 11 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp
      rw [Nat.testBit_or, Bool.or_eq_true, this, or_assoc]
      simp only [hs, true_and]
      exact or_congr_right or_comm
    · rw [nbs_sound A S j n]; simp only [hs, Bool.false_eq_true, false_and, or_false]

/-- One step of neighbours, for the matrix of a code list. -/
theorem nbs_mat {es : List ℕ} (C : Codes es) (S : ℕ) (j : ℕ) : (nbs (mat es 0) S 11 0).testBit j = true ↔
    ∃ i < 11, S.testBit i = true ∧ j < 11 ∧ AdjL es i j := by
  rw [nbs_sound]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine exists_congr fun i => and_congr_right fun hi => and_congr_right fun _ => and_congr_right fun hj => ?_
  rw [mat_sound _ _ (fun c hc => (C.lt c hc).2) i j hi hj]; simp

theorem deg_eq : ∀ (es : List ℕ) (i : ℕ), deg es i = es.countP fun c => c / 11 = i ∨ c % 11 = i
  | [], i => rfl
  | c :: es, i => by
    rw [deg, deg_eq es i, List.countP_cons]
    by_cases h : c / 11 = i ∨ c % 11 = i
    · have : (Nat.beq (c / 11) i || Nat.beq (c % 11) i) = true := by simpa [Nat.beq_eq] using h
      simp [this, h, add_comm]
    · have : (Nat.beq (c / 11) i || Nat.beq (c % 11) i) = false := by
        rw [← Bool.not_eq_true]; simpa [Nat.beq_eq] using h
      simp [this, h]

/-- The degree is the number of neighbours. -/
theorem deg_card {es : List ℕ} (C : Codes es) (i : Fin 11) [DecidablePred fun j : Fin 11 => AdjL es i j] :
    deg es i = (Finset.univ.filter fun j : Fin 11 => AdjL es i j).card := by
  classical
  rw [deg_eq, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (C.nodup.filter _)]
  refine Finset.card_bij' (fun c _ => ⟨if c / 11 = i then c % 11 else c / 11, ?_⟩)
    (fun j _ => if (i : ℕ) < j then 11 * i + j else 11 * j + i) ?_ ?_ ?_ ?_
  · rename_i h
    have := C.lt c (List.mem_of_mem_filter (List.mem_toFinset.1 h))
    split_ifs <;> omega
  · intro c hc
    have h := List.mem_filter.1 (List.mem_toFinset.1 hc)
    have h1 := C.lt c h.1
    have h2 : c / 11 = i ∨ c % 11 = i := by simpa using h.2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show 11 * (i : ℕ) + (if c / 11 = i then c % 11 else c / 11) ∈ es ∨ 11 * (if c / 11 = i then c % 11 else c / 11) + (i : ℕ) ∈ es
    split_ifs with h3
    · left; rw [show 11 * (i : ℕ) + c % 11 = c by omega]; exact h.1
    · right; rw [show 11 * (c / 11) + (i : ℕ) = c by omega]; exact h.1
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hi := i.2; have hj' := j.2
    simp only [List.mem_toFinset, List.mem_filter, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs with h
    · refine ⟨hj.resolve_right fun h' => ?_, by omega⟩
      have := C.lt _ h'; omega
    · refine ⟨?_, by omega⟩
      rcases hj with h' | h'
      · have := C.lt _ h'; omega
      · exact h'
  · intro c hc
    have h := List.mem_filter.1 (List.mem_toFinset.1 hc)
    have h1 := C.lt c h.1
    have h2 : c / 11 = i ∨ c % 11 = i := by simpa using h.2
    simp only
    split_ifs <;> omega
  · intro j hj
    have hi := i.2; have hj' := j.2
    apply Fin.ext
    simp only
    have : (i : ℕ) ≠ j := fun h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← h] at hj; exact C.irrefl hi hj
    split_ifs <;> omega

theorem full_sound (es : List ℕ) (a : ℕ) : ∀ (n acc : ℕ), ((full es n acc).testBit a = true ↔ acc.testBit a = true ∨ (a < n ∧ 3 ≤ deg es a))
  | 0, acc => by simp [full]
  | n + 1, acc => by
    unfold full
    split_ifs with h
    · rw [force_eq, full_sound es a n, Nat.testBit_or, testBit_one_shift, Bool.or_eq_true, decide_eq_true_eq]
      rw [Nat.ble_eq] at h
      constructor
      · rintro ((h1 | rfl) | ⟨h1, h2⟩)
        exacts [Or.inl h1, Or.inr ⟨by omega, h⟩, Or.inr ⟨by omega, h2⟩]
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h1)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h' | rfl
          exacts [Or.inr ⟨h', h2⟩, Or.inl (Or.inr rfl)]
    · rw [full_sound es a n]
      rw [Nat.ble_eq] at h
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        exacts [Or.inl h1, Or.inr ⟨by omega, h2⟩]
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h' | rfl
          exacts [Or.inr ⟨h', h2⟩, absurd h2 h]

/-! ### Permutations and maps -/

theorem isPerm_sound (p : ℕ) : ∀ (n acc : ℕ), isPerm p n acc = true →
    (∀ i < n, pdig p i < 11 ∧ acc.testBit (pdig p i) = false) ∧ ∀ i < n, ∀ j < n, pdig p i = pdig p j → i = j
  | 0, _, _ => ⟨by simp, by simp⟩
  | n + 1, acc, h => by
    simp only [isPerm, force_eq, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨h4, h5⟩ := isPerm_sound p n _ h3
    have h6 : ∀ i < n, acc.testBit (pdig p i) = false ∧ pdig p n ≠ pdig p i := fun i hi => by
      have := (h4 i hi).2
      rw [Nat.testBit_or, testBit_one_shift, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      exact this
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      exacts [⟨(h4 i h').1, (h6 i h').1⟩, ⟨h1, h2⟩]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h'' | rfl
      exacts [h5 i h' j h'' hij, absurd hij.symm (h6 i h').2, absurd hij (h6 j h'').2, rfl]

theorem dec_length : ∀ w t, (dec w t).length = w
  | 0, _ => rfl
  | w + 1, t => by simp [dec, force_eq, dec_length w]

theorem maps_sound (A p : ℕ) : ∀ (w t : ℕ), maps A p w t = true → ∀ c ∈ dec w t, A.testBit (11 * pdig p (c / 11) + pdig p (c % 11)) = true
  | 0, _, _, c, hc => by simp [dec] at hc
  | w + 1, t, h, c, hc => by
    simp only [maps, force_eq, Bool.and_eq_true] at h
    simp only [dec, force_eq, List.mem_cons] at hc
    rcases hc with rfl | hc
    exacts [h.1, maps_sound A p w _ h.2 c hc]

theorem addB_sound {A L N w a F : ℕ} : ∀ (n T : ℕ) (K : ℕ → Bool), addB A L N w a F n T K = true →
    (∀ b < n, a < b → F.testBit b = false → ∃ i < N, ∃ p, isPerm p 11 0 = true ∧
      maps (A ||| (1 <<< (11 * a + b)) ||| (1 <<< (11 * b + a))) p (w + 1) (gr L i) = true) ∧ ∃ T', K T' = true
  | 0, T, K, h => ⟨by simp, T, h⟩
  | n + 1, T, K, h => by
    unfold addB at h
    split_ifs at h with hs
    · obtain ⟨h1, h2⟩ := addB_sound n T K h
      refine ⟨fun b hb hab hF => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h' | rfl
      · exact h1 b h' hab hF
      · simp only [Bool.or_eq_true, Nat.ble_eq, hF, Bool.false_eq_true, or_false] at hs; omega
    · simp only [force_eq, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨h4, h5⟩ := addB_sound n _ K h3
      refine ⟨fun b hb hab hF => ?_, h5⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h' | rfl
      exacts [h4 b h' hab hF, ⟨_, h0, _, h1, h2⟩]

theorem addA_sound {A L N w D : ℕ} : ∀ (n T : ℕ), addA A L N w D n T = true → ∀ a < n, D.testBit a = false → ∀ b < 11, a < b →
    (nbs A (1 <<< a) 11 0).testBit b = false → (nbs A (nbs A (1 <<< a) 11 0) 11 0).testBit b = false →
    (nbs A (nbs A (nbs A (1 <<< a) 11 0) 11 0) 11 0).testBit b = false → D.testBit b = false → ∃ i < N, ∃ p, isPerm p 11 0 = true ∧
      maps (A ||| (1 <<< (11 * a + b)) ||| (1 <<< (11 * b + a))) p (w + 1) (gr L i) = true
  | 0, _, _, a, ha => by omega
  | n + 1, T, h, a, ha => by
    intro hD b hb hab h1 h2 h3 h4
    unfold addA at h
    split_ifs at h with hs
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h' | rfl
      · exact addA_sound n T h a h' hD b hb hab h1 h2 h3 h4
      · rw [hD] at hs; exact absurd hs (by simp)
    · simp only [force_eq] at h
      obtain ⟨h5, T', h6⟩ := addB_sound _ _ _ h
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h' | rfl
      · exact addA_sound n T' h6 a h' hD b hb hab h1 h2 h3 h4
      · exact h5 b hb hab (by simp [Nat.testBit_or, h1, h2, h3, h4])

theorem levelOk_sound {L0 L1 N w : ℕ} : ∀ (Ts : List ℕ) (k : ℕ), levelOk L0 L1 N w k Ts = true → ∀ i, k ≤ i → i < k + Ts.length →
    ∃ T, stepOk L1 N w (gr L0 i) T = true
  | [], k, _, i, h1, h2 => by simp at h2; omega
  | T :: Ts, k, h, i, h1, h2 => by
    simp only [levelOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h'
    · exact ⟨T, h.1⟩
    · exact levelOk_sound Ts (k + 1) h.2 i h' (by simp at h2; omega)

/-! ### The graphs -/

open Classical in
/-- Maximum degree three and no cycle of length three or four. -/
structure Sparse (G : SimpleGraph (Fin 11)) : Prop where
  deg : ∀ i, (Finset.univ.filter fun j => G.Adj i j).card ≤ 3
  tri : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i
  quad : ∀ i j k l, i ≠ k → j ≠ l → G.Adj i j → G.Adj j k → G.Adj k l → ¬G.Adj l i

/-- `es` is the graph `G`, after the renaming `e`. -/
def Rep (G : SimpleGraph (Fin 11)) (e : Equiv.Perm (Fin 11)) (es : List ℕ) : Prop := ∀ i j : Fin 11, G.Adj (e i) (e j) ↔ AdjL es i j

open Classical in
/-- The number of ordered pairs of neighbours. -/
noncomputable def ends (G : SimpleGraph (Fin 11)) : ℕ := (Finset.univ.filter fun p : Fin 11 × Fin 11 => G.Adj p.1 p.2).card

open Classical in
theorem sum_deg {es : List ℕ} (h : ∀ c ∈ es, c / 11 < c % 11 ∧ c < 121) : ∑ i : Fin 11, deg es i = 2 * es.length := by
  induction es with
  | nil => simp [deg]
  | cons c es ih =>
    have hc := h c (by simp)
    have e : ∀ i : Fin 11, deg (c :: es) i = (if (⟨c / 11, by omega⟩ : Fin 11) = i then 1 else 0) + (if (⟨c % 11, by omega⟩ : Fin 11) = i then 1 else 0)
        + deg es i := fun i => by
      rw [deg]
      congr 1
      have e1 : (⟨c / 11, by omega⟩ : Fin 11) = i ↔ c / 11 = i := by rw [Fin.ext_iff]
      have e2 : (⟨c % 11, by omega⟩ : Fin 11) = i ↔ c % 11 = i := by rw [Fin.ext_iff]
      rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
      by_cases h1 : c / 11 = i <;> by_cases h2 : c % 11 = i
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · have : (Nat.beq (c / 11) i || Nat.beq (c % 11) i) = false := by
          rw [← Bool.not_eq_true]; simp [Nat.beq_eq, h1, h2]
        simp [this, h1, h2]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib, ih fun c hc => h c (by simp [hc])]
    simp; omega

open Classical in
theorem card_pairs {es : List ℕ} (C : Codes es) : (Finset.univ.filter fun p : Fin 11 × Fin 11 => AdjL es p.1 p.2).card = 2 * es.length := by
  rw [← sum_deg C.lt, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deg_card C i, Finset.card_filter]

open Classical in
/-- The renaming does not change the number of ends. -/
theorem ends_perm (G : SimpleGraph (Fin 11)) (e : Equiv.Perm (Fin 11)) :
    (Finset.univ.filter fun p : Fin 11 × Fin 11 => G.Adj (e p.1) (e p.2)).card = ends G := by
  refine Finset.card_bij' (fun p _ => (e p.1, e p.2)) (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_ ?_ <;> simp

/-- A graph contained in `G` with as many edges is `G`. -/
theorem rep_of_le {G : SimpleGraph (Fin 11)} {e : Equiv.Perm (Fin 11)} {es : List ℕ} (C : Codes es) (h : ∀ i j : Fin 11, AdjL es i j → G.Adj (e i) (e j))
    (hc : ends G = 2 * es.length) : Rep G e es := by
  classical
  have h1 := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun p : Fin 11 × Fin 11 => AdjL es p.1 p.2)
    (t := Finset.univ.filter fun p : Fin 11 × Fin 11 => G.Adj (e p.1) (e p.2)) (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact h _ _ hp) (by rw [ends_perm, card_pairs C, hc])
  intro i j
  have := Finset.ext_iff.1 h1 (i, j)
  simpa using this.symm

/-- One edge removed. -/
theorem ends_delete {G : SimpleGraph (Fin 11)} {u v : Fin 11} (h : G.Adj u v) : ends (G.deleteEdges {s(u, v)}) + 2 = ends G := by
  classical
  have e : (Finset.univ.filter fun p : Fin 11 × Fin 11 => G.Adj p.1 p.2) =
      (Finset.univ.filter fun p : Fin 11 × Fin 11 => (G.deleteEdges {s(u, v)}).Adj p.1 p.2) ∪ {(u, v), (v, u)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h'; tauto
    · rintro (h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h'.1, h, h.symm]
  unfold ends
  rw [e, Finset.card_union_of_disjoint, Finset.card_pair fun e => h.ne (by simpa using congrArg Prod.fst e)]
  · congr!
  refine Finset.disjoint_left.2 fun p hp hq => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact hp.2 rfl
  · exact hp.2 Sym2.eq_swap

theorem Sparse.mono {G G' : SimpleGraph (Fin 11)} (h : Sparse G) (hG : ∀ i j, G'.Adj i j → G.Adj i j) : Sparse G' := by
  classical
  refine ⟨fun i => le_trans (Finset.card_le_card fun j hj => ?_) (h.deg i), fun i j k a b c => h.tri i j k (hG _ _ a) (hG _ _ b) (hG _ _ c),
    fun i j k l a b c d e f => h.quad i j k l a b (hG _ _ c) (hG _ _ d) (hG _ _ e) (hG _ _ f)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hG _ _ hj

/-- **One more edge.** -/
theorem extend {L N w : ℕ} {es : List ℕ} {G : SimpleGraph (Fin 11)} (hG : Sparse G) (C : Codes es) (C1 : ∀ i < N, Codes (dec (w + 1) (gr L i)))
    {T : ℕ} (h : addA (mat es 0) L N w (full es 11 0) 11 T = true) (hw : ends G = 2 * (w + 1)) {u v : Fin 11} (huv : G.Adj u v)
    {e : Equiv.Perm (Fin 11)} (R : Rep (G.deleteEdges {s(u, v)}) e es) (hlt : e.symm u < e.symm v) :
    ∃ i < N, ∃ e, Rep G e (dec (w + 1) (gr L i)) := by
  classical
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  rw [e.symm_apply_apply, e.symm_apply_apply] at hlt
  have g0 : ∀ i j : Fin 11, AdjL es i j → G.Adj (e i) (e j) := fun i j hij => ((R i j).2 hij).1
  have nab : ¬AdjL es a b := fun hh => by
    have := ((R a b).2 hh); rw [SimpleGraph.deleteEdges_adj] at this; exact this.2 rfl
  have degs : ∀ a b : Fin 11, G.Adj (e a) (e b) → ¬AdjL es a b → (full es 11 0).testBit a = false := fun a b hab nab => by
    by_contra hn
    rw [Bool.not_eq_false, full_sound] at hn
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hn
    have h1 := hn.2
    rw [deg_card C a] at h1
    have h2 : insert (e b) ((Finset.univ.filter fun j : Fin 11 => AdjL es a j).image e) ⊆ Finset.univ.filter fun j => G.Adj (e a) j := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | ⟨i, hi, rfl⟩
      exacts [hab, g0 _ _ hi]
    have h3 := (Finset.card_le_card h2).trans (hG.deg (e a))
    rw [Finset.card_insert_of_notMem (by simpa using nab), Finset.card_image_of_injective _ e.injective] at h3
    omega
  have n1 : ∀ j : Fin 11, (nbs (mat es 0) (1 <<< (a : ℕ)) 11 0).testBit j = true ↔ AdjL es a j := fun j => by
    rw [nbs_mat C]
    simp only [testBit_one_shift, decide_eq_true_eq]
    exact ⟨fun ⟨i, _, h1, _, h2⟩ => h1 ▸ h2, fun h => ⟨a, a.2, rfl, j.2, h⟩⟩
  have n2 : ∀ j : ℕ, (nbs (mat es 0) (nbs (mat es 0) (1 <<< (a : ℕ)) 11 0) 11 0).testBit j = true → ∃ i : Fin 11, AdjL es a i ∧ AdjL es i j := fun j hj => by
    obtain ⟨i, hi, h1, _, h2⟩ := (nbs_mat C _ _).1 hj
    exact ⟨⟨i, hi⟩, (n1 ⟨i, hi⟩).1 h1, h2⟩
  obtain ⟨i, hi, p, hp, hm⟩ := addA_sound 11 T h a a.2 (degs a b huv nab) b b.2 hlt
    (by by_contra hn; exact nab ((n1 b).1 (by simpa using hn)))
    (by
      by_contra hn
      obtain ⟨i, h1, h2⟩ := n2 b (by simpa using hn)
      exact hG.tri _ _ _ (g0 _ _ h1) (g0 _ _ h2) huv.symm)
    (by
      by_contra hn
      obtain ⟨j, hj, h1, _, h2⟩ := (nbs_mat C _ _).1 (by simpa using hn)
      obtain ⟨i, h3, h4⟩ := n2 j h1
      have h4 : AdjL es i (⟨j, hj⟩ : Fin 11) := h4
      have h2 : AdjL es (⟨j, hj⟩ : Fin 11) b := h2
      refine hG.quad (e a) (e i) (e ⟨j, hj⟩) (e b) (fun h => ?_) (fun h => ?_) (g0 _ _ h3) (g0 _ _ h4) (g0 _ _ h2) huv.symm
      · exact nab (e.injective h ▸ h2)
      · exact nab (e.injective h ▸ h3))
    (degs b a huv.symm fun h => nab h.symm)
  obtain ⟨p1, p2⟩ := isPerm_sound p 11 0 hp
  let f : Fin 11 → Fin 11 := fun i => ⟨pdig p i, (p1 i i.2).1⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 fun i j hij => Fin.ext (p2 i i.2 j j.2 (by simpa [f] using hij))
  refine ⟨i, hi, (Equiv.ofBijective f hf).trans e, rep_of_le (C1 i hi) ?_ (by rw [dec_length, hw])⟩
  have key : ∀ i' j' : Fin 11, 11 * (i' : ℕ) + j' ∈ dec (w + 1) (gr L i) → G.Adj (e (f i')) (e (f j')) := fun i' j' hc => by
    have h1 := maps_sound _ _ _ _ hm _ hc
    rw [show (11 * (i' : ℕ) + j') / 11 = i' by omega, show (11 * (i' : ℕ) + j') % 11 = j' by omega] at h1
    change Nat.testBit _ (11 * (f i' : ℕ) + (f j' : ℕ)) = true at h1
    rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      mat_sound _ _ (fun c hc => (C.lt c hc).2) _ _ (f i').2 (f j').2] at h1
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h1
    rcases h1 with (h1 | h1) | h1
    · exact g0 _ _ h1
    · obtain ⟨e1, e2⟩ := code_inj b.2 (f j').2 h1
      rw [← Fin.ext e1, ← Fin.ext e2]; exact huv
    · obtain ⟨e1, e2⟩ := code_inj a.2 (f j').2 h1
      rw [← Fin.ext e1, ← Fin.ext e2]; exact huv.symm
  rintro i' j' (hc | hc)
  exacts [key _ _ hc, (key _ _ hc).symm]

/-- The property of a level: all graphs with `w` edges are listed. -/
def Complete (L N w : ℕ) : Prop := ∀ G, Sparse G → ends G = 2 * w → ∃ i < N, ∃ e, Rep G e (dec w (gr L i))

/-- **From one level to the next.** -/
theorem level_complete {L0 L1 N0 N w : ℕ} (h : ∀ i < N0, ∃ T, stepOk L1 N w (gr L0 i) T = true) (c0 : codesOk L0 w N0 = true)
    (c1 : codesOk L1 (w + 1) N = true) (H : Complete L0 N0 w) : Complete L1 N (w + 1) := by
  classical
  intro G hG hw
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.1 (show 0 < ends G by omega)
  have huv : G.Adj u v := by simpa using huv
  have h1 := ends_delete huv
  obtain ⟨i, hi, e, R⟩ := H (G.deleteEdges {s(u, v)}) (hG.mono fun _ _ h => ((SimpleGraph.deleteEdges_adj ..).1 h).1) (show ends (G.deleteEdges {s(u, v)}) = 2 * w by omega)
  obtain ⟨T, hT⟩ := h i hi
  simp only [stepOk, force_eq] at hT
  have C := codesOk_sound _ c0 i hi
  have C1 := codesOk_sound _ c1
  rcases lt_trichotomy (e.symm u) (e.symm v) with hl | hl | hl
  · exact extend hG C C1 hT hw huv R hl
  · exact absurd (e.symm.injective hl) huv.ne
  · exact extend hG C C1 hT hw huv.symm (by rwa [Sym2.eq_swap]) hl

theorem complete_zero : Complete 0 1 0 := by
  classical
  intro G _ h
  refine ⟨0, by norm_num, Equiv.refl _, fun i j => ⟨fun hij => ?_, fun h => by simp [AdjL, dec] at h⟩⟩
  have : (i, j) ∈ Finset.univ.filter fun p : Fin 11 × Fin 11 => G.Adj p.1 p.2 := by simpa using hij
  unfold ends at h
  rw [mul_zero, Finset.card_eq_zero] at h
  rw [h] at this; simp at this

end ElevenThrough28
