import ExcludedRows.FirstRuns
import ExcludedRows.SecondChecks
import ExcludedRows.Statement

/-!
# The two lines
-/

namespace ExcludedRows

open Classical TriangleRules SinksCandidates BlockedCandidates TwentyFiveExtra
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (surplus ex OfType)
open ElevenThrough28 (deg dec gr lv6 lv7)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

theorem line2_none (hS : SavingsTable) (hB : PairedMarks 131713) (S : System x G T) (L : Lab T line2 B ct) (hE : numExtra G T = 24) : ends G T ∉ rows2 := by
  intro h
  obtain ⟨c1, c2, c3, c4, c5⟩ := line2_checks
  obtain ⟨c6, c7, c9⟩ := line2_checks'
  have key : ∀ P < 3, ends G T = (P + 4, 0) → False := fun P hP e => by
    have := rows_out hS hB S L hE (congrArg Prod.snd e) (congrArg Prod.fst e) (by omega) c1 c2 c3 rfl c4 c5 c6 c7
      (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)))) c9 (os2_ok P hP) (rows2_ok P hP) (fun r hr => ⟨9, run2 r hr⟩)
      (Or.inr (by decide))
    exact absurd this.1 (by decide)
  simp only [rows2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  exacts [key 0 (by norm_num) h, key 1 (by norm_num) h, key 2 (by norm_num) h]

theorem line1_exc (hS : SavingsTable) (hB : PairedMarks 131713) (S : System x G T) (L : Lab T line1 B ct) (hE : numExtra G T = 24) (h : ends G T ∈ rows1) :
    exc1 (ends G T).1 (ends G T).2 (line1.map fun c => ex G T (ct c)) (sums line1 xs1 ((List.range 12).map fun i => ones G T (B i))) = true ∧
    ∃ P, (List.range 12).map (fun i => ones G T (B i)) ∈ spl (capK line1) P ∧ (ends G T).1 + (ends G T).2 = P + 4 := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := line1_checks
  obtain ⟨c6, c7, c9, c13⟩ := line1_checks'
  have key : ∀ P < 5, ∀ M H, M + H = P + 4 → rowOk line1 ps1 rs1 M H (exc1 M H) (os1 P) = true → ends G T = (M, H) →
      exc1 (ends G T).1 (ends G T).2 (line1.map fun c => ex G T (ct c)) (sums line1 xs1 ((List.range 12).map fun i => ones G T (B i))) = true ∧
        ∃ P, (List.range 12).map (fun i => ones G T (B i)) ∈ spl (capK line1) P ∧ (ends G T).1 + (ends G T).2 = P + 4 := fun P hP M H s r e => by
    rw [e]
    have k := rows_out (exc := exc1 M H) (os := os1 P) (rs := rs1) (ls := ls1) (cr := cs1) (ch := ch1) (xs := xs1) (ps := ps1)
      hS hB S L hE (congrArg Prod.snd e) (congrArg Prod.fst e) s c1 c2 c3 rfl c4 c5 c6 c7
      (.cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)))) c9 (os1_ok P hP) r (fun r hr => ⟨11, run1 r hr⟩)
      (Or.inl ⟨c13, rfl⟩)
    exact ⟨k.1, P, k.2, s⟩
  simp only [rows1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h
  exacts [key 0 (by norm_num) 3 1 rfl row_3_1 h, key 0 (by norm_num) 4 0 rfl row_4_0 h, key 1 (by norm_num) 4 1 rfl row_4_1 h, key 1 (by norm_num) 5 0 rfl row_5_0 h,
    key 2 (by norm_num) 5 1 rfl row_5_1 h, key 2 (by norm_num) 6 0 rfl row_6_0 h, key 3 (by norm_num) 6 1 rfl row_6_1 h, key 3 (by norm_num) 7 0 rfl row_7_0 h,
    key 4 (by norm_num) 8 0 rfl row_8_0 h]

lemma code_eq (hL : Linear T) (hF : Flat T) (L : Lab T es B ct) {c i j : ℕ} (hc : c ∈ es) (h : OfType T (ct c) i j) (hij : j ≤ i) : i = ca es c ∧ j = cb es c := by
  have h' := L.type hL hF hc
  have le : cb es c ≤ ca es c := by unfold ca cb; omega
  have e1 := (SinksCandidates.most_eq h hij).symm.trans (SinksCandidates.most_eq h' le)
  have e2 := (ReflectedRepairs.Z_eq h).symm.trans (ReflectedRepairs.Z_eq h')
  omega

theorem line1_rest (hS : SavingsTable) (hB : PairedMarks 131713) (S : System x G T) (L : Lab T line1 B ct) (hE : numExtra G T = 24) (h : ends G T ∈ rows1) (F : FiveRing T)
    (hc : codes T = [0, 0, 2, 2, 2, 1]) : Rest G T := by
  obtain ⟨e, P, kP, hP⟩ := line1_exc hS hB S L hE h
  have hL := linear_of_embedding S.emb S.tri
  refine ⟨F, hc, ?_⟩
  unfold exc1 at e
  rw [Bool.or_eq_true] at e
  rcases e with e | e
  swap
  · right
    rw [Bool.and_eq_true, Nat.ble_eq] at e
    have en : (ends G T = (6, 1) ∨ ends G T = (7, 0) ∨ ends G T = (8, 0)) ∨ ends G T = (6, 0) := by
      have e1 := e.1
      simp only [rows1, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] at e1 ⊢ <;> revert e1 <;> decide
    have t3 : 3 ∈ (List.range 12).map fun i => ones G T (B i) := by
      have ok : tripleB P = true ∨ (ends G T = (6, 0) ∧ P = 2) := by
        rcases en with (h | h | h) | h <;> rw [h] at hP
        · exact Or.inl (by rw [show P = 3 by omega]; exact triple_ok.1)
        · exact Or.inl (by rw [show P = 3 by omega]; exact triple_ok.1)
        · exact Or.inl (by rw [show P = 4 by omega]; exact triple_ok.2)
        · exact Or.inr ⟨h, by omega⟩
      have ok : tripleB P = true := by
        rcases ok with ok | ⟨-, rfl⟩
        exacts [ok, triple_two]
      have := List.all_eq_true.1 ok _ kP
      rw [e.2] at this
      simpa using this
    obtain ⟨i, hi, e3⟩ := List.mem_map.1 t3
    refine ⟨en.resolve_right fun h => ?_, B i, L.mem i (List.mem_range.1 hi), e3⟩
    rw [h] at hP
    obtain rfl : P = 2 := by omega
    exact three_two _ kP t3
  left
  simp only [Bool.and_eq_true, List.all_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e2, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, q⟩, e1⟩ := e
  have e2 := Nat.eq_of_beq_eq_true e2
  have m0 := Nat.eq_of_beq_eq_true m0
  have m1 := Nat.eq_of_beq_eq_true m1
  have m6 := Nat.eq_of_beq_eq_true m6
  rw [Nat.ble_eq] at m2 m3 m4 m5
  change ex G T (ct 50) = 1 at m0
  change ex G T (ct 52) = 1 at m1
  change ex G T (ct 64) ≤ 2 at m2
  change ex G T (ct 75) ≤ 1 at m3
  change ex G T (ct 87) ≤ 2 at m4
  change ex G T (ct 98) ≤ 1 at m5
  change ex G T (ct 109) = 0 at m6
  have cs : ∀ c ∈ line1, ((ca line1 c = 1 ∧ cb line1 c = 1) → ex G T (ct c) = 1) ∧ (ca line1 c = 2 → ex G T (ct c) + cb line1 c ≤ 2) := by
    have t : ∀ c, (c = 50 → ca line1 c = 1) ∧ (c = 52 → ca line1 c = 1) ∧ (c = 64 → ca line1 c = 2 ∧ cb line1 c = 0) ∧ (c = 75 → ca line1 c = 2 ∧ cb line1 c = 1) ∧
        (c = 87 → ca line1 c = 2 ∧ cb line1 c = 0) ∧ (c = 98 → ca line1 c = 2 ∧ cb line1 c = 1) ∧ (c = 109 → ca line1 c = 2 ∧ cb line1 c = 2) := fun c => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> decide
    intro c hc
    obtain ⟨t0, t1, t2, t3, t4, t5, t6⟩ := t c
    simp only [line1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h
    · have := t0 h; subst h; exact ⟨fun _ => m0, fun k => by omega⟩
    · have := t1 h; subst h; exact ⟨fun _ => m1, fun k => by omega⟩
    · have := t2 h; subst h; exact ⟨fun k => by omega, fun k => by omega⟩
    · have := t3 h; subst h; exact ⟨fun k => by omega, fun k => by omega⟩
    · have := t4 h; subst h; exact ⟨fun k => by omega, fun k => by omega⟩
    · have := t5 h; subst h; exact ⟨fun k => by omega, fun k => by omega⟩
    · have := t6 h; subst h; exact ⟨fun k => by omega, fun k => by omega⟩
  have c11 : ∀ c ∈ line1, c = 50 ∨ c = 52 → ca line1 c = 1 ∧ cb line1 c = 1 := by
    intro c _ h; rcases h with rfl | rfl <;> decide
  have en : ends G T = (6, 0) ∨ ends G T = (7, 0) := by
    rw [Bool.or_eq_true, Bool.and_eq_true] at e1
    rcases e1 with e1 | e1
    · exact Or.inl (Prod.ext (Nat.eq_of_beq_eq_true e1.1) e2)
    · exact Or.inr (Prod.ext (Nat.eq_of_beq_eq_true e1) e2)
  refine ⟨en, fun v sv => ?_, fun t ht ⟨v, vt, sv, hv⟩ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := L.exists_code hL sv
    refine ⟨fun h => (cs c hc).1 ?_, fun j hj h => ?_⟩
    · have := code_eq hL S.flat L hc h le_rfl; exact ⟨this.1.symm, this.2.symm⟩
    · have := code_eq hL S.flat L hc h hj; rw [this.2]; exact (cs c hc).2 this.1.symm
  · obtain ⟨c, hc, rfl⟩ := L.exists_code hL sv
    have z : qn ((List.range 12).map fun i => ones G T (B i)) c = 0 := by
      have q2 : (ends G T = (6, 0)) → ∀ i ∈ [2, 3], Nat.beq ((sums line1 xs1 ((List.range 12).map fun i => ones G T (B i))).2.2.getD i 0) 0 = true := fun h6 => by
        rw [Bool.or_eq_true, Bool.and_eq_true] at e1
        rcases e1 with e1 | e1
        · exact List.all_eq_true.1 e1.2
        · have := Nat.eq_of_beq_eq_true e1; rw [h6] at this; exact absurd this (by decide)
      have n5 : c = 50 ∨ c = 52 → ends G T = (6, 0) := fun h5 => hv.resolve_right fun n => n (by
        have := L.type hL S.flat hc; rw [(c11 c hc h5).1, (c11 c hc h5).2] at this; exact this)
      simp only [line1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h | h | h | h <;> subst h
      · exact Nat.eq_of_beq_eq_true (q2 (n5 (Or.inl rfl)) 2 (by simp))
      · exact Nat.eq_of_beq_eq_true (q2 (n5 (Or.inr rfl)) 3 (by simp))
      · exact Nat.eq_of_beq_eq_true (q 6 (by simp))
      · exact Nat.eq_of_beq_eq_true (q 1 (by simp))
      · exact Nat.eq_of_beq_eq_true (q 5 (by simp))
      · exact Nat.eq_of_beq_eq_true (q 4 (by simp))
      · exact Nat.eq_of_beq_eq_true (q 0 (by simp))
    rw [← qq_eq S.flat L hc] at z
    unfold qq at z
    by_contra n
    exact absurd (mem_through.2 ⟨ht, vt⟩) fun k => (Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 z)) t (Finset.mem_filter.2 ⟨k, n⟩)

/-- Line 1 or line 2 with its labels. -/
theorem lab_of (hS : SavingsTable) (hB : PairedMarks 131713) (S : System x G T) (hE : numExtra G T = 24) (h : ends G T ∈ rows1 ∨ ends G T ∈ rows2)
    (h' : codes T = [0, 0, 2, 2, 2, 1] ∨ codes T = [0, 0, 1, 2, 4, 0]) :
    (codes T = [0, 0, 2, 2, 2, 1] ∧ ∃ B ct, Lab T line1 B ct) ∨ (codes T = [0, 0, 1, 2, 4, 0] ∧ ∃ B ct, Lab T line2 B ct) := by
  obtain ⟨i, hi, B, ct, L⟩ := graph_of S hE
  have hL := linear_of_embedding S.emb S.tri
  have ce := L.codes_eq hL S.flat
  have k := excluded_free hS hB S L (okA_all i hi) S.rays hE
  by_cases i0 : i = 0
  · subst i0
    exact Or.inl ⟨ce.trans codes1, B, ct, by rw [← line1_eq]; exact L⟩
  by_cases i9 : i = 9
  · subst i9
    exact Or.inr ⟨ce.trans codes2, B, ct, by rw [← line2_eq]; exact L⟩
  exfalso
  simp only [sk, beq_iff_eq, i0, i9, if_false, Bool.and_eq_true, Bool.or_eq_true, or_assoc] at k
  rcases k.1 with rfl | rfl | rfl
  · rw [ce, codes3.1] at h'; revert h'; decide
  · rw [ce, codes3.2.1] at h'; revert h'; decide
  · rw [ce, codes3.2.2] at h'; revert h'; decide

theorem only_rest_of (hS : SavingsTable) (hB : PairedMarks 131713) : OnlyRest := by
  intro V _ x G T S hE ⟨F, h⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases lab_of hS hB S hE (Or.inl h2) (Or.inl h1) with ⟨-, B, ct, L⟩ | ⟨k, -⟩
    · exact line1_rest hS hB S L hE h2 F h1
    · rw [h1] at k; exact absurd k (by decide)
  · rcases lab_of hS hB S hE (Or.inr h2) (Or.inr h1) with ⟨k, -⟩ | ⟨-, B, ct, L⟩
    · rw [h1] at k; exact absurd k (by decide)
    · exact (line2_none hS hB S L hE h2).elim

theorem line_two_of (hS : SavingsTable) (hB : PairedMarks 131713) : LineTwoExcluded := by
  intro V _ x G T S hE ⟨h1, h2⟩
  rcases lab_of hS hB S hE (Or.inr h2) (Or.inr h1) with ⟨k, -⟩ | ⟨-, B, ct, L⟩
  · rw [h1] at k; exact absurd k (by decide)
  · exact line2_none hS hB S L hE h2

end ExcludedRows
