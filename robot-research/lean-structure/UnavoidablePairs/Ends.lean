import UnavoidablePairs.Goals

/-! # What `goal` and `goal9` prove about the outsiders -/

open Classical

namespace UnavoidablePairs

open EightOutsiders (tb tb_eq force force_eq)

variable {V : Type}

/-- The remaining vertices can be placed, given those in `K`, with `n` triangle steps; `un` = vertices without support.  A vertex with two placed
neighbours (or one, and a support) costs nothing; a triangle of unplaced vertices, each with a support or a placed neighbour, costs one step. -/
inductive Placed (h : ℕ) (adj : ℕ → ℕ → Prop) (un : ℕ → Prop) : ℕ → Set ℕ → Prop
  | done (n : ℕ) (K : Set ℕ) : (∀ i < h, i ∈ K) → Placed h adj un n K
  | cross (n : ℕ) (K : Set ℕ) (i j : ℕ) : adj i j → j ∈ K → (¬un i ∨ ∃ k, k ≠ j ∧ adj i k ∧ k ∈ K) → Placed h adj un n (insert i K) → Placed h adj un n K
  | triangle (n : ℕ) (K : Set ℕ) (a b c : ℕ) : adj a b → adj a c → adj b c → a ∉ K → b ∉ K → c ∉ K → (¬un a ∨ ∃ k, adj a k ∧ k ∈ K) →
      (¬un b ∨ ∃ k, adj b k ∧ k ∈ K) → (¬un c ∨ ∃ k, adj c k ∧ k ∈ K) → Placed h adj un n (insert a (insert b (insert c K))) → Placed h adj un (n + 1) K

/-- The set of a number. -/
def st (K : ℕ) : Set ℕ := {i | K.testBit i = true}

lemma testBit_pw {i v : ℕ} : (pw i).testBit v = true ↔ v = i := by
  change (1 <<< i).testBit v = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

lemma testBit_lor {a b v : ℕ} : (Nat.lor a b).testBit v = true ↔ a.testBit v = true ∨ b.testBit v = true := by
  change (a ||| b).testBit v = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

lemma st_add (K i : ℕ) : st (Nat.lor K (pw i)) = insert i (st K) := by
  ext v
  simp only [st, Set.mem_ofPred_eq, testBit_lor, testBit_pw, Set.mem_insert_iff]
  exact or_comm

lemma st_add3 (K a b c : ℕ) : st (Nat.lor K (Nat.lor (pw a) (Nat.lor (pw b) (pw c)))) = insert a (insert b (insert c (st K))) := by
  ext v
  simp only [st, Set.mem_ofPred_eq, testBit_lor, testBit_pw, Set.mem_insert_iff]
  tauto

lemma two_bits {x : ℕ} (h : (Nat.land x (Nat.pred x)).beq 0 = false) : ∃ j k, j ≠ k ∧ x.testBit j = true ∧ x.testBit k = true := by
  have h0 : x &&& (x - 1) ≠ 0 := by
    intro e
    have : (Nat.land x (Nat.pred x)) = 0 := e
    rw [this] at h; exact absurd h (by decide)
  obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero h0
  rw [Nat.testBit_and, Bool.and_eq_true] at hy
  by_contra hc
  push Not at hc
  have e : x = 2 ^ y := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow]
    by_cases hi : y = i
    · subst hi; simp [hy.1]
    · simp only [hi, decide_false]
      cases e : x.testBit i
      · rfl
      · exact absurd e (by simpa using hc y i hi hy.1)
  rw [e, Nat.testBit_two_pow_sub_one] at hy
  simp at hy

section
variable {h r T0 : ℕ} {vs : List ℕ} {adj mr : ℕ → ℕ → Prop} {sp : ℕ → Option V} {Q : Set V} {F : Set (Set V)} {A N M : ℕ} {SL : List ℕ}
variable (H : Sem h T0 adj mr) (hv : ∀ i, i ∈ vs ↔ i < h) (hS : State adj mr A N M SL)
include H hv hS

lemma full_iff (hf : full vs A N = true) {i j : ℕ} (hi : i < h) (hj : j < h) : bit A i j = true ↔ adj i j := by
  refine ⟨hS.edge _ _ (H.lt16 hj), fun ha => ?_⟩
  simp only [full, List.all_eq_true, Bool.or_eq_true, hv] at hf
  rcases hf i hi j hj with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h] at ha; exact absurd ha (H.irr _)
  · exact h
  · exact absurd ha (hS.non _ _ (H.lt16 hj) h)

omit H hv in
lemma grow_sound {w n : ℕ} : ∀ (l : List ℕ) (K : ℕ), Placed h adj (fun i => w.testBit i = true) n (st (grow A w l K)) →
    Placed h adj (fun i => w.testBit i = true) n (st K)
  | [], K, hp => hp
  | i :: l, K, hp => by
    rw [grow] at hp
    have hp := grow_sound l _ hp
    cases e : (meet (row A i) K && (!tb w i || meet (Nat.land (row A i) K) (Nat.pred (Nat.land (row A i) K))))
    · rw [e] at hp; exact hp
    · rw [e, Bool.cond_true, st_add] at hp
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', tb_eq] at e
      obtain ⟨e1, e2⟩ := e
      obtain ⟨j, hj1, hj2⟩ := meet_iff.1 e1
      rw [row_bit] at hj1
      rcases e2 with e2 | e2
      · exact Placed.cross n _ i j (hS.edge _ _ hj1.1 hj1.2) hj2 (.inl (by rw [e2]; decide)) hp
      · rw [meet, Bool.not_eq_true'] at e2
        obtain ⟨j, k, jk, b1, b2⟩ := two_bits e2
        have key : ∀ j, (Nat.land (row A i) K).testBit j = true → adj i j ∧ K.testBit j = true := by
          intro j hj
          have hj : (row A i &&& K).testBit j = true := hj
          rw [Nat.testBit_and, Bool.and_eq_true, row_bit] at hj
          exact ⟨hS.edge _ _ hj.1.1 hj.1.2, hj.2⟩
        exact Placed.cross n _ i j (key j b1).1 (key j b1).2 (.inr ⟨k, jk.symm, (key k b2).1, (key k b2).2⟩) hp

omit H hv in
lemma close_sound {w n : ℕ} : ∀ (m K : ℕ), Placed h adj (fun i => w.testBit i = true) n (st (close vs A w m K)) →
    Placed h adj (fun i => w.testBit i = true) n (st K)
  | 0, K, hp => hp
  | m + 1, K, hp => grow_sound hS _ _ (close_sound m _ hp)

lemma steps_sound {w : ℕ} : ∀ (n K : ℕ), steps vs A w n K = true → Placed h adj (fun i => w.testBit i = true) n (st K)
  | 0, K, hp => .done _ _ fun i hi => by
      rw [steps, List.all_eq_true] at hp
      have := hp i ((hv i).2 hi)
      rwa [tb_eq] at this
  | n + 1, K, hp => by
    rw [steps, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · refine .done _ _ fun i hi => ?_
      rw [List.all_eq_true] at hp
      have := hp i ((hv i).2 hi)
      rwa [tb_eq] at this
    · simp only [List.any_eq_true, Bool.and_eq_true, hv] at hp
      obtain ⟨a, ha, ra, b, hb, ⟨ab, rb⟩, c, hc, ⟨⟨⟨ac, bc⟩, rc⟩, hs⟩⟩ := hp
      have hs := close_sound hS _ _ (steps_sound n _ hs)
      rw [st_add3] at hs
      have key : ∀ a, ready A w K a = true → a ∉ st K ∧ (¬w.testBit a = true ∨ ∃ k, adj a k ∧ k ∈ st K) := by
        intro a ra
        simp only [ready, tb_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ra
        refine ⟨by rw [st, Set.mem_ofPred_eq, ra.1]; decide, ra.2.imp (fun h => by rw [h]; decide) fun h => ?_⟩
        obtain ⟨k, k1, k2⟩ := meet_iff.1 h
        rw [row_bit] at k1
        exact ⟨k, hS.edge _ _ k1.1 k1.2, k2⟩
      exact .triangle n _ a b c (hS.edge _ _ (H.lt16 hb) ab) (hS.edge _ _ (H.lt16 hc) ac) (hS.edge _ _ (H.lt16 hc) bc)
        (key a ra).1 (key b rb).1 (key c rc).1 (key a ra).2 (key b rb).2 (key c rc).2 hs

omit H hv hS in
lemma st_zero : st 0 = ∅ := by ext i; simp [st]

lemma allM_sound {f : ℕ → Bool} (hf : allM vs M f = true) {i j : ℕ} (hij : mr i j) (hlt : i < j) : f (Nat.lor (pw i) (pw j)) = true := by
  simp only [allM, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hv, Nat.ble_eq] at hf
  rcases hf i (H.lt _ _ (H.madj _ _ hij)) j (H.lt' (H.madj _ _ hij)) with (h | h) | h
  · rw [hS.all _ _ hij] at h; cases h
  · omega
  · exact h

variable (hF : Fam h adj mr sp Q F r)
include hF

omit H in
lemma free_of (hf : full vs A N = true) (H : Sem h T0 adj mr) {v : ℕ} (hvh : v < h) (hn : sp v = none)
    (h3 : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj v a ∧ adj v b ∧ adj v c) : free vs A M v = true := by
  obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := h3
  simp only [free, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', hv, Nat.ble_eq]
  constructor
  · intro j hj
    rw [Bool.eq_false_iff]
    intro hm
    obtain ⟨q, hq⟩ := hF.sup _ _ (hS.mat _ _ (H.lt16 hj) hm)
    rw [hn] at hq; cases hq
  · have key : ∀ a, adj v a → a ∈ vs.filter (bit A v) := fun a ha =>
      List.mem_filter.2 ⟨(hv a).2 (H.lt' ha), (full_iff H hv hS hf hvh (H.lt' ha)).2 ha⟩
    have : ({a, b, c} : Finset ℕ) ⊆ (vs.filter (bit A v)).toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset]
      rcases hz with rfl | rfl | rfl
      exacts [key _ ha, key _ hb, key _ hc]
    have h1 := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at h1
    exact h1.trans (List.toFinset_card_le _)

/-- What a true test `goal` says. -/
structure Good (h : ℕ) (adj mr : ℕ → ℕ → Prop) (sp : ℕ → Option V) (Q : Set V) (F : Set (Set V)) : Prop where
  six : h = 6 → 8 ≤ (unavoidablePairs Q F).encard ∧ TwoDisjoint Q F
  seven : h = 7 → 4 ≤ (unavoidablePairs Q F).encard ∧ TwoDisjoint Q F
  eight : h = 8 → 1 ≤ (unavoidablePairs Q F).encard ∧ ((unavoidablePairs Q F).encard = 1 → ∃ s ∈ names, mr (s.getD 1 0) (s.getD 5 0) ∧
    mr (s.getD 3 0) (s.getD 6 0) ∧ ∀ i < 8, ∀ j < 8, (adj (s.getD i 0) (s.getD j 0) ↔ inShape i j = true))
  unselected : ∀ i j, mr i j → i < j → Never sp F (Nat.lor (pw i) (pw j)) → h = 8 ∧ 5 ≤ (unavoidablePairs Q F).encard ∧ TwoDisjoint Q F
  only : ∀ i j i' j', mr i j → i < j → mr i' j' → i' < j' → Never sp F (Nat.lor (pw i) (pw j)) → Never sp F (Nat.lor (pw i') (pw j')) → i = i' ∧ j = j'
  bare : ∀ v < h, sp v = none → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj v a ∧ adj v b ∧ adj v c) →
    h = 8 ∧ Placed h adj (fun i => i = v) 2 ∅ ∧ ∀ u < h, sp u = none → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj u a ∧ adj u b ∧ adj u c) → u = v
  placed : Placed h adj (fun _ => False) (if h = 7 then 1 else 2) ∅

theorem goal_sound (hr : r = 1) (h68 : 6 ≤ h ∧ h ≤ 8) (hg : goal h vs A N M SL = true) : Good h adj mr sp Q F := by
  subst hr
  rw [goal, Bool.or_eq_true] at hg
  replace hg := hg.resolve_left fun hs => small_false H hF hS never_zero hs
  simp only [Bool.and_eq_true, forceB_eq] at hg
  obtain ⟨⟨⟨⟨hf, hb, hst⟩, htwo⟩, hfree⟩, hsteps⟩ := hg
  have pw0 : ∀ v, sp v = none → Never sp F (pw v) := by
    intro v hn i q hi hq
    rw [testBit_pw] at hi; subst hi
    rw [hn] at hq; cases hq
  have P0 := fun p (hp : p ∈ pairs 0 SL) => pairs_sound H hF hS le_rfl never_zero hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    unfold base at hb
    obtain ⟨d, hd, hk⟩ := withD_sound H hv hF hS le_rfl never_zero hb
    rw [Bool.and_eq_true] at hk
    exact ⟨enough_sound hd P0 hk.1, disj_sound hd P0 hk.2⟩
  · rintro rfl
    unfold base at hb
    obtain ⟨d, hd, hk⟩ := withD_sound H hv hF hS le_rfl never_zero hb
    rw [Bool.and_eq_true] at hk
    exact ⟨enough_sound hd P0 hk.1, disj_sound hd P0 hk.2⟩
  · rintro rfl
    replace hb : (withD (confT vs A M) 0 SL (fun d => enough d 2 (pairs 0 SL)) || (Nat.ble 1 (pairs 0 SL).length && shape vs A M)) = true := hb
    rw [Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with hb | ⟨h1, h2⟩
    · obtain ⟨d, hd, hk⟩ := withD_sound H hv hF hS le_rfl never_zero hb
      have h2 : ((2 : ℕ) : ℕ∞) ≤ _ := enough_sound hd P0 hk
      refine ⟨le_trans (by norm_num) h2, fun e => ?_⟩
      rw [e] at h2; exact absurd h2 (by norm_num)
    · constructor
      · cases hP : pairs 0 SL with
        | nil => rw [hP] at h1; exact absurd h1 (by decide)
        | cons p l =>
          obtain ⟨⟨a, b, _, _, aQ, bQ, ne, un⟩, _⟩ := P0 p (by rw [hP]; exact List.mem_cons_self)
          rw [Set.one_le_encard_iff_nonempty]
          exact ⟨s(a, b), a, aQ, b, bQ, ne, un, rfl⟩
      · intro _
        simp only [shape, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, hv] at h2
        obtain ⟨s, hs, ⟨m1, m2⟩, h3⟩ := h2
        have lt : ∀ s ∈ names, ∀ i < 8, s.getD i 0 < 8 := by decide
        refine ⟨s, hs, hS.mat _ _ (H.lt16 (lt s hs 5 (by norm_num))) m1, hS.mat _ _ (H.lt16 (lt s hs 6 (by norm_num))) m2, fun i hi j hj => ?_⟩
        rw [← full_iff H hv hS hf (lt s hs i hi) (lt s hs j hj)]
        have := h3 i hi j hj
        revert this
        cases bit A (s.getD i 0) (s.getD j 0) <;> cases inShape i j <;> simp
  · intro i j hij hlt hn
    have := allM_sound H hv hS hst hij hlt
    rw [strong, Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with h | ⟨h8, h⟩
    · exact (small_false H hF hS hn h).elim
    · obtain ⟨d, hd, hk⟩ := withD_sound H hv hF hS le_rfl hn h
      rw [Bool.and_eq_true] at hk
      have P := fun p (hp : p ∈ pairs (Nat.lor (pw i) (pw j)) SL) => pairs_sound H hF hS le_rfl hn hp
      exact ⟨Nat.eq_of_beq_eq_true h8, enough_sound hd P hk.1, disj_sound hd P hk.2⟩
  · intro i j i' j' hij hlt hij' hlt' hn hn'
    have := allM_sound H hv hS (allM_sound H hv hS htwo hij hlt) hij' hlt'
    rw [Bool.or_eq_true] at this
    rcases this with h | h
    · have e := Nat.eq_of_beq_eq_true h
      have key : ∀ v, (v = i ∨ v = j) ↔ (v = i' ∨ v = j') := fun v => by
        rw [← testBit_pw, ← testBit_pw (i := j), ← testBit_lor, e, testBit_lor, testBit_pw, testBit_pw]
      have a1 := (key i).1 (.inl rfl)
      have a2 := (key j).1 (.inr rfl)
      omega
    · refine (small_false H hF hS ?_ h).elim
      intro k q hk hq
      rw [testBit_lor] at hk
      exact hk.elim (fun h => hn k q h hq) fun h => hn' k q h hq
  · intro v hvh hn h3
    have fr := free_of hv hS hF hf H hvh hn h3
    rw [List.all_eq_true] at hfree
    have := hfree v ((hv v).2 hvh)
    rw [fr] at this
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with h | ⟨⟨h8, hs⟩, hu⟩
    · exact (small_false H hF hS (pw0 v hn) h).elim
    · have key : ∀ u v, u < v → v < h → sp u = none → sp v = none → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj u a ∧ adj u b ∧ adj u c) →
          (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj v a ∧ adj v b ∧ adj v c) → False := by
        intro u v uv hvh nu nv h3u h3v
        have := hfree v ((hv v).2 hvh)
        rw [free_of hv hS hF hf H hvh nv h3v] at this
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
        rcases this with h | ⟨_, hu⟩
        · exact small_false H hF hS (pw0 v nv) h
        · rw [List.all_eq_true] at hu
          have := hu u ((hv u).2 (uv.trans hvh))
          rw [free_of hv hS hF hf H (uv.trans hvh) nu h3u] at this
          simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, Nat.ble_eq] at this
          rcases this with h | h
          · omega
          · refine small_false H hF hS ?_ h
            intro k q hk hq
            rw [testBit_lor] at hk
            exact hk.elim (fun h => pw0 u nu k q h hq) fun h => pw0 v nv k q h hq
      refine ⟨Nat.eq_of_beq_eq_true h8, ?_, fun u hu nu h3u => ?_⟩
      · have := steps_sound H hv hS 2 0 hs
        rw [st_zero] at this
        have e : (fun i => (pw v).testBit i = true) = fun i => i = v := by funext i; exact propext testBit_pw
        rwa [e] at this
      · by_contra ne
        rcases lt_or_gt_of_ne ne with hlt | hlt
        · exact key u v hlt hvh nu hn h3u h3
        · exact key v u hlt hu hn nu h3 h3u
  · have := steps_sound H hv hS _ 0 hsteps
    rw [st_zero] at this
    have e : (fun i => (0 : ℕ).testBit i = true) = fun _ => False := by funext i; simp
    rw [e] at this
    by_cases h7 : h = 7
    · subst h7; exact this
    · have e2 : h.beq 7 = false := by
        rw [Bool.eq_false_iff]; exact fun hh => h7 (Nat.eq_of_beq_eq_true hh)
      rw [e2] at this
      rw [ite_eq_right h7]; exact this

end

end UnavoidablePairs
