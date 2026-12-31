import ElevenThrough28.Sound

/-!
# The soundness of the check of one graph
-/

namespace ElevenThrough28

open Finset

/-- The codes at the vertex `i`. -/
def at' (es : List ℕ) (i : ℕ) : List ℕ := es.filter fun c => c / 11 = i ∨ c % 11 = i

/-- The number of missing contacts of the vertex `i`. -/
noncomputable def mis (M : ℕ → ℕ → Prop) (i : ℕ) : ℕ := by classical exact ((range 11).filter (M i)).card

/-- The bases `i` and `j` may miss: they are different, have no common ray and no common neighbour. -/
structure Far (es : List ℕ) (i j : ℕ) : Prop where
  ne : i ≠ j
  nadj : ¬AdjL es i j
  ncom : ∀ a < 11, AdjL es i a → ¬AdjL es a j

/-- A system with eleven bases, as numbers: `es` the pairs of bases with a common centre; `m c`, `q c` the numbers of weak mates and of extra
partners of the centre `c`, `P c` its value in the budget; `M` the relation "no contact", `pr` the relation "extra pair". -/
structure Valid (es : List ℕ) (m q P : ℕ → ℕ) (M pr : ℕ → ℕ → Prop) : Prop where
  deg_le : ∀ i < 11, deg es i ≤ 3
  row : ∀ c ∈ es, (m c, q c, P c) ∈ rowsOf es c
  budget : 488280 * es.length + 73990 * (prs (range 11) M).card ≤ 1602085 + su es P +
    2860 * (su es (fun c => if zc es c + m c + q c ≤ 2 then 1 else 0) * (su es (fun c => if zc es c + m c + q c ≤ 2 then 1 else 0) - 1))
  symm : ∀ i j, M i j → M j i
  far : ∀ i j, M i j → Far es i j
  three : ∀ i < 11, deg es i = 3 → 13 ≤ mis M i + su (at' es i) fun c => zc es c + m c + q c
  two : ∀ i < 11, deg es i = 2 → ∃ mc qc, mc + qc ≤ 3 ∧ qc ≤ mc ∧
    su (at' es i) (fun c => zc es c + m c + q c) + mc + qc + need (su (at' es i) fun c => if m c + zc es c = 1 then 1 else 0)
      (su (at' es i) fun c => if m c + zc es c = 2 then 1 else 0) mc ≤ 10 ∧
    10 ≤ mis M i + su (at' es i) (fun c => zc es c + m c + q c) + mc + qc ∧
    (mc = 3 → es.length ≤ su (at' es i) fun c => zc es c + q c) ∧
    (mc = 2 → qc = 1 → ∃ c ∈ es, ¬(c / 11 = i ∨ c % 11 = i) ∧ zc es c + m c + q c ≤ 2 ∧ q c < m c)
  seven : ∀ S ⊆ range 11, (∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ S) → S.card = 7 →
    2 ≤ (prs S M).card + (es.filter fun c => c / 11 ∈ S ∧ c % 11 ∈ S).length
  eight : ∀ S ⊆ range 11, (∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ S) → S.card = 8 →
    (es.filter fun c => c / 11 ∈ S ∧ c % 11 ∈ S) = [] → 4 ≤ (prs S M).card
  nine : ∀ S ⊆ range 11, (∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ S) → S.card = 9 →
    (es.filter fun c => c / 11 ∈ S ∧ c % 11 ∈ S) = [] → 6 ≤ (prs S M).card
  pr_symm : ∀ c c', pr c c' → pr c' c
  pr_count : ∀ c ∈ es, q c = by classical exact (es.filter fun c' => pr c c').length
  pr_k : ∀ c ∈ es, ∀ c' ∈ es, pr c c' → (zc es c + m c + q c) + (zc es c' + m c' + q c') ≤ 7
  pr_far : ∀ c ∈ es, ∀ c' ∈ es, pr c c' →
    Far es (c / 11) (c' / 11) ∧ Far es (c / 11) (c' % 11) ∧ Far es (c % 11) (c' / 11) ∧ Far es (c % 11) (c' % 11)

/-! ### The numbers of missing contacts -/

theorem nbs_lt {A S : ℕ} : nbs A S 11 0 < 2 ^ 11 := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  rw [← Bool.not_eq_true, nbs_sound]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  rintro ⟨i, _, _, h, _⟩; omega

theorem allow_sound (A : ℕ) : ∀ (n acc : ℕ), n ≤ 11 → ∀ i j, j < 11 → ((allow A n acc).testBit (11 * i + j) = true ↔ acc.testBit (11 * i + j) = true ∨
    (i < n ∧ i ≠ j ∧ (nbs A (1 <<< i) 11 0).testBit j = false ∧ (nbs A (nbs A (1 <<< i) 11 0) 11 0).testBit j = false))
  | 0, acc, _, i, j, _ => by simp [allow]
  | n + 1, acc, hn, i, j, hj => by
    simp only [allow, force_eq]
    rw [allow_sound A n _ (by omega) i j hj, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    have hX : nbs A (1 <<< n) 11 0 ||| nbs A (nbs A (1 <<< n) 11 0) 11 0 ||| 1 <<< n < 2 ^ 11 :=
      Nat.or_lt_two_pow (Nat.or_lt_two_pow nbs_lt nbs_lt) (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [show 2047 - (nbs A (1 <<< n) 11 0 ||| nbs A (nbs A (1 <<< n) 11 0) 11 0 ||| 1 <<< n) = 2 ^ 11 - ((nbs A (1 <<< n) 11 0 ||| nbs A (nbs A (1 <<< n) 11 0) 11 0 ||| 1 <<< n) + 1) by omega,
      Nat.testBit_two_pow_sub_succ hX]
    simp only [Nat.testBit_or, testBit_one_shift, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, or_assoc]
    refine or_congr_right ?_
    constructor
    · rintro (⟨h1, h2, ⟨h3, h4⟩, h5⟩ | ⟨h1, h⟩)
      · obtain rfl : i = n := by omega
        rw [show 11 * i + j - 11 * i = j by omega] at h3 h4 h5
        exact ⟨by omega, h5, h3, h4⟩
      · exact ⟨by omega, h⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h' | rfl
      · exact Or.inr ⟨h', h2, h3, h4⟩
      · refine Or.inl ?_
        rw [show 11 * i + j - 11 * i = j by omega]
        exact ⟨by omega, hj, ⟨h3, h4⟩, h2⟩

theorem noTrans_sound {A S : ℕ} {g : List ℕ} : ∀ n, noTrans A S g n = true → ∀ i < n, deg g i = 3 → ∃ j, (nbs A (1 <<< i) 11 0).testBit j = true ∧ S.testBit j = false
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    intro hd
    simp only [noTrans, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact noTrans_sound n h.2 i h' hd
    · have h1 := h.1.resolve_left fun h => h hd
      by_contra! hn
      refine h1 (Nat.eq_of_testBit_eq fun j => ?_)
      rw [Nat.testBit_or]
      have := hn j
      cases h2 : (nbs A (1 <<< i) 11 0).testBit j <;> cases h3 : S.testBit j <;> simp_all

theorem card_eq (S : ℕ) : ∀ n acc, card S n acc = acc + ((range n).filter fun i => S.testBit i).card
  | 0, acc => by simp [card]
  | i + 1, acc => by
    unfold card
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [force_eq, card_eq S i, card_insert_of_notMem (by simp)]; omega
    · rw [card_eq S i]

theorem inside_eq (S : ℕ) : ∀ es acc, inside S es acc = acc + (es.filter fun c => S.testBit (c / 11) && S.testBit (c % 11)).length
  | [], acc => by simp [inside]
  | c :: es, acc => by
    unfold inside
    split_ifs with h
    · rw [force_eq, inside_eq S es, List.filter_cons, ite_eq_left h, List.length_cons]; omega
    · rw [inside_eq S es, List.filter_cons, ite_eq_right h]

theorem prs_filter (M : ℕ → ℕ → Prop) (W : ℕ → Prop) [DecidablePred W] [DecidablePred fun p : ℕ × ℕ => W p.1 ∧ W p.2] :
    (prs (range 11) M).filter (fun p => W p.1 ∧ W p.2) = prs ((range 11).filter W) M := by
  ext ⟨i, j⟩; simp only [prs, mem_filter, mem_product]; tauto

variable {es : List ℕ} {m q P : ℕ → ℕ} {M pr : ℕ → ℕ → Prop}

theorem amount_le (C : Codes es) (V : Valid es m q P M pr) (S : ℕ) :
    amount es (mat es 0) S ≤ (prs ((range 11).filter fun i => S.testBit i = true) M).card := by
  unfold amount
  split_ifs with h
  swap
  · exact Nat.zero_le _
  rw [force_eq, force_eq, card_eq, inside_eq, zero_add, zero_add]
  have hT : ∀ i < 11, deg es i = 3 → ∃ j < 11, AdjL es i j ∧ j ∉ (range 11).filter fun i => S.testBit i = true := fun i hi hd => by
    obtain ⟨j, h1, h2⟩ := noTrans_sound 11 h i hi hd
    obtain ⟨i', _, h3, h4, h5⟩ := (nbs_mat C _ _).1 h1
    rw [testBit_one_shift, decide_eq_true_eq] at h3
    exact ⟨j, h4, h3 ▸ h5, by simp [h2]⟩
  have e : (es.filter fun c => S.testBit (c / 11) && S.testBit (c % 11)) =
      es.filter fun c => c / 11 ∈ (range 11).filter (fun i => S.testBit i = true) ∧ c % 11 ∈ (range 11).filter fun i => S.testBit i = true := by
    refine List.filter_congr fun c hc => ?_
    have := C.lt c hc
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, mem_filter, mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, by omega, b⟩
    · rintro ⟨⟨_, a⟩, _, b⟩; exact ⟨a, b⟩
  rw [e]
  split_ifs with h1 h2 h3 h4
  · have := V.seven _ (filter_subset _ _) hT (Nat.eq_of_beq_eq_true h1); omega
  · exact V.eight _ (filter_subset _ _) hT (Nat.eq_of_beq_eq_true h3) (List.length_eq_zero_iff.1 (Nat.eq_of_beq_eq_true h2))
  · exact V.nine _ (filter_subset _ _) hT (Nat.eq_of_beq_eq_true h4) (List.length_eq_zero_iff.1 (Nat.eq_of_beq_eq_true h2))
  all_goals exact Nat.zero_le _

theorem may (C : Codes es) {i j : ℕ} (hi : i < 11) (hj : j < 11) (h : Far es i j) : (allow (mat es 0) 11 0).testBit (11 * i + j) = true := by
  rw [allow_sound _ 11 0 le_rfl i j hj]
  refine Or.inr ⟨hi, h.ne, ?_, ?_⟩
  · rw [← Bool.not_eq_true, nbs_mat C]
    rintro ⟨a, _, h1, _, h2⟩
    rw [testBit_one_shift, decide_eq_true_eq] at h1
    exact h.nadj (h1 ▸ h2)
  · rw [← Bool.not_eq_true, nbs_mat C]
    rintro ⟨a, ha, h1, _, h2⟩
    obtain ⟨b, _, h3, _, h4⟩ := (nbs_mat C _ _).1 h1
    rw [testBit_one_shift, decide_eq_true_eq] at h3
    exact h.ncom _ ha (h3 ▸ h4) h2

theorem Valid.irrefl (V : Valid es m q P M pr) (i : ℕ) : ¬M i i := fun h => (V.far _ _ h).ne rfl

/-- **The bound (4).** -/
theorem bound_le (C : Codes es) (V : Valid es m q P M pr) (W : ℕ) {L : ℕ} {S : ℕ → Prop} (hS : ∀ i, S i → W.testBit i = false)
    (hL : L ≤ by classical exact (prs ((range 11).filter S) M).card) {f : ℕ → ℕ} (hf : ∀ i < 11, W.testBit i = true → f i ≤ mis M i) :
    bound L (∑ i ∈ (range 11).filter (fun i => W.testBit i = true), f i) (cntI (allow (mat es 0) 11 0) W 11 0) ≤ (prs (range 11) M).card := by
  classical
  have h1 : ∑ i ∈ (range 11).filter (fun i => W.testBit i = true), ((range 11).filter (M i)).card =
      ((prs (range 11) M).filter fun p => W.testBit p.1 = true ∨ W.testBit p.2 = true).card +
      ((prs (range 11) M).filter fun p => W.testBit p.1 = true ∧ W.testBit p.2 = true).card := by
    convert sum_split (range 11) M V.symm V.irrefl fun i => W.testBit i = true
  have h2 : ((prs (range 11) M).filter fun p => W.testBit p.1 = true ∧ W.testBit p.2 = true).card ≤ cntI (allow (mat es 0) 11 0) W 11 0 := by
    convert inside_le_cnt (R := M) (fun i hi j hj h => may C hi hj (V.far _ _ h)) W
  have h3 : ∑ i ∈ (range 11).filter (fun i => W.testBit i = true), f i ≤ ∑ i ∈ (range 11).filter (fun i => W.testBit i = true), ((range 11).filter (M i)).card :=
    sum_le_sum fun i hi => by
      have := hf i (by simpa using (mem_filter.1 hi).1) (mem_filter.1 hi).2
      unfold mis at this; convert this
  have h4 : ((prs (range 11) M).filter fun p => W.testBit p.1 = true ∧ W.testBit p.2 = true).card ≤ ((prs (range 11) M).filter fun p => W.testBit p.1 = true ∨ W.testBit p.2 = true).card :=
    card_le_card fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, Or.inl hp.2.1⟩
  have h5 : (prs ((range 11).filter S) M).card + ((prs (range 11) M).filter fun p => W.testBit p.1 = true ∨ W.testBit p.2 = true).card ≤ (prs (range 11) M).card := by
    rw [← prs_filter M S, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · refine disjoint_left.2 fun p hp hp' => ?_
      simp only [mem_filter] at hp hp'
      have a := hS _ hp.2.1; have b := hS _ hp.2.2
      rcases hp'.2 with h | h <;> simp_all
  have hL' : L ≤ (prs ((range 11).filter S) M).card := by convert hL
  unfold bound
  split_ifs <;> omega

/-! ### The base conditions -/

theorem rows_le : ∀ a b r, r ∈ rows a b → a + b + r.1 + r.2.1 ≤ 4 := by
  intro a b r
  unfold rows
  split <;> first | (revert r; decide) | simp

theorem Valid.k_le (V : Valid es m q P M pr) {c : ℕ} (hc : c ∈ es) : zc es c + m c + q c ≤ 4 := by
  have h := V.row c hc
  unfold rowsOf at h
  unfold zc
  split_ifs at h <;> have := rows_le _ _ _ h <;> simp only at this <;> omega

theorem su_at (i : ℕ) (f : ℕ → ℕ) : ∀ es : List ℕ, su es (fun c => if c / 11 = i ∨ c % 11 = i then f c else 0) = su (at' es i) f
  | [] => by simp [su, at']
  | c :: es => by
    rw [su_cons, su_at i f es]
    by_cases h : c / 11 = i ∨ c % 11 = i
    · rw [ite_eq_left h, at', at', List.filter_cons_of_pos (by simpa using h), su_cons]
    · rw [ite_eq_right h, at', at', List.filter_cons_of_neg (by simpa using h), zero_add]

theorem at_length (es : List ℕ) (i : ℕ) : (at' es i).length = deg es i := by rw [deg_eq, at', List.countP_eq_length_filter]

theorem place_eq (c z m q : ℕ) {i f : ℕ} (hi : i < 11) (hf : f < 5) : place c z m q (5 * i + f) = if c / 11 = i ∨ c % 11 = i then val z m q f else 0 := by
  have h1 : ¬Nat.beq (5 * i + f) 55 = true := by rw [Nat.beq_eq]; omega
  rw [place, ite_eq_right h1, show (5 * i + f) / 5 = i by omega, show (5 * i + f) % 5 = f by omega]
  refine if_congr ?_ rfl rfl
  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, eq_comm, eq_comm (a := i)]

theorem val_le {z m q : ℕ} (h : z + m + q ≤ 4) (f : ℕ) : val z m q f ≤ 4 := by
  unfold val; split <;> (try split_ifs) <;> omega

theorem val4_le (z m q : ℕ) : val z m q 4 ≤ 1 := by
  show (if Nat.ble (z + m + q) 2 && Nat.blt q m then 1 else 0) ≤ 1
  split_ifs <;> omega

section digits

variable (V : Valid es m q P M pr) (hl : es.length ≤ 16)
include V hl

theorem dg_base {i f : ℕ} (hi : i < 11) (hf : f < 5) : dg (su es fun c => inc c (zc es c) (m c) (q c)) i f = su (at' es i) fun c => val (zc es c) (m c) (q c) f := by
  have key : ∀ i < 11, ∀ f < 5, su es (fun c => place c (zc es c) (m c) (q c) (5 * i + f)) = su (at' es i) fun c => val (zc es c) (m c) (q c) f := fun i hi f hf => by
    rw [← su_at]; exact congrArg (su es) (funext fun c => place_eq _ _ _ _ hi hf)
  rw [dg_eq _ _ _ hl ?_ i f (by omega), key i hi f hf]
  intro t ht
  by_cases h : t = 55
  · subst h
    have := su_mono (es := es) (f := fun c => place c (zc es c) (m c) (q c) 55) (g := fun _ => 1) fun c _ => by
      show place c (zc es c) (m c) (q c) 55 ≤ 1
      rw [place, ite_eq_left (by decide)]; exact val4_le _ _ _
    rw [su_const] at this; omega
  · have e : t = 5 * (t / 5) + t % 5 := by omega
    rw [e, key (t / 5) (by omega) (t % 5) (by omega)]
    have := su_mono (es := at' es (t / 5)) (f := fun c => val (zc es c) (m c) (q c) (t % 5)) (g := fun _ => 4) fun c hc => val_le (V.k_le (List.mem_of_mem_filter hc)) _
    rw [su_const, at_length] at this
    have := V.deg_le (t / 5) (by omega); omega

theorem dg_all : dg (su es fun c => inc c (zc es c) (m c) (q c)) 11 0 = su es fun c => val (zc es c) (m c) (q c) 4 := by
  rw [dg_eq _ _ _ hl ?_ 11 0 (by omega)]
  · refine congrArg (su es) (funext fun c => ?_)
    rw [place, ite_eq_left (by decide)]
  · intro t ht
    by_cases h : t = 55
    · subst h
      have := su_mono (es := es) (f := fun c => place c (zc es c) (m c) (q c) 55) (g := fun _ => 1) fun c _ => by
        show place c (zc es c) (m c) (q c) 55 ≤ 1
        rw [place, ite_eq_left (by decide)]; exact val4_le _ _ _
      rw [su_const] at this; omega
    · have e : t = 5 * (t / 5) + t % 5 := by omega
      have e2 : su es (fun c => place c (zc es c) (m c) (q c) (5 * (t / 5) + t % 5)) = su (at' es (t / 5)) fun c => val (zc es c) (m c) (q c) (t % 5) := by
        rw [← su_at]; exact congrArg (su es) (funext fun c => place_eq _ _ _ _ (by omega) (by omega))
      rw [e, e2]
      have := su_mono (es := at' es (t / 5)) (f := fun c => val (zc es c) (m c) (q c) (t % 5)) (g := fun _ => 4) fun c hc => val_le (V.k_le (List.mem_of_mem_filter hc)) _
      rw [su_const, at_length] at this
      have := V.deg_le (t / 5) (by omega); omega

end digits

theorem two_le {K n0 n1 g mc qc : ℕ} {cov low : Bool} (h1 : mc + qc ≤ 3) (h2 : qc ≤ mc) (h3 : K + mc + qc + need n0 n1 mc ≤ 10) (h4 : 10 ≤ g + K + mc + qc)
    (h5 : mc = 3 → cov = true) (h6 : mc = 2 → qc = 1 → low = true) : two K n0 n1 cov low ≤ g := by
  unfold two
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  have : mc ≤ 3 := by omega
  have : qc ≤ 1 := by omega
  interval_cases mc <;> interval_cases qc <;> simp at h5 h6 h1 h2 <;> split_ifs <;> simp_all <;> omega

theorem su_lt {f : ℕ → ℕ} {i c : ℕ} : ∀ {es : List ℕ}, c ∈ es → ¬(c / 11 = i ∨ c % 11 = i) → 0 < f c → su (at' es i) f < su es f
  | [], h, _, _ => by simp at h
  | d :: es, h, hi, hf => by
    rw [← su_at, su_cons, su_cons, su_at]
    have h1 : su (at' es i) f ≤ su es f := by
      rw [← su_at]; exact su_mono fun c _ => by split_ifs <;> omega
    rcases List.mem_cons.1 h with rfl | h
    · rw [ite_eq_right hi]; omega
    · have := su_lt h hi hf
      split_ifs <;> omega

theorem least_le (V : Valid es m q P M pr) (hl : es.length ≤ 16) {i : ℕ} (hi : i < 11) (h2 : 2 ≤ deg es i) :
    least es.length (su es fun c => inc c (zc es c) (m c) (q c)) i (deg es i) ≤ mis M i := by
  unfold least
  rw [dg_base V hl hi (by norm_num), dg_base V hl hi (by norm_num), dg_base V hl hi (by norm_num), dg_base V hl hi (by norm_num), dg_base V hl hi (by norm_num), dg_all V hl]
  split_ifs with h
  · have := V.three i hi (Nat.eq_of_beq_eq_true h)
    simp only [val]; omega
  · have h3 : deg es i = 2 := by have := V.deg_le i hi; rw [Nat.beq_eq] at h; omega
    obtain ⟨mc, qc, a1, a2, a3, a4, a5, a6⟩ := V.two i hi h3
    have e0 : ∀ a, (if Nat.beq a 1 = true then 1 else 0) = if a = 1 then 1 else 0 := fun a => by simp [Nat.beq_eq]
    have e1 : ∀ a, (if Nat.beq a 2 = true then 1 else 0) = if a = 2 then 1 else 0 := fun a => by simp [Nat.beq_eq]
    simp only [val, e0, e1]
    refine two_le a1 a2 a3 a4 (fun h => by simpa [Nat.ble_eq] using a5 h) fun h h' => ?_
    obtain ⟨c, hc, hci, b1, b2⟩ := a6 h h'
    rw [Nat.blt_eq]
    refine su_lt hc hci ?_
    simp [Nat.ble_eq, Nat.blt_eq, b1, b2]

end ElevenThrough28
