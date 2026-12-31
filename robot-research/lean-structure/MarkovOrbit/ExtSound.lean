import MarkovOrbit.Ext
import MarkovOrbit.Sound
/-! The checker for the last records and its correctness.  Sets of the 133 rays as bit sets. -/
open EqualProducts
namespace MarkovOrbit

/-- The number of rays of `Z` in `N` without a neighbour of `H` or `W` in `N`. -/
def pend (N : Nat) : Nat :=
  Nat.rec 0 (fun i ih => cond (cond (bit N (Nat.add 37 i)) (all 133 fun m => cond (bit N m) (cond (Nat.ble 61 m)
    (Bool.not (od (Nat.add 37 i) m)) true) true) false) (Nat.succ ih) ih) 24
/-- Twice the number of rays that a system with the rays `N` needs, at least. -/
def costX (N : Nat) : Nat := Nat.add (Nat.mul 2 (size N)) (Nat.add (pend N) (cond (Nat.beq (Nat.shiftRight N 85) 0) 0 4))
/-- `N` with the axes costs too much or contains a set of the list. -/
noncomputable def leafX (cap : Nat) (refs : List Nat) (N : Nat) : Bool :=
  frc (Nat.lor N 7) fun N => cond (Nat.ble (Nat.succ cap) (costX N)) true (List.rec false (fun r _ ih => cond (sub r N) true ih) refs)

/-- A test with the bits `v` on the places 3-84. -/
def asgX (a v : Nat) : Nat := Nat.lor (Nat.land (ent domT 133 m133 a) 0x1ffffffffffffe000000000000000000007) (Nat.shiftLeft (Nat.land v 0x3ffffffffffffffffffff) 3)
def nodeS (L : Nat → Bool) (N a v : Nat) : Bool := cond (Nat.ble a 2) (frc (asgX a v) fun c =>
  all 133 fun n => cond (bit c n)
    (all 133 fun m => cond (bit c m) (cond (od n m) (L (Nat.lor N (Nat.lor (pt n) (pt m)))) true) true)
    (all 133 fun m => cond (bit c m) true (cond (od n m) (all 133 fun l => cond (bit c l) true (cond (od n l) (cond (od m l)
      (L (Nat.lor N (Nat.lor (pt n) (Nat.lor (pt m) (pt l))))) true) true)) true))) false
/-- Ray `r` lies in a base. -/
def nodeB (L : Nat → Bool) (N r : Nat) : Bool := cond (bit N r) (cond (Nat.ble 3 r) (cond (Nat.ble (Nat.succ r) 85)
  (all 133 fun a => cond (od r a) (all 133 fun b => cond (od r b) (cond (od a b) (L (Nat.lor N (Nat.lor (pt a) (pt b)))) true) true) true)
    false) false) false
/-- Ray `r` has a neighbour other than `p`, `q`. -/
def nodeT (L : Nat → Bool) (N r p q : Nat) : Bool := cond (bit N r) (cond (Nat.ble 3 r) (cond (Nat.ble (Nat.succ r) 85)
  (all 133 fun m => cond (od r m) (cond (Nat.beq m p) true (cond (Nat.beq m q) true (L (Nat.lor N (pt m))))) true) false) false) false

/-- A record with marks: every mark gives a ray of `H` and a ray of `W`. -/
def finX (L : Nat → Bool) (F : Nat) : Bool :=
  Nat.rec L (fun i ih N => cond (bit F (Nat.add 61 i)) (all 85 fun h => cond (Nat.ble 61 h) (cond (od (Nat.add 37 i) h)
    (all 133 fun l => cond (Nat.ble 85 l) (cond (od (Nat.add 37 i) l) (cond (od h l) (ih (Nat.lor N (Nat.lor (pt h) (pt l)))) true) true) true)
      true) true) (ih N)) 24 (Nat.land F m61)

/-! ### Correctness -/

/-- No system with at most `cap / 2` rays contains the rays `N`. -/
def ClosedX (cap N : ℕ) : Prop := ∀ (W : Type) [Fintype W] (y : W → R3), Sys y → 2 * Fintype.card W ≤ cap →
  ¬∀ i, bit N i = true → Pres y i

theorem all_mk {n : ℕ} {f : ℕ → Bool} (h : ∀ i, i < n → f i = true) : all n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cond (f n) (all n f) false = true
    rw [h n (by omega)]; exact ih fun i hi => h i (by omega)

theorem costX_le {W : Type} [Fintype W] {y : W → R3} (S : Sys y) {N : ℕ} (h : ∀ i, bit N i = true → Pres y i) :
    costX N ≤ 2 * Fintype.card W := by
  classical
  -- the rays of `Z` that need a further neighbour
  let P : Finset ℕ := (Finset.range 61).filter fun z => 37 ≤ z ∧ bit N z = true ∧ ∀ m, bit N m = true → 61 ≤ m → ¬od z m = true
  have hP : pend N ≤ P.card := by
    have key : ∀ n, n ≤ 24 → (Nat.rec 0 (fun i ih => cond (cond (bit N (Nat.add 37 i)) (all 133 fun m => cond (bit N m) (cond (Nat.ble 61 m)
        (Bool.not (od (Nat.add 37 i) m)) true) true) false) (Nat.succ ih) ih) n : ℕ) ≤ (P.filter (· < 37 + n)).card := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have ih := ih (by omega)
        have mono : (P.filter (· < 37 + n)).card ≤ (P.filter (· < 37 + (n + 1))).card :=
          Finset.card_le_card fun x hx => by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
        show cond (cond (bit N (37 + n)) _ false) (Nat.succ _) _ ≤ _
        by_cases q : (cond (bit N (37 + n)) (all 133 fun m => cond (bit N m) (cond (Nat.ble 61 m) (Bool.not (od (37 + n) m)) true) true) false) = true
        · refine (show cond _ _ _ = Nat.succ _ by
            rw [show (cond (bit N (37 + n)) (all 133 fun m => cond (bit N m) (cond (Nat.ble 61 m) (Bool.not (od (Nat.add 37 n) m)) true) true) false) = true from q]; rfl).le.trans ?_
          rw [cnd] at q
          have mem : 37 + n ∈ P := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, q.1, fun m hm m61 => ?_⟩
            have t := all_iff q.2 m (h m hm).choose_spec.1
            rw [cT, cT, Nat.ble_eq] at t
            have := t hm m61; simpa using this
          have : (P.filter (· < 37 + n)).card < (P.filter (· < 37 + (n + 1))).card := by
            apply Finset.card_lt_card
            refine ⟨fun x hx => by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩, fun hs => ?_⟩
            have := Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨mem, by omega⟩)); omega
          omega
        · refine (show cond _ _ _ = _ by
            rw [show (cond (bit N (37 + n)) (all 133 fun m => cond (bit N m) (cond (Nat.ble 61 m) (Bool.not (od (Nat.add 37 n) m)) true) true) false) = false by simpa using q]; rfl).le.trans (ih.trans mono)
    exact (key 24 le_rfl).trans (Finset.card_filter_le _ _)
  -- their further neighbours: one serves at most two
  have ex : ∀ z, ∃ m, z ∈ P → 61 ≤ m ∧ Pres y m ∧ od z m = true := by
    intro z
    by_cases q : z ∈ P
    · obtain ⟨a, b, c, -⟩ := Finset.mem_filter.1 q
      obtain ⟨m, H⟩ := S.serve b (Finset.mem_range.1 a) (h z c); exact ⟨m, fun _ => H⟩
    · exact ⟨0, fun h => absurd h q⟩
  choose g G using ex
  have c2 : P.card ≤ 2 * (P.image g).card := by
    apply Finset.card_le_mul_card_image
    intro m hm
    by_contra q; push Not at q
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 q
    rw [Finset.mem_filter] at ha hb hc
    have ga := G a ha.1; have gb := G b hb.1; have gc := G c hc.1
    rw [ha.2] at ga; rw [hb.2] at gb; rw [hc.2] at gc
    have za := Finset.mem_filter.1 ha.1; have zb := Finset.mem_filter.1 hb.1; have zc := Finset.mem_filter.1 hc.1
    have t := all_iff twoH m ga.2.1.choose_spec.1
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t ga.1) a (Finset.mem_range.1 za.1)
    rw [cT, cT, Nat.ble_eq] at t
    have t := all_iff (t za.2.1 ga.2.2) b (Finset.mem_range.1 zb.1)
    rw [cT, cT, Nat.ble_eq] at t
    have t := all_iff (t zb.2.1 gb.2.2) c (Finset.mem_range.1 zc.1)
    rw [cT, cT, Nat.ble_eq, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at t
    rcases t zc.2.1 gc.2.2 with h | h | h <;> contradiction
  let A : Finset ℕ := (Finset.range 133).filter fun i => bit N i = true
  have mA : ∀ {i}, i ∈ A ↔ bit N i = true := fun {i} => by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => h.2, fun k => ⟨(h i k).choose_spec.1, k⟩⟩
  have c1 : size N ≤ A.card := size_le fun i hi => mA.2 hi
  have dj : Disjoint A (P.image g) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h2
    have := G z hz
    exact (Finset.mem_filter.1 hz).2.2.2 _ (mA.1 h1) this.1 this.2.2
  have c3 : (A ∪ P.image g).card ≤ (pr y).card := Finset.card_le_card fun m hm => by
    rcases Finset.mem_union.1 hm with k | k
    · exact mem_pr.2 (h m (mA.1 k))
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 k; exact mem_pr.2 (G z hz).2.1
  rw [Finset.card_union_of_disjoint dj] at c3
  have c4 := card_split (y := y)
  unfold costX
  show 2 * size N + (pend N + _) ≤ _
  by_cases q : Nat.shiftRight N 85 = 0
  · rw [show Nat.beq (Nat.shiftRight N 85) 0 = true from Nat.beq_eq.symm ▸ q, Bool.cond_true]; omega
  · rw [show Nat.beq (Nat.shiftRight N 85) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact q, Bool.cond_false]
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero q
    have hi : (N >>> 85).testBit i = true := hi
    rw [Nat.testBit_shiftRight] at hi
    obtain ⟨s, t, ne, hs, ht⟩ := S.two_out (w := 85 + i) (by omega) (h _ (bit_iff.2 hi))
    have : 1 < (Finset.univ.filter (Out y)).card := Finset.one_lt_card.2 ⟨s, by simpa using hs, t, by simpa using ht, ne⟩
    omega

variable {cap : ℕ} {refs : List ℕ}

theorem leafX_sound (hr : ∀ r ∈ refs, ClosedX cap r) {N : ℕ} (h : leafX cap refs N = true) : ClosedX cap N := by
  intro W _ y S hc hN
  unfold leafX at h
  rw [frc_eq] at h
  have full : ∀ i, bit (Nat.lor N 7) i = true → Pres y i := by
    intro i hi
    rcases bit_lor.1 hi with h | h
    · exact hN i h
    · have i3 : i < 3 := by
        by_contra q
        rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
        cases h
      obtain ⟨w, hw⟩ := S.axes ⟨i, i3⟩
      exact ⟨w, on_axis hw⟩
  by_cases q : cap < costX (Nat.lor N 7)
  · have := costX_le S full; omega
  · rw [show Nat.ble (Nat.succ cap) (costX (Nat.lor N 7)) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact q, Bool.cond_false] at h
    clear q
    induction refs with
    | nil => exact absurd h (by simp)
    | cons r l ih =>
      have h : cond (sub r (Nat.lor N 7)) true (List.rec false (fun r _ ih => cond (sub r (Nat.lor N 7)) true ih) l) = true := h
      by_cases k : sub r (Nat.lor N 7) = true
      · exact hr r (.head _) W y S hc fun i hi => full i (sub_iff.1 k i hi)
      · rw [show sub r (Nat.lor N 7) = false by simpa using k] at h
        exact ih (fun r hr' => hr r (.tail _ hr')) h

/-- What a checked leaf function proves. -/
def Good (cap : ℕ) (L : ℕ → Bool) : Prop := ∀ N, L N = true → ClosedX cap N

theorem leafG (hr : ∀ r ∈ refs, ClosedX cap r) : Good cap (leafX cap refs) := fun _ h => leafX_sound hr h

variable {L : ℕ → Bool}

theorem asgX_valid (a : Fin 3) (v : ℕ) : ValidX a (asgX a.val v) := by
  have sh : ∀ i, bit (Nat.shiftLeft (Nat.land v 0x3ffffffffffffffffffff) 3) i = true → 3 ≤ i ∧ i < 85 := by
    intro i h
    rw [bit_iff] at h
    have h : ((Nat.land v 0x3ffffffffffffffffffff) <<< 3).testBit i = true := h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, ?_⟩
    by_contra q
    have h2 := (bit_land.1 (bit_iff.2 h.2)).2
    rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : 0x3ffffffffffffffffffff < 2 ^ 82) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h2
    cases h2
  have t1 : ∀ a : Fin 3, ∀ i ∈ List.range 3, (bit (ent domT 133 m133 a.val) i = true ↔ i = a.val) ∧
      bit 0x1ffffffffffffe000000000000000000007 i = true := by decide +kernel
  have t2 : ∀ i ∈ List.range 133, 85 ≤ i → bit 0x1ffffffffffffe000000000000000000007 i = true := by decide +kernel
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := t1 a i (List.mem_range.2 hi)
    rw [← h1]; unfold asgX; rw [bit_lor, bit_land]
    constructor
    · rintro (h | h)
      · exact h.1
      · have := sh i h; omega
    · exact fun h => .inl ⟨h, h2⟩
  · intro i h37 hi
    unfold asgX; rw [bit_lor, bit_land]
    constructor
    · rintro (h | h)
      · exact h.1
      · have := sh i h; omega
    · exact fun h => .inl ⟨h, t2 i (List.mem_range.2 hi) h37⟩

theorem cF {a b : Bool} : cond a true b = true ↔ (¬a = true → b = true) := by cases a <;> simp

theorem nodeS_sound (hL : Good cap L) {N a v : ℕ} (h : nodeS L N a v = true) : ClosedX cap N := by
  intro W _ y S hc hN
  unfold nodeS at h
  rw [cnd, Nat.ble_eq, frc_eq] at h
  obtain ⟨ha, h⟩ := h
  rcases testX S (asgX_valid ⟨a, by omega⟩ v) with ⟨n, m, hn, hm, pn, pm, o, bn, bm⟩ | ⟨n, m, l, hn, hm, hl, pn, pm, pl, o1, o2, o3, bn, bm, bl⟩
  · have t := all_iff h n hn
    simp only [bn, Bool.cond_true] at t
    have t := all_iff t m hm
    rw [cT, cT] at t
    refine hL _ (t bm o) W y S hc fun i hi => ?_
    rcases bit_lor.1 hi with k | k
    · exact hN i k
    · rcases bit_lor.1 k with k | k <;> rw [← bit_one.1 k] <;> assumption
  · have t := all_iff h n hn
    simp only [show bit (asgX a v) n = false by simpa using bn, Bool.cond_false] at t
    have t := all_iff t m hm
    rw [cF, cT] at t
    have t := all_iff (t bm o1) l hl
    rw [cF, cT, cT] at t
    refine hL _ (t bl o2 o3) W y S hc fun i hi => ?_
    rcases bit_lor.1 hi with k | k
    · exact hN i k
    · rcases bit_lor.1 k with k | k
      · rw [← bit_one.1 k]; exact pn
      · rcases bit_lor.1 k with k | k <;> rw [← bit_one.1 k] <;> assumption

theorem nodeB_sound (hL : Good cap L) {N r : ℕ} (h : nodeB L N r = true) : ClosedX cap N := by
  intro W _ y S hc hN
  unfold nodeB at h
  rw [cnd, cnd, cnd, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h3, h85, h⟩ := h
  obtain ⟨v, o⟩ := hN r h1
  obtain ⟨a, b, e1, e2, e3⟩ := S.base v
  obtain ⟨p, op, -⟩ := neighbour o h3 h85 (S.ne a) (S.int a) e1
  obtain ⟨q, oq, -⟩ := neighbour o h3 h85 (S.ne b) (S.int b) e2
  have t := all_iff h p op.1
  rw [cT] at t
  have t := all_iff (t ((o.od op).2 e1)) q oq.1
  rw [cT, cT] at t
  refine hL _ (t ((o.od oq).2 e2) ((op.od oq).2 e3)) W y S hc fun i hi => ?_
  rcases bit_lor.1 hi with k | k
  · exact hN i k
  · rcases bit_lor.1 k with k | k <;> rw [← bit_one.1 k]
    exacts [⟨a, op⟩, ⟨b, oq⟩]

theorem nodeT_sound (hL : Good cap L) {N r p q : ℕ} (h : nodeT L N r p q = true) : ClosedX cap N := by
  intro W _ y S hc hN
  unfold nodeT at h
  rw [cnd, cnd, cnd, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h3, h85, h⟩ := h
  obtain ⟨v, o⟩ := hN r h1
  obtain ⟨u, e, n1, n2⟩ := S.third' v p q
  obtain ⟨m, om, -⟩ := neighbour o h3 h85 (S.ne u) (S.int u) e
  have t := all_iff h m om.1
  rw [cT, cF, cF, Nat.beq_eq, Nat.beq_eq] at t
  refine hL _ (t ((o.od om).2 e) (fun k => n1 (k ▸ om)) (fun k => n2 (k ▸ om))) W y S hc fun i hi => ?_
  rcases bit_lor.1 hi with k | k
  · exact hN i k
  · rw [← bit_one.1 k]; exact ⟨u, om⟩

/-- **A record with marks is closed.** -/
theorem finX_sound (hL : Good cap L) {F : ℕ} (h : finX L F = true) (W : Type) [Fintype W] (y : W → R3) (S : Sys y)
    (hc : 2 * Fintype.card W ≤ cap) (hF : ∀ i, bit F i = true → Rc y i) : False := by
  have key : ∀ (n : ℕ), n ≤ 24 → ∀ N, (Nat.rec L (fun i ih N => cond (bit F (Nat.add 61 i)) (all 85 fun h => cond (Nat.ble 61 h) (cond (od (Nat.add 37 i) h)
      (all 133 fun l => cond (Nat.ble 85 l) (cond (od (Nat.add 37 i) l) (cond (od h l) (ih (Nat.lor N (Nat.lor (pt h) (pt l)))) true) true) true)
      true) true) (ih N)) n : ℕ → Bool) N = true → (∀ i, bit N i = true → Pres y i) → False := by
    intro n
    induction n with
    | zero => intro _ N h hN; exact hL N h W y S hc hN
    | succ n ih =>
      intro hn N h hN
      have ih := ih (by omega)
      generalize hR : (Nat.rec L (fun i ih N => cond (bit F (Nat.add 61 i)) (all 85 fun h => cond (Nat.ble 61 h) (cond (od (Nat.add 37 i) h)
        (all 133 fun l => cond (Nat.ble 85 l) (cond (od (Nat.add 37 i) l) (cond (od h l) (ih (Nat.lor N (Nat.lor (pt h) (pt l)))) true) true) true)
        true) true) (ih N)) n : ℕ → Bool) = R at ih
      have h : cond (bit F (61 + n)) (all 85 fun h => cond (Nat.ble 61 h) (cond (od (37 + n) h)
        (all 133 fun l => cond (Nat.ble 85 l) (cond (od (37 + n) l) (cond (od h l) (R (Nat.lor N (Nat.lor (pt h) (pt l)))) true) true) true)
        true) true) (R N) = true := by rw [← hR]; exact h
      by_cases q : bit F (61 + n) = true
      · rw [q, Bool.cond_true] at h
        rcases hF _ q with ⟨k, -⟩ | ⟨-, -, a, l, ha, hl, pa, pl, o1, o2, o3⟩
        · omega
        rw [show 61 + n - 24 = 37 + n by omega] at o1 o2
        have t := all_iff h a ha.2
        rw [cT, cT, Nat.ble_eq] at t
        have t := all_iff (t ha.1 o1) l pl.choose_spec.1
        rw [cT, cT, cT, Nat.ble_eq] at t
        refine ih _ (t hl o2 o3) fun i hi => ?_
        rcases bit_lor.1 hi with k | k
        · exact hN i k
        · rcases bit_lor.1 k with k | k <;> rw [← bit_one.1 k] <;> assumption
      · rw [show bit F (61 + n) = false by simpa using q, Bool.cond_false] at h
        exact ih N h hN
  refine key 24 le_rfl _ h fun i hi => ?_
  obtain ⟨a, b⟩ := bit_land.1 hi
  have := m61_bit b
  rcases hF i a with ⟨-, k⟩ | ⟨k, -⟩
  exacts [k, by omega]

end MarkovOrbit
