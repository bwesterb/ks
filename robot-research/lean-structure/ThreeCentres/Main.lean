import ThreeCentres.Counts
import ThreeCentres.Big

/-!
# Three centres: main theorems (math-model 056bs)  READ THIS

`Centred x X Y Z T`: `X`, `Y`, `Z` are different rays, no two at a right angle, and `T` is a finite list of bases, each through one of them.
`AllZero x T X Y Z`: some set of 1s without a right angle (all right angles of the family count) contains none of `X`, `Y`, `Z` and a ray of every base of `T`.
No hypothesis from a computation is used; the last cases (six bases on at most 15 rays, seven bases on at most 15 rays) are searches that the kernel
checks (`Data.lean`, `Big.lean`).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting StarsApart

namespace ThreeCentres

variable {V : Type} {x : V → E} {X Y Z : V} {T : Finset (Finset V)}

/-! ### Symmetry -/

theorem Terminals.rot (C : Terminals x X Y Z) : Terminals x Y Z X :=
  ⟨C.rays, C.neYZ, C.neXY.symm, C.neXZ.symm, C.YZ, fun h => C.XY (StarsApart.sy h), fun h => C.XZ (StarsApart.sy h)⟩

theorem Centred.rot (C : Centred x X Y Z T) : Centred x Y Z X T :=
  ⟨C.toTerminals.rot, C.base, fun t ht => by rcases C.centre t ht with h | h | h; exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]⟩

theorem AllZero.rot (h : AllZero x T X Y Z) : AllZero x T Y Z X := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h; exact ⟨c, h1, h3, h4, h2, h5⟩

/-! ### Section 1: every centre needs two bases -/

/-- **One centre with at most one base.**  `T` may be infinite here.  If at most one base of `T` contains `Z`, then `X = Y = Z = 0` is possible. -/
theorem zero_of_single (C : Terminals x X Y Z) {T : Set (Finset V)} (hT : ∀ t ∈ T, IsBase x t) (hc : ∀ t ∈ T, X ∈ t ∨ Y ∈ t ∨ Z ∈ t)
    (h1 : ∀ s ∈ T, ∀ t ∈ T, Z ∈ s → Z ∈ t → s = t) :
    ∃ c : Set V, NoRightAngle x c ∧ X ∉ c ∧ Y ∉ c ∧ Z ∉ c ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c := by
  let T' : Set (Finset V) := {t | t ∈ T ∧ Z ∉ t}
  have S : Stars x X Y T' := ⟨C.rays, C.neXY, fun t ht => hT t ht.1, fun t ht => by
    rcases hc t ht.1 with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h ht.2], fun t ht => (C.not_perp_mem (hT t ht.1)).1⟩
  -- a selection that contains one of two rays at a right angle
  have key : ∀ f g : V, ⟪x f, x g⟫_ℝ = 0 → f ≠ X → f ≠ Y → f ≠ Z → g ≠ X → g ≠ Y → g ≠ Z →
      ∃ c : Set V, NoRightAngle x c ∧ X ∉ c ∧ Y ∉ c ∧ Z ∉ c ∧ (∀ t ∈ T', ∃ a ∈ t, a ∈ c) ∧ (f ∈ c ∨ g ∈ c) := by
    intro f g o fX fY fZ gX gY gZ
    have fin : ∀ {f}, f ≠ Z → SelectIn x T' X Y f → ∃ c : Set V, NoRightAngle x c ∧ X ∉ c ∧ Y ∉ c ∧ Z ∉ c ∧ (∀ t ∈ T', ∃ a ∈ t, a ∈ c) ∧ f ∈ c := by
      rintro f fZ ⟨c, nr, fc, cX, cY, hit, only⟩
      refine ⟨c, nr, cX, cY, fun h => ?_, hit, fc⟩
      rcases only Z h with e | ⟨t, ht, h, -⟩
      exacts [fZ e.symm, ht.2 h]
    rcases selectIn_one S fX fY gX gY o with h | h
    · obtain ⟨c, a, b, c', d, e⟩ := fin fZ h; exact ⟨c, a, b, c', d, e.1, Or.inl e.2⟩
    · obtain ⟨c, a, b, c', d, e⟩ := fin gZ h; exact ⟨c, a, b, c', d, e.1, Or.inr e.2⟩
  classical
  -- the two leaves of a base
  have leaves : ∀ t ∈ T, ∃ f ∈ t, ∃ g ∈ t, ⟪x f, x g⟫_ℝ = 0 ∧ f ≠ X ∧ f ≠ Y ∧ f ≠ Z ∧ g ≠ X ∧ g ≠ Y ∧ g ≠ Z := by
    intro t ht
    have n := C.not_perp_mem (hT t ht)
    have two : ∀ W ∈ t, ∃ f ∈ t, ∃ g ∈ t, ⟪x f, x g⟫_ℝ = 0 ∧ f ≠ W ∧ g ≠ W := by
      intro W hW
      have h2 : 1 < (t.erase W).card := by rw [Finset.card_erase_of_mem hW, (hT t ht).card_eq]; norm_num
      obtain ⟨f, hf, g, hg, e⟩ := Finset.one_lt_card.1 h2
      rw [Finset.mem_erase] at hf hg
      exact ⟨f, hf.2, g, hg.2, StarsApart.base_orth (hT t ht) hf.2 hg.2 e, hf.1, hg.1⟩
    have ne : ∀ {W a}, W ∉ t → a ∈ t → a ≠ W := fun h h' e => h (e ▸ h')
    rcases hc t ht with h | h | h
    · obtain ⟨f, hf, g, hg, o, a, b⟩ := two _ h
      have hY : Y ∉ t := fun h' => n.1 ⟨h, h'⟩
      have hZ : Z ∉ t := fun h' => n.2.1 ⟨h, h'⟩
      exact ⟨f, hf, g, hg, o, a, ne hY hf, ne hZ hf, b, ne hY hg, ne hZ hg⟩
    · obtain ⟨f, hf, g, hg, o, a, b⟩ := two _ h
      have hX : X ∉ t := fun h' => n.1 ⟨h', h⟩
      have hZ : Z ∉ t := fun h' => n.2.2 ⟨h, h'⟩
      exact ⟨f, hf, g, hg, o, ne hX hf, a, ne hZ hf, ne hX hg, b, ne hZ hg⟩
    · obtain ⟨f, hf, g, hg, o, a, b⟩ := two _ h
      have hX : X ∉ t := fun h' => n.2.1 ⟨h', h⟩
      have hY : Y ∉ t := fun h' => n.2.2 ⟨h', h⟩
      exact ⟨f, hf, g, hg, o, ne hX hf, ne hY hf, a, ne hX hg, ne hY hg, b⟩
  by_cases hZ : ∃ s ∈ T, Z ∈ s
  · obtain ⟨s, hs, Zs⟩ := hZ
    obtain ⟨f, hf, g, hg, o, a1, a2, a3, a4, a5, a6⟩ := leaves s hs
    obtain ⟨c, b1, b2, b3, b4, b5, b6⟩ := key f g o a1 a2 a3 a4 a5 a6
    refine ⟨c, b1, b2, b3, b4, fun t ht => ?_⟩
    by_cases h : Z ∈ t
    · obtain rfl := h1 s hs t ht Zs h
      rcases b6 with h | h
      exacts [⟨f, hf, h⟩, ⟨g, hg, h⟩]
    · exact b5 t ⟨ht, h⟩
  · push Not at hZ
    by_cases hn : ∃ s, s ∈ T
    · obtain ⟨s, hs⟩ := hn
      obtain ⟨f, hf, g, hg, o, a1, a2, a3, a4, a5, a6⟩ := leaves s hs
      obtain ⟨c, b1, b2, b3, b4, b5, b6⟩ := key f g o a1 a2 a3 a4 a5 a6
      exact ⟨c, b1, b2, b3, b4, fun t ht => b5 t ⟨ht, hZ t ht⟩⟩
    · exact ⟨∅, by simp [NoRightAngle], by simp, by simp, by simp, fun t ht => absurd ⟨t, ht⟩ hn⟩

theorem two_at_Z (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) : 2 ≤ (star T Z).card := by
  by_contra n
  refine h ?_
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := zero_of_single C.toTerminals (T := (T : Set (Finset V))) C.base C.centre fun s hs t ht hs' ht' =>
    Finset.card_le_one.1 (by omega) s (mem_star.2 ⟨hs, hs'⟩) t (mem_star.2 ⟨ht, ht'⟩)
  exact ⟨c, h1, h2, h3, h4, h5⟩

/-- **Every centre needs at least two bases.** -/
theorem two_each (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) : 2 ≤ (star T X).card ∧ 2 ≤ (star T Y).card ∧ 2 ≤ (star T Z).card :=
  ⟨two_at_Z C.rot fun k => h k.rot.rot, two_at_Z C.rot.rot fun k => h k.rot, two_at_Z C h⟩

/-- The three stars have no base in common. -/
theorem star_sum (C : Centred x X Y Z T) : (star T X).card + (star T Y).card + (star T Z).card = T.card := by
  classical
  have e : star T X ∪ star T Y ∪ star T Z = T := by
    ext t
    simp only [Finset.mem_union, mem_star]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro ht
      rcases C.centre t ht with h | h | h
      exacts [Or.inl (Or.inl ⟨ht, h⟩), Or.inl (Or.inr ⟨ht, h⟩), Or.inr ⟨ht, h⟩]
  have d1 : Disjoint (star T X) (star T Y) := Finset.disjoint_left.2 fun t h h' =>
    (C.not_perp_mem (C.base t (mem_star.1 h).1)).1 ⟨(mem_star.1 h).2, (mem_star.1 h').2⟩
  have d2 : Disjoint (star T X ∪ star T Y) (star T Z) := Finset.disjoint_left.2 fun t h h' => by
    rcases Finset.mem_union.1 h with h | h
    · exact (C.not_perp_mem (C.base t (mem_star.1 h).1)).2.1 ⟨(mem_star.1 h).2, (mem_star.1 h').2⟩
    · exact (C.not_perp_mem (C.base t (mem_star.1 h).1)).2.2 ⟨(mem_star.1 h).2, (mem_star.1 h').2⟩
  rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2, e]

/-! ### Six and seven bases on at most 15 rays -/

section Search
open Check

theorem centres_card [DecidableEq V] (C : Terminals x X Y Z) : ({X, Y, Z} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [C.neXY, C.neXZ]), Finset.card_pair C.neYZ]

/-- Every sublist passes the test `starry`. -/
theorem starry_ok [DecidableEq V] (C : Centred x X Y Z T) (h15 : (allRays T X Y Z).card ≤ 15) :
    ∀ T' ⊆ T, ∀ L f, Check.Real 3 {X, Y, Z} T' L f → starry L = true := by
  intro T' hT' L f R
  simp only [starry, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq]
  refine ⟨Nat.ble_eq_true_of_le ?_, fun b hb => ?_⟩
  · rw [← R.card]
    refine (Finset.card_le_card fun v hv => ?_).trans h15
    rw [mem_allRays]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, id] at hv
    rcases hv with (h | h | h) | ⟨t, ht, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr ⟨t, hT' ht, h⟩))]
  · obtain ⟨t, ht, e⟩ := R.base b hb
    have n := C.not_perp_mem (C.base t (hT' ht))
    have c := C.centre t (hT' ht)
    have lt : ∀ {i}, i < 3 → i < L.n := fun h => h.trans_le R.le
    have bit : ∀ i < 3, (b % 8).testBit i = b.testBit i := fun i hi => by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow]; simp [hi]
    have key0 : ∀ r < 8, (r.testBit 0 || r.testBit 1 || r.testBit 2) = true → (r.testBit 0 && r.testBit 1) = false → (r.testBit 0 && r.testBit 2) = false →
        (r.testBit 1 && r.testBit 2) = false → (r = 1 ∨ r = 2) ∨ r = 4 := by
      intro r hr; interval_cases r <;> decide
    have key : ∀ r < 8, (∃ i < 3, r.testBit i = true) → (∀ i < 3, ∀ j < 3, r.testBit i = true → r.testBit j = true → i = j) → (r = 1 ∨ r = 2) ∨ r = 4 := by
      rintro r hr ⟨i, hi, h1⟩ h2
      have no : ∀ i < 3, ∀ j < 3, i ≠ j → (r.testBit i && r.testBit j) = false := fun i hi j hj n => by
        rw [Bool.eq_false_iff]; intro h; rw [Bool.and_eq_true] at h; exact n (h2 i hi j hj h.1 h.2)
      refine key0 r hr ?_ (no 0 (by decide) 1 (by decide) (by decide)) (no 0 (by decide) 2 (by decide) (by decide)) (no 1 (by decide) 2 (by decide) (by decide))
      interval_cases i <;> rw [h1] <;> simp
    have mem : ∀ i < 3, f i ∈ t → (f i = X ∧ X ∈ t) ∨ (f i = Y ∧ Y ∈ t) ∨ (f i = Z ∧ Z ∈ t) := fun i hi h => by
      have := R.mark i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      exacts [Or.inl ⟨e, e ▸ h⟩, Or.inr (Or.inl ⟨e, e ▸ h⟩), Or.inr (Or.inr ⟨e, e ▸ h⟩)]
    refine key _ (Nat.mod_lt _ (by norm_num)) ?_ fun i hi j hj h1 h2 => ?_
    · obtain ⟨d, hd, hdt⟩ : ∃ d ∈ ({X, Y, Z} : Finset V), d ∈ t := by
        rcases c with h | h | h
        exacts [⟨X, by simp, h⟩, ⟨Y, by simp, h⟩, ⟨Z, by simp, h⟩]
      obtain ⟨i, hi, rfl⟩ := R.markAll d hd
      exact ⟨i, hi, by rw [bit i hi]; exact (e i (lt hi)).2 hdt⟩
    · rw [bit i hi, e i (lt hi)] at h1
      rw [bit j hj, e j (lt hj)] at h2
      refine R.inj i (lt hi) j (lt hj) ?_
      rcases mem i hi h1 with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases mem j hj h2 with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        first | exact a.trans b.symm | exact (n.1 ⟨a', b'⟩).elim | exact (n.1 ⟨b', a'⟩).elim | exact (n.2.1 ⟨a', b'⟩).elim | exact (n.2.1 ⟨b', a'⟩).elim |
          exact (n.2.2 ⟨a', b'⟩).elim | exact (n.2.2 ⟨b', a'⟩).elim

theorem chain6 [DecidableEq V] (C : Centred x X Y Z T) (h15 : (allRays T X Y Z).card ≤ 15) : Chain 3 {X, Y, Z} T S6 6 := by
  have : Nonempty V := ⟨X⟩
  have a := starry_ok C h15
  exact (((((((Chain.zero (centres_card C.toTerminals)).step C.rays C.base a s1).step C.rays C.base a s2).step C.rays C.base a s3).step C.rays C.base a s4).step
    C.rays C.base a s5).step C.rays C.base a s6)

theorem chain7 [DecidableEq V] (C : Centred x X Y Z T) (h15 : (allRays T X Y Z).card ≤ 15) : Chain 3 {X, Y, Z} T S7 7 :=
  (chain6 C h15).step C.rays C.base (starry_ok C h15) s7

/-- Not lonely: every centre has two bases. -/
theorem not_lonely [DecidableEq V] (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) {L : Sys} {f : ℕ → V} (R : Check.Real 3 {X, Y, Z} T L f) : lonely L ≠ true := by
  intro hl
  simp only [lonely, List.any_eq_true, List.mem_range] at hl
  obtain ⟨i, hi, hl⟩ := hl
  have h1 := R.star_le (hi.trans_le R.le)
  have h2 := Nat.le_of_ble_eq_true hl
  have h3 := two_each C h
  have h4 := R.mark i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at h4
  rcases h4 with e | e | e <;> rw [e] at h1 <;> omega

theorem zero_of_job [DecidableEq V] (C : Centred x X Y Z T) {L : Sys} {f : ℕ → V} (R : Check.Real 3 {X, Y, Z} T L f) (h16 : L.n ≤ 16) {u : ℕ}
    (hu : L.n = 15 → (extras x T {X, Y, Z}).ncard ≤ u) (h : ∀ y, Fits (starJob u L) y → Sol (starJob u L) y) : AllZero x T X Y Z := by
  have lt : ∀ i ∈ [0, 1, 2], i < 3 := by decide
  have marks : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], i ≠ j → ⟪x (f i), x (f j)⟫_ℝ ≠ 0 := by
    intro i hi j hj n
    have a := R.mark i (lt i hi)
    have b := R.mark j (lt j hj)
    have n' : f i ≠ f j := fun e => n (R.inj i ((lt i hi).trans_le R.le) j ((lt j hj).trans_le R.le) e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b
    rcases a with a | a | a <;> rcases b with b | b | b <;> rw [a, b] at n' ⊢ <;>
      first | exact absurd rfl n' | exact C.XY | exact C.XZ | exact C.YZ | exact fun h => C.XY (StarsApart.sy h) | exact fun h => C.XZ (StarsApart.sy h) |
        exact fun h => C.YZ (StarsApart.sy h)
  have F := R.fits h16 C.rays C.base (ms := [0, 1, 2]) (tg := []) (geo := false) (flag := false) (bud := bif Nat.beq L.n 15 then u else 1000) marks (by simp)
    fun F hF => by
      cases e : Nat.beq L.n 15
      · exact few_all h16 F hF
      · refine le_trans (R.extras_card fun p hp => ?_) (by simpa using hu (Nat.eq_of_beq_eq_true e))
        obtain ⟨h1, h2, h3, h4, h5⟩ := hF p hp
        have off : ∀ {i}, i < L.n → isIn i [0, 1, 2] = false → f i ∉ ({X, Y, Z} : Finset V) := fun {i} hi h m => by
          obtain ⟨j, hj, e⟩ := R.markAll _ m
          obtain rfl := R.inj j (hj.trans_le R.le) i hi e
          rw [Bool.eq_false_iff] at h
          exact h (isIn_iff.2 (by interval_cases j <;> decide))
        have h6 : isIn p.1 [0, 1, 2] = false ∧ isIn p.2 [0, 1, 2] = false := by
          revert h5
          unfold counts
          cases isIn p.1 [0, 1, 2] <;> cases isIn p.2 [0, 1, 2] <;> simp
        exact ⟨h1, h2, h3, h4, off (h1.trans h2) h6.1, off h2 h6.2⟩
  obtain ⟨c, h1, h2, -, h4⟩ := R.select (x := x) (fun i hi => (lt i hi).trans_le R.le) (h _ F)
  have no : ∀ d ∈ ({X, Y, Z} : Finset V), d ∉ c := fun d hd hc => by
    obtain ⟨i, hi, rfl⟩ := R.markAll d hd
    exact absurd (h2 i (by interval_cases i <;> decide) hc) (by simp)
  exact ⟨c, h1, no X (by simp), no Y (by simp), no Z (by simp), h4⟩

theorem six_core [DecidableEq V] (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) (h6 : T.card = 6) (h15 : (allRays T X Y Z).card ≤ 15) :
    (allRays T X Y Z).card = 15 ∧ 7 ≤ (extras x T {X, Y, Z}).ncard ∧ ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ v ∈ s, v ∈ t → v = X ∨ v = Y ∨ v = Z := by
  obtain ⟨L, hL, f, R⟩ := chain6 C h15 T le_rfl h6
  have hn : (allRays T X Y Z).card = L.n := by
    rw [← R.card]; congr 1; ext v; rw [mem_allRays]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, id, or_assoc]
  have h16 : L.n ≤ 16 := by omega
  have solved : lonely L = true ∨ ∀ y, Fits (starJob 6 L) y → Sol (starJob 6 L) y := by
    rcases List.mem_cons.1 hL with rfl | hL
    · exact Or.inr big6
    · exact starRuns_sound t6 L hL
  have run := solved.resolve_left (not_lonely C h R)
  have e15 : L.n = 15 := by
    by_contra n
    exact h (zero_of_job C R h16 (u := 6) (fun e => absurd e n) run)
  refine ⟨hn.trans e15, ?_, ?_⟩
  · by_contra n
    exact h (zero_of_job C R h16 (u := 6) (fun _ => by omega) run)
  · intro s hs t ht st v vs vt
    have ap := s6_apart
    simp only [apart, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ap
    have ap' := (ap L hL).resolve_left (by rw [e15]; decide)
    obtain ⟨b, hb, eb⟩ := R.mask s hs
    obtain ⟨b', hb', eb'⟩ := R.mask t ht
    obtain ⟨i, hi, rfl⟩ := R.cov s hs v vs
    have nb : b ≠ b' := by
      rintro rfl
      refine st (Finset.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)
      · obtain ⟨j, hj, rfl⟩ := R.cov s hs w hw; exact (eb' j hj).1 ((eb j hj).2 hw)
      · obtain ⟨j, hj, rfl⟩ := R.cov t ht w hw; exact (eb j hj).1 ((eb' j hj).2 hw)
    have i3 : i < 3 := by
      have b1 := (eb i hi).2 vs
      have b2 := (eb' i hi).2 vt
      have key : ∀ {b b' : ℕ}, b.testBit i = true → b'.testBit i = true → Nat.blt (Nat.land b b') 8 = true → i < 3 := fun {b b'} b1 b2 h => by
        by_contra n
        have h : b &&& b' < 2 ^ 3 := Nat.le_of_ble_eq_true h
        have : (b &&& b').testBit i = true := by rw [Nat.testBit_and, b1, b2]; rfl
        rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
        cases this
      rcases mem_pairs hb hb' nb with m | m
      · exact key b1 b2 (ap' _ m)
      · exact key b2 b1 (ap' _ m)
    have := R.mark i i3
    simpa using this

theorem seven_core [DecidableEq V] (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) (h7 : T.card = 7) : 16 ≤ (allRays T X Y Z).card := by
  by_contra n
  have h15 : (allRays T X Y Z).card ≤ 15 := by omega
  obtain ⟨L, hL, f, R⟩ := chain7 C h15 T le_rfl h7
  have hn : (allRays T X Y Z).card = L.n := by
    rw [← R.card]; congr 1; ext v; rw [mem_allRays]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, id, or_assoc]
  have run := (starRuns_sound t7 L hL).resolve_left (not_lonely C h R)
  have h16 : L.n ≤ 16 := by omega
  refine h ?_
  by_cases hf : (extras x T {X, Y, Z}).ncard ≤ 1000
  · exact zero_of_job C R h16 (u := 1000) (fun _ => hf) run
  · exfalso
    -- fifteen rays have at most 225 pairs
    have : (extras x T {X, Y, Z}).ncard ≤ (((allRays T X Y Z) ×ˢ (allRays T X Y Z)).image fun p : V × V => s(p.1, p.2)).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      rintro e ⟨a, ha, b, hb, -, -, -, -, -, rfl⟩
      rw [mem_covered] at ha hb
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨mem_allRays.2 (Or.inr (Or.inr (Or.inr ha))), mem_allRays.2 (Or.inr (Or.inr (Or.inr hb)))⟩, rfl⟩)
    have := this.trans Finset.card_image_le
    rw [Finset.card_product] at this
    have : (allRays T X Y Z).card * (allRays T X Y Z).card ≤ 15 * 15 := Nat.mul_le_mul h15 h15
    omega

end Search

/-! ### The theorem -/

/-- **The bounds.**  If the bases of three stars forbid `X = Y = Z = 0`, there are at least six bases and at least fifteen rays. -/
theorem bounds (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) : 6 ≤ T.card ∧ 15 ≤ (allRays T X Y Z).card := by
  classical
  have h1 := two_each C h
  have h2 := star_sum C
  have h3 := C.rays_ge
  refine ⟨by omega, ?_⟩
  by_contra n
  rcases Nat.lt_or_ge T.card 7 with h6 | h7
  · have := (six_core C h (by omega) (by omega)).1; omega
  · rcases Nat.lt_or_ge 7 T.card with h8 | h8
    · omega
    · have := seven_core C h (by omega); omega

/-- **Six bases**: exactly fifteen rays, exactly two bases at every centre, no two bases share a leaf (so the three stars are disjoint), and at least seven
extra right angles between leaves. -/
theorem six_bases (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) (h6 : T.card = 6) :
    (allRays T X Y Z).card = 15 ∧ ((star T X).card = 2 ∧ (star T Y).card = 2 ∧ (star T Z).card = 2) ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ v ∈ s, v ∈ t → v = X ∨ v = Y ∨ v = Z) ∧ 7 ≤ (extras x T {X, Y, Z}).ncard := by
  classical
  have h1 := two_each C h
  have h2 := star_sum C
  have h15 : (allRays T X Y Z).card ≤ 15 := by
    have a := star_rays C.rays C.base X
    have b := star_rays C.rays C.base Y
    have c := star_rays C.rays C.base Z
    have e : allRays T X Y Z ⊆ insert X ((star T X).biUnion id) ∪ insert Y ((star T Y).biUnion id) ∪ insert Z ((star T Z).biUnion id) := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, id, mem_star]
      rcases mem_allRays.1 hv with h | h | h | ⟨t, ht, h⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · rcases C.centre t ht with k | k | k
        exacts [Or.inl (Or.inl (Or.inr ⟨t, ⟨ht, k⟩, h⟩)), Or.inl (Or.inr (Or.inr ⟨t, ⟨ht, k⟩, h⟩)), Or.inr (Or.inr ⟨t, ⟨ht, k⟩, h⟩)]
    have h3 := (Finset.card_le_card e).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  obtain ⟨a, b, c⟩ := six_core C h h6 h15
  exact ⟨a, by omega, c, b⟩

/-- **More bases do not save rays**: with seven or more bases there are at least sixteen rays. -/
theorem seven_bases (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) (h7 : 7 ≤ T.card) : 16 ≤ (allRays T X Y Z).card := by
  classical
  have h3 := C.rays_ge
  rcases Nat.lt_or_ge 7 T.card with h8 | h8
  · omega
  · exact seven_core C h (by omega)

/-- **The minimum order**: with fifteen rays there are exactly six bases (and so everything in `six_bases` holds). -/
theorem fifteen_rays (C : Centred x X Y Z T) (h : ¬AllZero x T X Y Z) (h15 : (allRays T X Y Z).card = 15) : T.card = 6 := by
  have h1 := (bounds C h).1
  by_contra n
  have := seven_bases C h (by omega)
  omega

/-- The string 111 can never be forbidden by bases through the centres: the centres themselves meet every base. -/
theorem all_ones (C : Centred x X Y Z T) : ∃ c : Set V, NoRightAngle x c ∧ X ∈ c ∧ Y ∈ c ∧ Z ∈ c ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c := by
  refine ⟨{X, Y, Z}, ?_, by simp, by simp, by simp, fun t ht => ?_⟩
  · intro a ha b hb n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl n | exact C.XY | exact C.XZ | exact C.YZ | exact fun h => C.XY (StarsApart.sy h) | exact fun h => C.XZ (StarsApart.sy h) |
        exact fun h => C.YZ (StarsApart.sy h)
  · rcases C.centre t ht with h | h | h
    exacts [⟨X, h, by simp⟩, ⟨Y, h, by simp⟩, ⟨Z, h, by simp⟩]

end ThreeCentres
