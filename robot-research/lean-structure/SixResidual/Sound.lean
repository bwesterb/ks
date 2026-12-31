import SixResidual.Search

/-!
# The clauses hold in every world
-/

namespace SixSearch
open TwelveInterior

variable {p : ℕ → ℝ × ℝ} {P : Pat}

/-! ### Numbers of statements -/

lemma ble_of {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := by rw [Nat.ble_eq]; exact h
lemma beq_of {a b : ℕ} (h : a = b) : Nat.beq a b = true := by rw [Nat.beq_eq]; exact h

lemma flip_eq : ∀ X < 30, flip X = if X % 2 = 0 then X + 1 else X - 1 := by decide +kernel

lemma slg_flip {i X : ℕ} (hX : X < 30) : slg p i (flip X) = -slg p i X := by
  rw [flip_eq X hX]
  unfold slg
  by_cases h : X % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h, show (X + 1) / 2 = X / 2 by omega]
  · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_right h, show (X - 1) / 2 = X / 2 by omega, neg_neg]

lemma flip_lt {X : ℕ} (hX : X < 30) : flip X < 30 := by rw [flip_eq X hX]; split_ifs <;> omega

lemma holdL {i X Y : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (hX : X < 30) (hY : Y < 30) :
    Hold p (900 * (i - 1) + (30 * X + Y)) ↔ slg p i X ≤ slg p i Y := by
  unfold Hold
  rw [ite_eq_left (by omega), show (900 * (i - 1) + (30 * X + Y)) / 900 + 1 = i by omega,
    show (900 * (i - 1) + (30 * X + Y)) % 900 / 30 = X by omega,
    show (900 * (i - 1) + (30 * X + Y)) % 900 % 30 = Y by omega]

lemma aL_def (i X Y : ℕ) : aL i X Y = 900 * (i - 1) + if 30 * X + Y ≤ 30 * flip Y + flip X then 30 * X + Y
    else 30 * flip Y + flip X := by
  show 900 * (i - 1) + (bif Nat.ble (30 * X + Y) (30 * flip Y + flip X) then 30 * X + Y else 30 * flip Y + flip X) = _
  by_cases h : 30 * X + Y ≤ 30 * flip Y + flip X
  · rw [ite_eq_left h, ble_of h]; rfl
  · rw [ite_eq_right h, show Nat.ble (30 * X + Y) (30 * flip Y + flip X) = false by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]; rfl

lemma hL {i X Y : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (hX : X < 30) (hY : Y < 30) :
    aL i X Y < N ∧ (Hold p (aL i X Y) ↔ slg p i X ≤ slg p i Y) := by
  have fX := flip_lt hX
  have fY := flip_lt hY
  rw [aL_def]
  split_ifs with h
  · exact ⟨by unfold N; omega, holdL hi hX hY⟩
  · refine ⟨by unfold N; omega, ?_⟩
    rw [holdL hi fY fX, slg_flip hY, slg_flip hX, neg_le_neg_iff]

lemma srt_def (x y : ℕ) : srt x y = if x ≤ y then 15 * x + y else 15 * y + x := by
  show (bif Nat.ble x y then 15 * x + y else 15 * y + x) = _
  by_cases h : x ≤ y
  · rw [ite_eq_left h, ble_of h]; rfl
  · rw [ite_eq_right h, show Nat.ble x y = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]; rfl

lemma hQ {i x y : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (hx : x < 15) (hy : y < 15) :
    aQ i x y < N ∧ (Hold p (aQ i x y) ↔ Eqv p i x y) := by
  have key : ∀ x y, x < 15 → y < 15 → (Hold p (2700 + 225 * (i - 1) + (15 * x + y)) ↔ Eqv p i x y) := by
    intro x y hx hy
    unfold Hold
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (2700 + 225 * (i - 1) + (15 * x + y) - 2700) / 225 + 1 = i by omega,
      show (2700 + 225 * (i - 1) + (15 * x + y) - 2700) % 225 / 15 = x by omega,
      show (2700 + 225 * (i - 1) + (15 * x + y) - 2700) % 225 % 15 = y by omega]
  have e : aQ i x y = 2700 + 225 * (i - 1) + srt x y := rfl
  rw [e, srt_def]
  split_ifs with h
  · exact ⟨by unfold N; omega, key x y hx hy⟩
  · exact ⟨by unfold N; omega, (key y x hy hx).trans eqv_comm⟩

lemma hP {x y : ℕ} (hx : x < 15) (hy : y < 15) : aP x y < N ∧ (Hold p (aP x y) ↔ Perp p x y) := by
  have key : ∀ x y, x < 15 → y < 15 → (Hold p (3375 + (15 * x + y)) ↔ Perp p x y) := by
    intro x y hx hy
    unfold Hold
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (3375 + (15 * x + y) - 3375) / 15 = x by omega, show (3375 + (15 * x + y) - 3375) % 15 = y by omega]
  have e : aP x y = 3375 + srt x y := rfl
  rw [e, srt_def]
  split_ifs with h
  · exact ⟨by unfold N; omega, key x y hx hy⟩
  · exact ⟨by unfold N; omega, (key y x hy hx).trans perp_comm⟩

lemma hE {x y : ℕ} (hx : x < 15) (hy : y < 15) : aE x y < N ∧ (Hold p (aE x y) ↔ p x = p y) := by
  have key : ∀ x y, x < 15 → y < 15 → (Hold p (3600 + (15 * x + y)) ↔ p x = p y) := by
    intro x y hx hy
    unfold Hold
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (3600 + (15 * x + y) - 3600) / 15 = x by omega, show (3600 + (15 * x + y) - 3600) % 15 = y by omega]
  have e : aE x y = 3600 + srt x y := rfl
  rw [e, srt_def]
  split_ifs with h
  · exact ⟨by unfold N; omega, key x y hx hy⟩
  · exact ⟨by unfold N; omega, (key y x hy hx).trans eq_comm⟩

/-! ### Proving clauses literal by literal -/

/-- Some literal of the list is true. -/
def Tr (p : ℕ → ℝ × ℝ) (ls : List ℕ) : Prop := ∃ l ∈ ls, Lit N (Hold p) l

lemma tr_neg {v : ℕ} {ls : List ℕ} {A : Prop} (hv : v < N ∧ (Hold p v ↔ A)) (h : A → Tr p ls) : Tr p (neg v :: ls) := by
  by_cases hA : A
  · obtain ⟨l, hl, h⟩ := h hA; exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
  · refine ⟨neg v, List.mem_cons_self, Or.inr ?_⟩
    have e : neg v = v + 3825 := rfl
    have := hv.1
    unfold N at *
    rw [e]
    exact ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; exact fun h => hA (hv.2.1 h)⟩

lemma tr_pos {v : ℕ} {ls : List ℕ} {A : Prop} (hv : v < N ∧ (Hold p v ↔ A)) (h : ¬A → Tr p ls) : Tr p (v :: ls) := by
  by_cases hA : A
  · exact ⟨v, List.mem_cons_self, Or.inl ⟨hv.1, hv.2.2 hA⟩⟩
  · obtain ⟨l, hl, h⟩ := h hA; exact ⟨l, List.mem_cons_of_mem _ hl, h⟩

lemma tr_one {v : ℕ} {ls : List ℕ} {A : Prop} (hv : v < N ∧ (Hold p v ↔ A)) (h : A) : Tr p (v :: ls) :=
  tr_pos hv fun n => absurd h n

lemma mem_app {l m : List ℕ} {a : ℕ} : a ∈ app l m ↔ a ∈ l ∨ a ∈ m := by
  induction l with
  | nil => simp [app]
  | cons b l ih => simp [app, ih, or_assoc]

lemma tr_app {l m : List ℕ} (h : Tr p l ∨ Tr p m) : Tr p (app l m) := by
  rcases h with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  exacts [⟨a, mem_app.2 (Or.inl ha), h⟩, ⟨a, mem_app.2 (Or.inr ha), h⟩]

lemma tr_ite {b : Bool} {l : List ℕ} (hb : b = true) (h : Tr p l) : Tr p (bif b then l else []) := by rw [hb]; exact h

lemma tr_append {l m : List ℕ} (h : Tr p l ∨ Tr p m) : Tr p (l ++ m) := by
  rcases h with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  exacts [⟨a, List.mem_append_left _ ha, h⟩, ⟨a, List.mem_append_right _ ha, h⟩]

/-! ### Signs and logarithms -/

lemma beqB_iff {a b : Bool} : beqB a b = true ↔ a = b := by cases a <;> cases b <;> simp [beqB]

lemma sy_iff {C i x y : ℕ} : sy C i x y = true ↔ TwelveInterior.pos (oc C x) i = TwelveInterior.pos (oc C y) i := beqB_iff

section
variable (hp : World P p)
include hp

lemma val_eq' (i x : ℕ) : val i (p x) = if TwelveInterior.pos (oc P.C x) i then lg i (p x) else -lg i (p x) := by
  unfold val; rw [hp.oct x]

omit hp in
lemma slg_two (i x : ℕ) : slg p i (2 * x) = lg i (p x) := by
  unfold slg; rw [ite_eq_left (by omega), show 2 * x / 2 = x by omega]
omit hp in
lemma slg_two' (i x : ℕ) : slg p i (2 * x + 1) = -lg i (p x) := by
  unfold slg; rw [ite_eq_right (by omega), show (2 * x + 1) / 2 = x by omega]

omit hp in
lemma par_lt {i x y : ℕ} (hy : y < 15) : par P.C i x y < 30 := by
  unfold par; cases sy P.C i x y
  · show 2 * y + 1 < 30; omega
  · show 2 * y < 30; omega

lemma eqv_iff {i x y : ℕ} : Eqv p i x y ↔ slg p i (Nat.mul 2 x) = slg p i (par P.C i x y) := by
  rw [show Nat.mul 2 x = 2 * x from rfl, slg_two, Eqv, val_eq' hp, val_eq' hp]
  unfold par
  cases h : sy P.C i x y
  · have h' : TwelveInterior.pos (oc P.C x) i ≠ TwelveInterior.pos (oc P.C y) i := fun e => by
      rw [sy_iff.2 e] at h; simp at h
    show _ ↔ _ = slg p i (2 * y + 1)
    rw [slg_two']
    cases h1 : TwelveInterior.pos (oc P.C x) i <;> cases h2 : TwelveInterior.pos (oc P.C y) i <;> simp_all [neg_eq_iff_eq_neg]
  · have h' := sy_iff.1 h
    show _ ↔ _ = slg p i (2 * y)
    rw [slg_two, h']
    cases TwelveInterior.pos (oc P.C y) i <;> simp

lemma perp_ne {x y : ℕ} (h : Perp p x y) : oc P.C x ≠ oc P.C y := by
  have := (perp_facts (hp.ne x) (hp.ne y) h).1
  rwa [hp.oct x, hp.oct y] at this

lemma perp_exp {x y d : ℕ} (h : Perp p x y) (hd : dl P.C x y = d) :
    Real.exp (lg (cyc d) (p x) + lg (cyc d) (p y)) + Real.exp (-lg (cyc (cyc d)) (p x) - lg (cyc (cyc d)) (p y)) = 1 := by
  subst hd
  have := (perp_facts (hp.ne x) (hp.ne y) h).2
  rw [hp.oct x, hp.oct y] at this
  exact this

lemma perp_neg {x y d : ℕ} (h : Perp p x y) (hd : dl P.C x y = d) :
    lg (cyc d) (p x) + lg (cyc d) (p y) < 0 ∧ 0 < lg (cyc (cyc d)) (p x) + lg (cyc (cyc d)) (p y) := by
  have h1 := perp_exp hp h hd
  have a := Real.exp_pos (lg (cyc d) (p x) + lg (cyc d) (p y))
  have b := Real.exp_pos (-lg (cyc (cyc d)) (p x) - lg (cyc (cyc d)) (p y))
  have c := Real.exp_lt_one_iff.1 (show Real.exp (lg (cyc d) (p x) + lg (cyc d) (p y)) < 1 by linarith)
  have d := Real.exp_lt_one_iff.1 (show Real.exp (-lg (cyc (cyc d)) (p x) - lg (cyc (cyc d)) (p y)) < 1 by linarith)
  exact ⟨c, by linarith⟩
end

lemma lg_all {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (q : ℝ × ℝ) : lg i q + lg (cyc i) q + lg (cyc (cyc i)) q = 0 := by
  have := lg_sum q
  rcases hi with rfl | rfl | rfl <;> simp only [cyc, Nat.reduceMod, Nat.reduceAdd] <;> linarith

lemma slg_all {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (X : ℕ) : slg p i X + slg p (cyc i) X + slg p (cyc (cyc i)) X = 0 := by
  have := lg_all hi (p (X / 2))
  unfold slg; split_ifs <;> linarith

/-- The two exponents of equation (2) compare in opposite directions. -/
lemma exp_mono {u w u' w' : ℝ} (h : Real.exp u + Real.exp w = 1) (h' : Real.exp u' + Real.exp w' = 1) :
    u' ≤ u ↔ w ≤ w' := by
  rw [← Real.exp_le_exp, ← Real.exp_le_exp (x := w)]
  constructor <;> intro <;> linarith

/-- The three sums of signed log ratios of two orthogonal pairs compare in the same direction. -/
lemma sums_same (hp : World P p) {x y z w i m : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (hd : dl P.C x y = 1 ∨ dl P.C x y = 2 ∨ dl P.C x y = 3) (he : dl P.C x y = dl P.C z w)
    (h1 : Perp p x y) (h2 : Perp p z w)
    (h : slg p i (sr (dl P.C x y) i x) + slg p i (sr (dl P.C x y) i y) ≤
      slg p i (sr (dl P.C x y) i z) + slg p i (sr (dl P.C x y) i w)) :
    slg p m (sr (dl P.C x y) m x) + slg p m (sr (dl P.C x y) m y) ≤
      slg p m (sr (dl P.C x y) m z) + slg p m (sr (dl P.C x y) m w) := by
  have e1 := perp_exp hp h1 rfl
  have e2 := perp_exp hp h2 he.symm
  generalize dl P.C x y = d at *
  have mo := exp_mono e1 e2
  have mo' := exp_mono e2 e1
  have key : ∀ i, (i = 1 ∨ i = 2 ∨ i = 3) → ∀ x, slg p i (sr d i x) = if i = d then lg i (p x) else -lg i (p x) := by
    intro i _ x
    unfold sr
    by_cases h : i = d
    · rw [ite_eq_left h, beq_of h]; exact slg_two i x
    · rw [ite_eq_right h, show Nat.beq i d = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h]; exact slg_two' i x
  rw [key i hi, key i hi, key i hi, key i hi] at h
  rw [key m hm, key m hm, key m hm, key m hm]
  have sx := lg_all hd (p x); have sy := lg_all hd (p y); have sz := lg_all hd (p z); have sw := lg_all hd (p w)
  have ci : i = d ∨ i = cyc d ∨ i = cyc (cyc d) := by unfold cyc; omega
  have cm : m = d ∨ m = cyc d ∨ m = cyc (cyc d) := by unfold cyc; omega
  have n1 : cyc d ≠ d := by unfold cyc; omega
  have n2 : cyc (cyc d) ≠ d := by unfold cyc; omega
  -- everything in the sums at `d + 1` and `d + 2`
  have main : lg (cyc d) (p z) + lg (cyc d) (p w) ≤ lg (cyc d) (p x) + lg (cyc d) (p y) := by
    rcases ci with rfl | rfl | rfl
    · simp only [ite_true] at h
      by_contra hc
      push Not at hc
      have := mo'.1 hc.le
      linarith
    · simp only [n1, ite_false] at h; linarith
    · simp only [n2, ite_false] at h; exact mo.2 (by linarith)
  have main2 := mo.1 main
  rcases cm with rfl | rfl | rfl
  · simp only [ite_true]; linarith
  · simp only [n1, ite_false]; linarith
  · simp only [n2, ite_false]; linarith

lemma sr_lt {d i x : ℕ} (hx : x < 15) : sr d i x < 30 := by
  unfold sr; cases Nat.beq i d
  · show 2 * x + 1 < 30; omega
  · show 2 * x < 30; omega

lemma three_of {i : ℕ} (h : is3 i = true) : i = 1 ∨ i = 2 ∨ i = 3 := is3_iff.1 h

lemma tr_optE (hp : World P p) {x y : ℕ} (hx : x < 15) (hy : y < 15) (h : p x = p y) : Tr p (optE P.C x y) := by
  have e : oc P.C x = oc P.C y := by rw [← hp.oct, ← hp.oct, h]
  exact tr_ite (beq_of e) (tr_one (hE hx hy) h)

/-- **Every clause holds in every world.** -/
theorem desc_true (hp : World P p) (d : Desc) (hd : d.good P = true) : Tr p (d.lits P.C) := by
  have b15 : ∀ {x}, lt15 x = true ↔ x < 15 := blt_iff
  have b30 : ∀ {x}, lt30 x = true ↔ x < 30 := blt_iff
  have c1 : ∀ i, cyc i = 1 ∨ cyc i = 2 ∨ cyc i = 3 := fun i => cyc_mem
  cases d with
  | tot i X Y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b30] at hd
    obtain ⟨⟨hi, hX⟩, hY⟩ := hd
    exact tr_pos (hL hi hX hY) fun h => tr_one (hL hi hY hX) (le_of_not_ge h)
  | tr i X Y Z =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b30] at hd
    obtain ⟨⟨⟨hi, hX⟩, hY⟩, hZ⟩ := hd
    exact tr_neg (hL hi hX hY) fun h => tr_neg (hL hi hY hZ) fun h' => tr_one (hL hi hX hZ) (h.trans h')
  | sum i X Y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b30] at hd
    obtain ⟨⟨hi, hX⟩, hY⟩ := hd
    refine tr_neg (hL hi hX hY) fun h => tr_neg (hL (c1 _) hX hY) fun h' => tr_one (hL (c1 _) hY hX) ?_
    have := slg_all (p := p) hi X; have := slg_all (p := p) hi Y; linarith
  | sum0 i X Y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b30] at hd
    obtain ⟨⟨hi, hX⟩, hY⟩ := hd
    refine tr_neg (hL (by omega) hX hY) fun h => tr_neg (hL (by omega) hX hY) fun h' =>
      tr_neg (hL (by omega) hX hY) fun h'' => tr_one (hL hi hY hX) ?_
    have a := slg_all (p := p) (i := 1) (by omega) X; have b := slg_all (p := p) (i := 1) (by omega) Y
    simp only [cyc, Nat.reduceMod, Nat.reduceAdd] at a b
    rcases hi with rfl | rfl | rfl <;> linarith
  | g1a x y =>
    simp only [Desc.good, Bool.and_eq_true, b15] at hd
    obtain ⟨⟨hx, hy⟩, -⟩ := hd
    refine tr_neg (hP hx hy) fun h => tr_neg (hL (c1 _) (show 2 * y + 1 < 30 by omega) (show 2 * x < 30 by omega)) fun h' => ?_
    have := (perp_neg hp h rfl).1
    change slg p _ (2 * y + 1) ≤ slg p _ (2 * x) at h'
    rw [slg_two, slg_two'] at h'
    linarith
  | g1b x y =>
    simp only [Desc.good, Bool.and_eq_true, b15] at hd
    obtain ⟨⟨hx, hy⟩, -⟩ := hd
    refine tr_neg (hP hx hy) fun h => tr_neg (hL (c1 _) (show 2 * x < 30 by omega) (show 2 * y + 1 < 30 by omega)) fun h' => ?_
    have := (perp_neg hp h rfl).2
    change slg p _ (2 * x) ≤ slg p _ (2 * y + 1) at h'
    rw [slg_two, slg_two'] at h'
    linarith
  | unit x y =>
    simp only [Desc.good, Bool.and_eq_true, b15] at hd
    exact tr_one (hP hd.1.2 hd.2) (hp.unit x y hd.1.1)
  | side => exact tr_one (hQ (by omega) (by omega) (by omega)) (hp.side hd)
  | q1 i x y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b15] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    exact tr_neg (hQ hi hx hy) fun h => tr_one (hL hi (show 2 * x < 30 by omega) (par_lt hy)) ((eqv_iff hp).1 h).le
  | q2 i x y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b15] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    exact tr_neg (hQ hi hx hy) fun h => tr_one (hL hi (par_lt hy) (show 2 * x < 30 by omega)) ((eqv_iff hp).1 h).ge
  | q3 i x y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b15] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    exact tr_pos (hQ hi hx hy) fun h => tr_neg (hL hi (show 2 * x < 30 by omega) (par_lt hy)) fun h1 =>
      tr_neg (hL hi (par_lt hy) (show 2 * x < 30 by omega)) fun h2 => absurd ((eqv_iff hp).2 (le_antisymm h1 h2)) h
  | e1 i x y =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b15] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    exact tr_neg (hE hx hy) fun h => tr_one (hQ hi hx hy) (by unfold Eqv; rw [h])
  | e2 x y =>
    simp only [Desc.good, Bool.and_eq_true, b15, Nat.beq_eq] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    refine tr_pos (hE hx hy) fun h => tr_neg (hQ (by omega) hx hy) fun h1 => tr_neg (hQ (by omega) hx hy) fun h2 => ?_
    exact absurd (eq_of_two (hp.ne x) (hp.ne y) (by rw [hp.oct, hp.oct, ho]) (i := 0) (j := 1) (by decide) h1 h2) h
  | esub x y z =>
    simp only [Desc.good, Bool.and_eq_true, b15] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    exact tr_neg (hE hx hy) fun h => tr_neg (hP hx hz) fun h1 => tr_one (hP hy hz) (by unfold Perp at *; rwa [← h])
  | g4 i x y z =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b15, sy_iff] at hd
    obtain ⟨⟨⟨⟨hi, hx⟩, hy⟩, hz⟩, hs⟩ := hd
    refine tr_neg (hQ hi hx hy) fun h => tr_neg (hP hx hz) fun h1 => tr_neg (hP hy hz) fun h2 => tr_optE hp hx hy ?_
    by_contra hne
    obtain ⟨j, rfl⟩ := fin_label hi
    exact no_common (hp.ne z) hne j ((same_iff_val (hp.ne x) (hp.ne y) j).2 ⟨by rw [hp.oct, hp.oct, hs], h⟩) h1 h2
  | g2 x y u w =>
    simp only [Desc.good, Bool.and_eq_true, b15] at hd
    obtain ⟨⟨⟨hx, hy⟩, hu⟩, hw⟩ := hd
    refine tr_neg (hP hx hu) fun h1 => tr_neg (hP hx hw) fun h2 => tr_neg (hP hy hu) fun h3 => tr_neg (hP hy hw) fun h4 =>
      tr_app ?_
    by_cases a : p x = p y
    · exact Or.inl (tr_optE hp hx hy a)
    by_cases b : p u = p w
    · exact Or.inr (tr_optE hp hu hw b)
    exact absurd (no_square a b h1 h2 h3 h4) id
  | mono x y z w i m s h =>
    simp only [Desc.good, Bool.and_eq_true, is3_iff, b15, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hw⟩, hi⟩, hm⟩, ho⟩, -⟩, he⟩ := hd
    have hdl : dl P.C x y = 1 ∨ dl P.C x y = 2 ∨ dl P.C x y = 3 := lab_mem ho
    have hz' : (bif s then w else z) < 15 := by cases s <;> assumption
    have hw' : (bif s then z else w) < 15 := by cases s <;> assumption
    refine tr_neg (hP hx hy) fun h1 => tr_neg (hP hz hw) fun h2 => tr_neg (hL hi (sr_lt hx) (sr_lt hz)) fun h3 =>
      tr_neg (hL hi (sr_lt hy) (sr_lt hw)) fun h4 => tr_neg (hL hm (sr_lt hz') (sr_lt hx)) fun h5 =>
      tr_neg (hL hm (sr_lt hw') (sr_lt hy)) fun h6 => ?_
    have k1 := sums_same hp hi hm hdl he h1 h2 (add_le_add h3 h4)
    have k2 : slg p m (sr (dl P.C x y) m z) + slg p m (sr (dl P.C x y) m w) ≤
        slg p m (sr (dl P.C x y) m x) + slg p m (sr (dl P.C x y) m y) := by
      cases s
      · exact add_le_add h5 h6
      · rw [add_comm]; exact add_le_add h5 h6
    have k3 := sums_same hp hm hi (by rw [← he]; exact hdl) he.symm h2 h1 (by rw [← he]; exact k2)
    rw [← he] at k3
    have k4 : slg p m (sr (dl P.C x y) m (bif s then w else z)) + slg p m (sr (dl P.C x y) m (bif s then z else w)) =
        slg p m (sr (dl P.C x y) m z) + slg p m (sr (dl P.C x y) m w) := by
      cases s
      · rfl
      · exact add_comm _ _
    by_cases a : h = 0
    · rw [show Nat.beq h 0 = true from beq_of a]; exact tr_one (hL hi (sr_lt hz) (sr_lt hx)) (by linarith)
    rw [show Nat.beq h 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact a]
    by_cases b : h = 1
    · rw [show Nat.beq h 1 = true from beq_of b]; exact tr_one (hL hi (sr_lt hw) (sr_lt hy)) (by linarith)
    rw [show Nat.beq h 1 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact b]
    by_cases c : h = 2
    · rw [show Nat.beq h 2 = true from beq_of c]; exact tr_one (hL hm (sr_lt hx) (sr_lt hz')) (by linarith)
    rw [show Nat.beq h 2 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact c]
    exact tr_one (hL hm (sr_lt hy) (sr_lt hw')) (by linarith)
  | row a xs h => exact hp.row a xs h hd

/-- The clause as a number holds. -/
theorem mask_true (hp : World P p) (d : Desc) (hd : d.good P = true) : True' N (Hold p) (maskOf (d.lits P.C)) := by
  obtain ⟨l, hl, h⟩ := desc_true hp d hd
  exact ⟨l, testBit_maskOf.2 hl, h⟩

end SixSearch
