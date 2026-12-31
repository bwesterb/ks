import SevenFrames.Sound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The equations of the logarithms (section 3 of 057e): a certificate is sound

The cost of an entry that is not 0 is `-log |entry|`.  An equation with exactly two terms that are not 0 says that two sums of
costs are equal.  A certificate adds such equations; the result says that a nonempty sum of positive costs is 0.
-/

namespace SevenFrames

variable {P : Pat} {excs : List ℕ} {G : ℕ → ℕ → ℝ} {sl : ℕ → ℕ → ℕ}

/-- The cost of a real number. -/
noncomputable def cost (r : ℝ) : ℝ := -Real.log |r|

lemma cost_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : cost (r * s) = cost r + cost s := by
  unfold cost; rw [abs_mul, Real.log_mul (abs_ne_zero.2 hr) (abs_ne_zero.2 hs)]; ring
lemma cost_neg (r : ℝ) : cost (-r) = cost r := by unfold cost; rw [abs_neg]
lemma cost_one : cost 1 = 0 := by simp [cost]
lemma cost_eq {r s : ℝ} (h : r + s = 0) : cost r = cost s := by
  rw [show r = -s by linarith, cost_neg]
lemma cost_pos {r : ℝ} (h0 : r ≠ 0) (h1 : |r| < 1) : 0 < cost r := by
  unfold cost; have := Real.log_neg (abs_pos.2 h0) h1; linarith

/-- The cost of the pair number `n`. -/
noncomputable def cst (G : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := cost (G (unp n).1 (unp n).2)
noncomputable def total (G : ℕ → ℕ → ℝ) (L : List ℕ) : ℝ := (L.map (cst G)).sum

lemma total_nil : total G [] = 0 := rfl
lemma total_app (L M : List ℕ) : total G (L ++ M) = total G L + total G M := by simp [total]

/-! ### Exactly two terms -/

/-- A term: its value, whether it is not 0, its unknowns. -/
abbrev Item := ℝ × Bool × List ℕ
def Item.good (G : ℕ → ℕ → ℝ) (t : Item) : Prop := (t.2.1 = true → t.1 ≠ 0 ∧ total G t.2.2 = cost t.1) ∧ (t.2.1 = false → t.1 = 0)
def kept : List Item → List (List ℕ)
  | [] => []
  | t :: ts => (bif t.2.1 then [t.2.2] else []) ++ kept ts
def vals : List Item → ℝ
  | [] => 0
  | t :: ts => t.1 + vals ts

lemma kept0 : ∀ ts : List Item, (∀ t ∈ ts, t.good G) → kept ts = [] → vals ts = 0
  | [], _, _ => rfl
  | (r, b, l) :: ts, hg, h => by
    have h1 := hg _ (List.mem_cons_self ..)
    cases b
    · have := kept0 ts (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (by simpa [kept] using h)
      have h3 : r = 0 := h1.2 rfl
      simp [vals, this, h3]
    · simp [kept] at h

lemma kept1 : ∀ ts : List Item, (∀ t ∈ ts, t.good G) → ∀ A, kept ts = [A] → total G A = cost (vals ts)
  | [], _, _, h => by simp [kept] at h
  | (r, b, l) :: ts, hg, A, h => by
    have h1 := hg _ (List.mem_cons_self ..)
    have h2 := fun t ht => hg t (List.mem_cons_of_mem _ ht)
    cases b
    · have := kept1 ts h2 A (by simpa [kept] using h)
      have h3 : r = 0 := h1.2 rfl
      simp [vals, this, h3]
    · simp only [kept, Bool.cond_true, List.singleton_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp [vals, kept0 ts h2 h, (h1.1 rfl).2]

lemma kept2 : ∀ ts : List Item, (∀ t ∈ ts, t.good G) → ∀ A B, kept ts = [A, B] → vals ts = 0 → total G A = total G B
  | [], _, _, _, h, _ => by simp [kept] at h
  | (r, b, l) :: ts, hg, A, B, h, h0 => by
    have h1 := hg _ (List.mem_cons_self ..)
    have h2 := fun t ht => hg t (List.mem_cons_of_mem _ ht)
    cases b
    · refine kept2 ts h2 A B (by simpa [kept] using h) ?_
      have h3 : r = 0 := h1.2 rfl
      simpa [vals, h3] using h0
    · simp only [kept, Bool.cond_true, List.singleton_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [(h1.1 rfl).2, kept1 ts h2 B h]
      exact cost_eq h0

/-! ### Lists of unknowns as numbers -/

def rep (k : ℕ) (l : List ℕ) : List ℕ := Nat.rec [] (fun _ r => l ++ r) k

lemma total_rep {k : ℕ} {A B : List ℕ} (h : total G A = total G B) : total G (rep k A) = total G (rep k B) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show total G (A ++ rep k A) = total G (B ++ rep k B)
    rw [total_app, total_app, h, ih]

lemma enc_cons (u : ℕ) (l : List ℕ) : enc (u :: l) = 2 ^ (20 * u) + enc l := by
  show 1 <<< (20 * u) + enc l = _
  rw [Nat.one_shiftLeft]

lemma enc_app (A B : List ℕ) : enc (A ++ B) = enc A + enc B := by
  induction A with
  | nil => simp [enc]
  | cons a A ih => rw [List.cons_append, enc_cons, enc_cons, ih, add_assoc]

lemma enc_rep (k : ℕ) (A L : List ℕ) : enc (rep k A ++ L) = k * enc A + enc L := by
  rw [enc_app]
  congr 1
  induction k with
  | zero => simp [rep, enc]
  | succ k ih => show enc (A ++ rep k A) = _; rw [enc_app, ih]; ring

lemma length_rep (k : ℕ) (A L : List ℕ) : (rep k A ++ L).length = k * A.length + L.length := by
  rw [List.length_append]
  congr 1
  induction k with
  | zero => simp [rep]
  | succ k ih => show (A ++ rep k A).length = _; rw [List.length_append, ih]; ring

/-- Digit number `u` of the number counts `u`. -/
lemma enc_split (u : ℕ) (l : List ℕ) : ∃ lo hi, enc l = lo + 2 ^ (20 * u) * (l.count u + 2 ^ 20 * hi) ∧ 2 ^ 20 * lo ≤ l.length * 2 ^ (20 * u) := by
  induction l with
  | nil => exact ⟨0, 0, by simp [enc], by simp⟩
  | cons a l ih =>
    obtain ⟨lo, hi, h1, h2⟩ := ih
    rcases lt_trichotomy a u with h | h | h
    · refine ⟨2 ^ (20 * a) + lo, hi, ?_, ?_⟩
      · rw [enc_cons, h1, List.count_cons_of_ne (by omega)]; ring
      · have : 2 ^ 20 * 2 ^ (20 * a) ≤ 2 ^ (20 * u) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [List.length_cons]; linarith
    · subst h
      refine ⟨lo, hi, by rw [enc_cons, h1, List.count_cons_self]; ring, ?_⟩
      rw [List.length_cons]; linarith [Nat.zero_le (2 ^ (20 * a))]
    · refine ⟨lo, 2 ^ (20 * (a - u - 1)) + hi, ?_, ?_⟩
      · have : 2 ^ (20 * a) = 2 ^ (20 * u) * (2 ^ 20 * 2 ^ (20 * (a - u - 1))) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [enc_cons, h1, List.count_cons_of_ne (by omega), this]; ring
      · rw [List.length_cons]; linarith [Nat.zero_le (2 ^ (20 * u))]

lemma enc_digit {u : ℕ} {l : List ℕ} (h : l.length < 2 ^ 20) : enc l / 2 ^ (20 * u) % 2 ^ 20 = l.count u := by
  obtain ⟨lo, hi, h1, h2⟩ := enc_split u l
  have hp : 0 < 2 ^ (20 * u) := by positivity
  have hlo : lo < 2 ^ (20 * u) := by
    by_contra hc
    have h3 : 2 ^ 20 * 2 ^ (20 * u) ≤ 2 ^ 20 * lo := Nat.mul_le_mul_left _ (not_lt.1 hc)
    have h4 : l.length * 2 ^ (20 * u) < 2 ^ 20 * 2 ^ (20 * u) := Nat.mul_lt_mul_of_pos_right h hp
    linarith
  rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt List.count_le_length h)

/-- **The number determines the list up to the order.** -/
theorem enc_perm {l m : List ℕ} (hl : l.length < 2 ^ 20) (hm : m.length < 2 ^ 20) (h : enc l = enc m) : l.Perm m :=
  List.perm_iff_count.2 fun u => by rw [← enc_digit hl, ← enc_digit hm, h]

/-! ### The entries of a table -/

section
variable {t : ℕ} {V : List ℕ} (hp : World P excs G sl) (hV : ∀ i ∈ V, ∀ j ∈ V, P.dj i j = true → sl i j = tab t i j)
include hp

lemma un_total {x y : ℕ} (hx : x < 21) (hy : y < 21) : total G (un P.sh x y) = cost (G x y) := by
  unfold un
  by_cases h : x = y
  · subst h; rw [beq_ite]; simp [one' hp hx rfl, cost_one, total]
  · by_cases h' : P.sh = true ∧ min x y = 15 ∧ max x y = 18
    · have hG : G x y = 1 := by
        have h1 := (hp.sh1 h'.1).1
        rcases le_total x y with h2 | h2
        · rw [min_eq_left h2, max_eq_right h2] at h'; rw [h'.2.1, h'.2.2]; exact h1
        · rw [min_eq_right h2, max_eq_left h2] at h'; rw [h'.2.1, h'.2.2, hp.symm]; exact h1
      have : (beq x y || (P.sh && beq (Nat.min x y) 15 && beq (Nat.max x y) 18)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff]; exact Or.inr ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩
      rw [this, hG, cost_one]; rfl
    · have : (beq x y || (P.sh && beq (Nat.min x y) 15 && beq (Nat.max x y) 18)) = false := by
        rw [← Bool.not_eq_true]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff]
        rintro (h1 | h1)
        · exact h h1
        · exact h' ⟨h1.1.1, h1.1.2, h1.2⟩
      rw [this, Bool.cond_false]
      by_cases hlt : x < y
      · rw [blt_iff.2 hlt]; simp [total, cst, unp_pr y hy x hlt]
      · have : blt x y = false := by rw [← Bool.not_eq_true, blt_iff]; exact hlt
        rw [this]; simp [total, cst, unp_pr x hx y (by omega), hp.symm y x]

include hV

lemma nz_iff {x y : ℕ} (hx : x < 21) (hy : y < 21) (hxV : bs x ∈ V) (hyV : bs y ∈ V) :
    nz P.sh t x y = true ↔ G x y ≠ 0 := by
  unfold nz
  simp only
  by_cases h : bs x = bs y
  · rw [beq_iff.2 h, Bool.cond_true, beq_iff, one' hp hx h]; simp
  · rw [beq_false.2 h, Bool.cond_false]
    change (bif P.sp (bs x) (bs y) then _ else _) = true ↔ _
    by_cases hs : P.sp (bs x) (bs y) = true
    · rw [hs, Bool.cond_true]
      obtain ⟨hs, hb⟩ := sp_iff.1 hs
      obtain ⟨a1, a2, a3, a4, a5⟩ := hp.sh1 hs
      obtain ⟨b1, b2, b3, b4⟩ := hp.sh2 hs
      have hsx := st_lt x
      have hsy := st_lt y
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff, bne_iff]
      rw [← ray x, ← ray y] 
      simp only [st_ry (st_lt _)]
      generalize st x = a at *
      generalize st y = b at *
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> clear h1 h2
      · interval_cases a <;> interval_cases b <;> simp only [ry_eq] <;> norm_num [a1, a2, a3, a4, a5, b1, b2, b3, b4]
      · rw [hp.symm]
        interval_cases a <;> interval_cases b <;> simp only [ry_eq] <;> norm_num [a1, a2, a3, a4, a5, b1, b2, b3, b4]
    · have hd : P.dj (bs x) (bs y) = true := dj_iff.2 ⟨bs_lt hx, bs_lt hy, h, by simpa using hs⟩
      have hd' : P.dj (bs y) (bs x) = true := by
        rw [dj_iff, ← Bool.not_eq_true, sp_iff] at hd ⊢; tauto
      rw [Bool.not_eq_true] at hs
      rw [hs, Bool.cond_false, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, beq_iff, beq_iff, not_iff_not, zero' hp hd,
        hV _ hxV _ hyV hd, hV _ hyV _ hxV hd']

/-- A single entry as a term. -/
lemma good1 {x y : ℕ} (hx : x < 21) (hy : y < 21) (hxV : bs x ∈ V) (hyV : bs y ∈ V) :
    Item.good G (-G x y, nz P.sh t x y, un P.sh x y) := by
  have h := nz_iff hp hV hx hy hxV hyV
  constructor
  · intro h1; exact ⟨neg_ne_zero.2 (h.1 h1), by rw [un_total hp hx hy, cost_neg]⟩
  · intro h1
    have : ¬G x y ≠ 0 := by rw [← h]; simpa using h1
    simpa using this

/-- A product of two entries as a term. -/
lemma good2 {x y z w : ℕ} (hx : x < 21) (hy : y < 21) (hz : z < 21) (hw : w < 21) (hxV : bs x ∈ V) (hyV : bs y ∈ V)
    (hzV : bs z ∈ V) (hwV : bs w ∈ V) :
    Item.good G (G x y * G z w, nz P.sh t x y && nz P.sh t z w, un P.sh x y ++ un P.sh z w) := by
  have h := nz_iff hp hV hx hy hxV hyV
  have h' := nz_iff hp hV hz hw hzV hwV
  constructor
  · intro h1
    rw [Bool.and_eq_true, h, h'] at h1
    exact ⟨mul_ne_zero h1.1 h1.2, by rw [total_app, un_total hp hx hy, un_total hp hz hw, cost_mul h1.1 h1.2]⟩
  · intro h1
    have : ¬(G x y ≠ 0 ∧ G z w ≠ 0) := by rw [← h, ← h', ← Bool.and_eq_true]; simpa using h1
    simp only
    by_contra h2
    exact this (mul_ne_zero_iff.1 h2)

lemma good2' {x y z w : ℕ} (hx : x < 21) (hy : y < 21) (hz : z < 21) (hw : w < 21) (hxV : bs x ∈ V) (hyV : bs y ∈ V)
    (hzV : bs z ∈ V) (hwV : bs w ∈ V) :
    Item.good G (-(G x y * G z w), nz P.sh t x y && nz P.sh t z w, un P.sh x y ++ un P.sh z w) := by
  have h := good2 hp hV hx hy hz hw hxV hyV hzV hwV
  exact ⟨fun h1 => ⟨neg_ne_zero.2 (h.1 h1).1, by rw [cost_neg]; exact (h.1 h1).2⟩, fun h1 => by simpa using h.2 h1⟩

/-- **An equation with exactly two terms.** -/
lemma terms_eq (e : Bool × ℕ × ℕ × ℕ) (he : eqOK V e = true) (A B : List ℕ) (h : terms P.sh t e = [A, B]) :
    total G A = total G B := by
  obtain ⟨b, x, y, j⟩ := e
  cases b
  · simp only [eqOK, Bool.and_eq_true, blt_iff, memB_iff, Bool.cond_false, bne_iff] at he
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hj⟩, hxV⟩, hyV⟩, hb⟩ := he
    have hc := hp.cof x y hx hy hb
    have rx := rot_lt hx; have ry := rot_lt hy
    refine kept2 [(G (rot x) (rot y) * G (rot (rot x)) (rot (rot y)), nz P.sh t (rot x) (rot y) && nz P.sh t (rot (rot x)) (rot (rot y)), un P.sh (rot x) (rot y) ++ un P.sh (rot (rot x)) (rot (rot y))),
      (-(G (rot x) (rot (rot y)) * G (rot (rot x)) (rot y)), nz P.sh t (rot x) (rot (rot y)) && nz P.sh t (rot (rot x)) (rot y), un P.sh (rot x) (rot (rot y)) ++ un P.sh (rot (rot x)) (rot y)), (-G x y, nz P.sh t x y, un P.sh x y)] ?_ A B
      (by rw [← h]; simp only [kept, terms, List.append_nil]) (by simp only [vals]; linarith)
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · apply good2 hp hV <;> (try simp only [bs_rot]) <;> first | assumption | exact rot_lt ‹_›
    · apply good2' hp hV <;> (try simp only [bs_rot]) <;> first | assumption | exact rot_lt ‹_›
    · exact good1 hp hV hx hy hxV hyV
  · simp only [eqOK, Bool.and_eq_true, blt_iff, memB_iff, Bool.cond_true, bne_iff] at he
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hj⟩, hxV⟩, hyV⟩, ⟨hjV, -⟩, -⟩ := he
    have hc := hp.par x y j hx hy hj
    refine kept2 [(G x (SevenFrames.ry j 0) * G (SevenFrames.ry j 0) y, nz P.sh t x (SevenFrames.ry j 0) && nz P.sh t (SevenFrames.ry j 0) y, un P.sh x (SevenFrames.ry j 0) ++ un P.sh (SevenFrames.ry j 0) y), (G x (SevenFrames.ry j 1) * G (SevenFrames.ry j 1) y, nz P.sh t x (SevenFrames.ry j 1) && nz P.sh t (SevenFrames.ry j 1) y, un P.sh x (SevenFrames.ry j 1) ++ un P.sh (SevenFrames.ry j 1) y),
      (G x (SevenFrames.ry j 2) * G (SevenFrames.ry j 2) y, nz P.sh t x (SevenFrames.ry j 2) && nz P.sh t (SevenFrames.ry j 2) y, un P.sh x (SevenFrames.ry j 2) ++ un P.sh (SevenFrames.ry j 2) y), (-G x y, nz P.sh t x y, un P.sh x y)] ?_ A B
      (by rw [← h]; simp only [kept, terms, List.append_nil]) (by simp only [vals]; linarith)
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · apply good2 hp hV <;> first | assumption | exact ry_lt hj (by norm_num) | (rw [bs_ry (by norm_num)]; exact hjV)
    · apply good2 hp hV <;> first | assumption | exact ry_lt hj (by norm_num) | (rw [bs_ry (by norm_num)]; exact hjV)
    · apply good2 hp hV <;> first | assumption | exact ry_lt hj (by norm_num) | (rw [bs_ry (by norm_num)]; exact hjV)
    · exact good1 hp hV hx hy hxV hyV

/-- The sides of the sum of all equations, as lists. -/
lemma sides_eq : ∀ (es : List ((Bool × ℕ × ℕ × ℕ) × Bool × ℕ)), (∀ e ∈ es, eqOK V e.1 = true) → ∀ L l R r,
    sides P.sh t es = some ((L, l), R, r) →
      ∃ L' R' : List ℕ, enc L' = L ∧ L'.length = l ∧ enc R' = R ∧ R'.length = r ∧ total G L' = total G R'
  | [], _, L, l, R, r, h => by
    simp only [sides, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exact ⟨[], [], rfl, rfl, rfl, rfl, rfl⟩
  | (e, d, k) :: es, he, L, l, R, r, h => by
    unfold sides at h
    split at h
    · rename_i A B L1 l1 R1 r1 h1 h2
      have h3 := terms_eq hp hV e (he _ (List.mem_cons_self ..)) A B h1
      obtain ⟨L', R', a1, a2, a3, a4, a5⟩ := sides_eq es (fun e h => he e (List.mem_cons_of_mem _ h)) _ _ _ _ h2
      cases d
      · simp only [Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨rep k B ++ L', rep k A ++ R', by rw [enc_rep, a1]; rfl, by rw [length_rep, a2]; rfl, by rw [enc_rep, a3]; rfl,
          by rw [length_rep, a4]; rfl, by rw [total_app, total_app, a5, total_rep h3]⟩
      · simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨rep k A ++ L', rep k B ++ R', by rw [enc_rep, a1]; rfl, by rw [length_rep, a2]; rfl, by rw [enc_rep, a3]; rfl,
          by rw [length_rep, a4]; rfl, by rw [total_app, total_app, a5, total_rep h3]⟩
    · simp at h

/-- An entry that is not 0, in a row with another entry that is not 0, has a positive cost. -/
lemma pos_of_ok {q : ℕ × ℕ} (h : posOK P.sh V t q = true) : 0 < cost (G q.1 q.2) := by
  obtain ⟨x, y⟩ := q
  simp only [posOK, Bool.and_eq_true, Bool.or_eq_true, blt_iff, memB_iff, bne_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hxV, hyV⟩, hb⟩, hx⟩, hy⟩, h1⟩, h2⟩ := h
  rw [nz_iff hp hV hx hy hxV hyV] at h1
  rw [nz_iff hp hV hx (rot_lt hy) hxV (by rwa [bs_rot]), nz_iff hp hV hx (rot_lt (rot_lt hy)) hxV (by rwa [bs_rot, bs_rot])] at h2
  have h3 := hp.par x x (bs y) hx hx (bs_lt hy)
  rw [one' hp hx rfl, ite_eq_left rfl, hp.symm _ x, hp.symm _ x, hp.symm _ x] at h3
  refine cost_pos h1 ?_
  rw [← sq_lt_one_iff_abs_lt_one]
  have hs := st_lt y
  have e1 : rot y = ry (bs y) ((st y + 1) % 3) := rfl
  have e2 : rot (rot y) = ry (bs y) ((st y + 2) % 3) := by
    show 3 * ((3 * (y / 3) + (y % 3 + 1) % 3) / 3) + ((3 * (y / 3) + (y % 3 + 1) % 3) % 3 + 1) % 3 = 3 * (y / 3) + (y % 3 + 2) % 3
    omega
  rw [e2, e1] at h2
  simp only at *
  have key : G x y ^ 2 + (G x (ry (bs y) ((st y + 1) % 3)) ^ 2 + G x (ry (bs y) ((st y + 2) % 3)) ^ 2) = 1 := by
    conv_lhs => enter [1, 1]; rw [← ray y]
    generalize st y = s at *
    interval_cases s <;> norm_num <;> linarith
  have : 0 < G x (ry (bs y) ((st y + 1) % 3)) ^ 2 + G x (ry (bs y) ((st y + 2) % 3)) ^ 2 := by
    rcases h2 with h2 | h2 <;> positivity
  linarith

end

/-- **Certificates are sound.** -/
theorem certSound : CertSound := by
  intro P excs G sl hp c hc
  by_contra hn
  push Not at hn
  have hV : ∀ i ∈ c.V, ∀ j ∈ c.V, P.dj i j = true → sl i j = tab c.t i j := hn
  simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hc
  split at h3
  · rename_i L l R r p ps e1 e2
    obtain ⟨L', R', rfl, rfl, rfl, rfl, hLR⟩ := sides_eq hp hV c.eqs h1 _ _ _ _ e1
    simp only [Bool.and_eq_true, beq_iff, blt_iff, Nat.add_eq] at h3
    have hperm : L'.Perm (unS (p :: ps) ++ R') :=
      enc_perm (by have := h3.1.2; norm_num; exact this) (by rw [List.length_append]; have := h3.2; norm_num; exact this)
        (by rw [enc_app]; exact h3.1.1)
    have ht : total G L' = total G (((p :: ps).map fun q => bif blt q.1 q.2 then pr q.1 q.2 else pr q.2 q.1) ++ R') := by
      unfold total; exact (hperm.map _).sum_eq
    rw [total_app] at ht
    have hz : total G ((p :: ps).map fun q => bif blt q.1 q.2 then pr q.1 q.2 else pr q.2 q.1) = 0 := by linarith
    rw [e2] at h2
    have hpos : ∀ q ∈ p :: ps, 0 < cst G (bif blt q.1 q.2 then pr q.1 q.2 else pr q.2 q.1) := by
      intro q hq
      have h4 := h2 q hq
      have h5 := pos_of_ok hp hV h4
      simp only [posOK, Bool.and_eq_true, blt_iff, bne_iff] at h4
      obtain ⟨⟨⟨⟨⟨-, hb⟩, hx⟩, hy⟩, -⟩, -⟩ := h4
      by_cases hlt : q.1 < q.2
      · rw [blt_iff.2 hlt]; simpa [cst, unp_pr _ hy _ hlt] using h5
      · have : blt q.1 q.2 = false := by rw [← Bool.not_eq_true, blt_iff]; exact hlt
        have hne : q.1 ≠ q.2 := fun h => hb (by rw [h])
        rw [this]; simpa [cst, unp_pr _ hx _ (by omega : q.2 < q.1), hp.symm q.2 q.1] using h5
    unfold total at hz
    rw [List.map_map] at hz
    have : 0 < (List.map (cst G ∘ fun q => bif blt q.1 q.2 then pr q.1 q.2 else pr q.2 q.1) (p :: ps)).sum := by
      apply List.sum_pos
      · intro r hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        exact hpos q hq
      · simp
    linarith
  · simp at h3

end SevenFrames
