import FourLoose.Contacts
import FourLoose.CanonData

/-!
# Right angles between four loose bases (section 4)

Slots of the four bases are numbered `0 … 11`, slot `j` of the base `a` is `3 * a + j`.  Up to renumbering, the right angles between different bases are
among one of 16 patterns; for each of them the smallest sets of forbidden slots without a choice are listed.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

lemma beqT {a b : ℕ} : (Nat.beq a b = true) ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
lemma beqF {a b : ℕ} : (Nat.beq a b = false) ↔ a ≠ b := by rw [← Bool.not_eq_true, beqT]

/-- Four bases, twelve different rays. -/
structure Four (z : ℕ → E) : Prop where
  ne : ∀ p < 12, z p ≠ 0
  np : ∀ p < 12, ∀ q < 12, p ≠ q → ∀ r : ℝ, z q ≠ r • z p
  on : ∀ p < 12, ∀ q < 12, p ≠ q → p / 3 = q / 3 → ⟪z p, z q⟫_ℝ = 0

/-- The image of the slot `p` under the renumbering `g`. -/
def pm (g p : ℕ) : ℕ := g / 16 ^ p % 16

/-- `f` permutes the twelve slots and keeps the bases together. -/
def Good (f : ℕ → ℕ) : Prop := ∀ p < 12, f p < 12 ∧ ∀ q < 12, (f p = f q → p = q) ∧ (p / 3 = q / 3 ↔ f p / 3 = f q / 3)

lemma Good.comp {f g : ℕ → ℕ} (hf : Good f) (hg : Good g) : Good fun p => f (g p) := fun p hp =>
  ⟨(hf _ (hg p hp).1).1, fun q hq =>
    have a := (hg p hp).2 q hq
    have b := (hf _ (hg p hp).1).2 _ (hg q hq).1
    ⟨fun h => a.1 (b.1 h), a.2.trans b.2⟩⟩

lemma good_id : Good fun p => p := fun p hp => ⟨hp, fun q _ => ⟨id, Iff.rfl⟩⟩

def goodB (g : ℕ) : Bool := (List.range 12).all fun p => Nat.blt (pm g p) 12 && (List.range 12).all fun q =>
  (!Nat.beq (pm g p) (pm g q) || Nat.beq p q) && (Nat.beq (p / 3) (q / 3) == Nat.beq (pm g p / 3) (pm g q / 3))

lemma good_of {g : ℕ} (h : goodB g = true) : Good (pm g) := by
  simp only [goodB, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at h
  intro p hp
  refine ⟨(h p hp).1, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := (h p hp).2 q hq
  constructor
  · intro e
    simpa [beqT, beqF, e] using h1
  · have := eq_of_beq h2
    rwa [Bool.eq_iff_iff, beqT, beqT] at this

/-- The number of the renumbering `i`. -/
def perm (i : ℕ) : ℕ := perms.getD i 0

lemma perms_good : ∀ g ∈ perms, Good (pm g) := fun g hg => good_of (List.all_eq_true.1 (by decide +kernel : perms.all goodB = true) g hg)

lemma Four.move {z : ℕ → E} (hz : Four z) {g : ℕ → ℕ} (hg : Good g) : Four fun p => z (g p) where
  ne p hp := hz.ne _ (hg p hp).1
  np p hp q hq pq := hz.np _ (hg p hp).1 _ (hg q hq).1 fun e => pq (((hg p hp).2 q hq).1 e)
  on p hp q hq pq h := hz.on _ (hg p hp).1 _ (hg q hq).1 (fun e => pq (((hg p hp).2 q hq).1 e)) (((hg p hp).2 q hq).2.1 h)

/-- **No square.** -/
lemma Four.no_square {z : ℕ → E} (hz : Four z) {p q r s : ℕ} (hp : p < 12) (hq : q < 12) (hr : r < 12) (hs : s < 12) (pq : p ≠ q) (rs : r ≠ s)
    (h1 : ⟪z p, z r⟫_ℝ = 0) (h2 : ⟪z p, z s⟫_ℝ = 0) (h3 : ⟪z q, z r⟫_ℝ = 0) (h4 : ⟪z q, z s⟫_ℝ = 0) : False := by
  obtain ⟨c, hc⟩ := square (hz.ne r hr) (hz.np r hr s hs rs) (hz.ne p hp) (hz.ne q hq) h1 h2 h3 h4
  exact hz.np p hp q hq pq c hc

/-- The pattern `r`. -/
def rep (r : ℕ) : ℕ × List (ℕ × ℕ) := reps.getD r (0, [])

/-- Joined in the pattern `L`: a right angle of the pattern or two slots of one base. -/
def nb (L : List (ℕ × ℕ)) (p q : ℕ) : Bool :=
  Nat.blt p 12 && Nat.blt q 12 && ((Nat.beq (p / 3) (q / 3) && !Nat.beq p q) || L.any fun e => (Nat.beq e.1 p && Nat.beq e.2 q) || (Nat.beq e.1 q && Nat.beq e.2 p))

/-- The pattern `L` occurs among the right angles of `z`. -/
def Occ (z : ℕ → E) (L : List (ℕ × ℕ)) : Prop := ∀ e ∈ L, ⟪z e.1, z e.2⟫_ℝ = 0

lemma nb_orth {z : ℕ → E} (hz : Four z) {L : List (ℕ × ℕ)} (hL : Occ z L) {p q : ℕ} (h : nb L p q = true) : p < 12 ∧ q < 12 ∧ ⟪z p, z q⟫_ℝ = 0 := by
  simp only [nb, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beqT, Nat.blt_eq, Bool.not_eq_true', beqF] at h
  obtain ⟨⟨hp, hq⟩, ⟨h1, h2⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := h
  · exact ⟨hp, hq, hz.on p hp q hq h2 h1⟩
  · exact ⟨hp, hq, hL e he⟩
  · exact ⟨hp, hq, by rw [real_inner_comm]; exact hL e he⟩

/-- The pairs of slots of different bases. -/
def cross : List (ℕ × ℕ) := (List.range 12).flatMap fun p => ((List.range 12).filter fun q => Nat.blt (p / 3) (q / 3)).map fun q => (p, q)

/-- One entry of the table is right. -/
def stepB (r : ℕ) (e : ℕ × ℕ) : Step → Bool
  | .old => (rep r).2.any fun f => Nat.beq f.1 e.1 && Nat.beq f.2 e.2
  | .bad w v => nb (rep r).2 e.1 w && nb (rep r).2 w v && nb (rep r).2 v e.2 && !Nat.beq e.1 v && !Nat.beq w e.2
  | .ext r' g => Nat.blt r' 62 && Nat.blt g 220 && Nat.beq (rep r').1 ((rep r).1 + 1) && (rep r').2.all fun f =>
      ((rep r).2.any fun h => (Nat.beq h.1 (pm (perm g) f.1) && Nat.beq h.2 (pm (perm g) f.2)) || (Nat.beq h.2 (pm (perm g) f.1) && Nat.beq h.1 (pm (perm g) f.2))) ||
      (Nat.beq e.1 (pm (perm g) f.1) && Nat.beq e.2 (pm (perm g) f.2)) || (Nat.beq e.2 (pm (perm g) f.1) && Nat.beq e.1 (pm (perm g) f.2))

/-- The whole table, row by row. -/
def rowB (r : ℕ) : Bool := Nat.ble (rep r).1 6 && Nat.beq (steps.getD r []).length 54 && (cross.zip (steps.getD r [])).all fun x => stepB r x.1 x.2

lemma rows_ok : ∀ r < 62, rowB r = true := by
  have : (List.range 62).all rowB = true := by decide +kernel
  exact fun r hr => List.all_eq_true.1 this r (List.mem_range.2 hr)

lemma perm_mem {g : ℕ} (h : g < 220) : Good (pm (perm g)) := by
  have l : perms.length = 220 := by decide +kernel
  have : perm g ∈ perms := by
    unfold perm
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact perms_good _ this

lemma cross_mem {p q : ℕ} (hp : p < 12) (hq : q < 12) (h : p / 3 < q / 3) : (p, q) ∈ cross := by
  simp only [cross, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Nat.blt_eq]
  exact ⟨p, hp, q, ⟨hq, h⟩, rfl⟩

lemma cross_len : cross.length = 54 := by decide +kernel

/-- A step from the pattern `r`: all right angles are in it or a pattern with one more occurs after renumbering. -/
lemma step {z : ℕ → E} (hz : Four z) {r : ℕ} (hr : r < 62) (h : Occ z (rep r).2) :
    (∀ p < 12, ∀ q < 12, p / 3 < q / 3 → ⟪z p, z q⟫_ℝ = 0 → (p, q) ∈ (rep r).2) ∨
    ∃ (g : ℕ → ℕ) (r' : ℕ), Good g ∧ r' < 62 ∧ (rep r').1 = (rep r).1 + 1 ∧ Occ (fun p => z (g p)) (rep r').2 := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨p, hp, q, hq, pq, o, no⟩, hn⟩ := hn
  have ok := rows_ok r hr
  simp only [rowB, Bool.and_eq_true, beqT, List.all_eq_true] at ok
  obtain ⟨s, hs⟩ : ∃ s, ((p, q), s) ∈ cross.zip (steps.getD r []) := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (cross_mem hp hq pq)
    have hi' : i < (steps.getD r []).length := by rw [ok.1.2, ← cross_len]; exact hi
    exact ⟨(steps.getD r [])[i], List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip]; omega, by rw [List.getElem_zip, e]⟩⟩
  have c := ok.2 _ hs
  cases s with
  | old =>
    simp only [stepB, List.any_eq_true, Bool.and_eq_true, beqT] at c
    obtain ⟨f, hf, h1, h2⟩ := c
    exact no (by rw [← h1, ← h2]; exact hf)
  | bad w v =>
    simp only [stepB, Bool.and_eq_true, Bool.not_eq_true', beqF] at c
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
    obtain ⟨-, hw, o1⟩ := nb_orth hz h c1
    obtain ⟨-, hv, o2⟩ := nb_orth hz h c2
    obtain ⟨-, -, o3⟩ := nb_orth hz h c3
    exact hz.no_square hp hv hw hq c4 c5 o1 o (by rw [real_inner_comm]; exact o2) o3
  | ext r' g =>
    simp only [stepB, Bool.and_eq_true, Nat.blt_eq, beqT, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at c
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
    refine hn _ r' (perm_mem c2) c1 c3 fun f hf => ?_
    have sw : ∀ {a b : ℕ}, ⟪z a, z b⟫_ℝ = 0 → ⟪z b, z a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
    rcases c4 f hf with (⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · change ⟪z (pm (perm g) f.1), z (pm (perm g) f.2)⟫_ℝ = 0; rw [← h1, ← h2]; exact h e he
    · change ⟪z (pm (perm g) f.1), z (pm (perm g) f.2)⟫_ℝ = 0; rw [← h1, ← h2]; exact sw (h e he)
    · change ⟪z (pm (perm g) f.1), z (pm (perm g) f.2)⟫_ℝ = 0; rw [← h1, ← h2]; exact o
    · change ⟪z (pm (perm g) f.1), z (pm (perm g) f.2)⟫_ℝ = 0; rw [← h1, ← h2]; exact sw o

/-! ### The choices -/

/-- The largest pattern `k`. -/
def topp (k : ℕ) : List (ℕ × ℕ) := top.getD k []

/-- A choice as a mask. -/
def mk4 (a b c d : ℕ) : ℕ := 2 ^ a ||| 2 ^ (3 + b) ||| 2 ^ (6 + c) ||| 2 ^ (9 + d)

/-- `B` contains a slot of every choice without a right angle: the four bases have no possible choice outside `B`. -/
def Fail (z : ℕ → E) (B : ℕ → Prop) : Prop := ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3, B a ∨ B (3 + b) ∨ B (6 + c) ∨ B (9 + d) ∨
  ∃ p ∈ [a, 3 + b, 6 + c, 9 + d], ∃ q ∈ [a, 3 + b, 6 + c, 9 + d], p / 3 < q / 3 ∧ ⟪z p, z q⟫_ℝ = 0

/-- The search `t` is right, for the slots `i` forbidden and `o` not forbidden. -/
def ctB (L : List (ℕ × ℕ)) (M : List ℕ) : CT → ℕ → ℕ → Bool
  | .hit m, i, _ => M.any (Nat.beq m) && Nat.beq (Nat.land m i) m
  | .out a b c d, _, o => Nat.blt a 3 && Nat.blt b 3 && Nat.blt c 3 && Nat.blt d 3 && Nat.beq (Nat.land (mk4 a b c d) o) (mk4 a b c d) &&
      L.all fun e => !(Nat.testBit (mk4 a b c d) e.1 && Nat.testBit (mk4 a b c d) e.2)
  | .at p x y, i, o => ctB L M x (i ||| 2 ^ p) o && ctB L M y i (o ||| 2 ^ p)

lemma mk4_bit {a b c d p : ℕ} : Nat.testBit (mk4 a b c d) p = true ↔ p = a ∨ p = 3 + b ∨ p = 6 + c ∨ p = 9 + d := by
  simp only [mk4, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | h) <;> simp [h]
  · rintro (h | h | h | h) <;> simp [h]

lemma land_bit {m s : ℕ} (e : Nat.land m s = m) {p : ℕ} (hp : Nat.testBit m p = true) : Nat.testBit s p = true := by
  have := congrArg (fun n => Nat.testBit n p) e
  change (m &&& s).testBit p = m.testBit p at this
  rw [Nat.testBit_and, hp] at this; simpa using this

lemma ctB_sound {L : List (ℕ × ℕ)} {M : List ℕ} {B : ℕ → Prop} (hB : ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3, B a ∨ B (3 + b) ∨ B (6 + c) ∨ B (9 + d) ∨
      ∃ e ∈ L, Nat.testBit (mk4 a b c d) e.1 = true ∧ Nat.testBit (mk4 a b c d) e.2 = true) :
    ∀ t i o, (∀ p, Nat.testBit i p = true → B p) → (∀ p, Nat.testBit o p = true → ¬B p) → ctB L M t i o = true →
      ∃ m ∈ M, ∀ p, Nat.testBit m p = true → B p := by
  intro t
  have add : ∀ {C : ℕ → Prop} {s i}, C i → (∀ p, Nat.testBit s p = true → C p) → ∀ p, Nat.testBit (s ||| 2 ^ i) p = true → C p := fun hi hs p hp => by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hp
    rcases hp with hp | hp
    · exact hs p hp
    · exact of_decide_eq_true hp ▸ hi
  induction t with
  | hit m =>
    intro i o hi _ h
    simp only [ctB, Bool.and_eq_true, List.any_eq_true, beqT] at h
    obtain ⟨⟨m', hm, rfl⟩, e⟩ := h
    exact ⟨_, hm, fun p hp => hi p (land_bit e hp)⟩
  | out a b c d =>
    intro i o _ ho h
    simp only [ctB, Bool.and_eq_true, Nat.blt_eq, beqT, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, e⟩, h⟩ := h
    rcases hB a ha b hb c hc d hd with f | f | f | f | ⟨x, hx, f1, f2⟩
    · exact absurd f (ho _ (land_bit e (mk4_bit.2 (by simp))))
    · exact absurd f (ho _ (land_bit e (mk4_bit.2 (by simp))))
    · exact absurd f (ho _ (land_bit e (mk4_bit.2 (by simp))))
    · exact absurd f (ho _ (land_bit e (mk4_bit.2 (by simp))))
    · have := h x hx; rw [f1, f2] at this; simp at this
  | «at» p x y ihx ihy =>
    intro i o hi ho h
    simp only [ctB, Bool.and_eq_true] at h
    by_cases hp : B p
    · exact ihx _ _ (add hp hi) ho h.1
    · exact ihy _ _ hi (add (C := fun p => ¬B p) hp ho) h.2

/-- The smallest forbidden sets of the pattern `k`. -/
def block (k : ℕ) : List ℕ := blocks.getD k []

lemma ct_ok : ∀ k < 16, ctB (topp k) (block k) (trees.getD k (.hit 0)) 0 0 = true := by
  have : (List.range 16).all (fun k => ctB (topp k) (block k) (trees.getD k (.hit 0)) 0 0) = true := by decide +kernel
  exact fun k hk => List.all_eq_true.1 this k (List.mem_range.2 hk)

/-- The table `emb` is right. -/
def embB (r : ℕ) : Bool := let x := emb.getD r (0, 0); Nat.blt x.1 16 && Nat.blt x.2 220 && (rep r).2.all fun e => (topp x.1).any fun f =>
  (Nat.beq e.1 (pm (perm x.2) f.1) && Nat.beq e.2 (pm (perm x.2) f.2)) || (Nat.beq e.2 (pm (perm x.2) f.1) && Nat.beq e.1 (pm (perm x.2) f.2))

lemma emb_ok : ∀ r < 62, embB r = true := by
  have : (List.range 62).all embB = true := by decide +kernel
  exact fun r hr => List.all_eq_true.1 this r (List.mem_range.2 hr)

lemma top_lt : ∀ k < 16, ∀ e ∈ topp k, e.1 < 12 ∧ e.2 < 12 ∧ e.1 / 3 < e.2 / 3 := by
  have : (List.range 16).all (fun k => (topp k).all fun e => Nat.blt e.1 12 && Nat.blt e.2 12 && Nat.blt (e.1 / 3) (e.2 / 3)) = true := by decide +kernel
  intro k hk e he
  have := List.all_eq_true.1 (List.all_eq_true.1 this k (List.mem_range.2 hk)) e he
  simpa [and_assoc] using this

/-- **The pattern**: after renumbering all right angles between different bases are in one of the 16 patterns. -/
theorem pattern {z : ℕ → E} (hz : Four z) : ∃ (g : ℕ → ℕ) (k : ℕ), Good g ∧ k < 16 ∧
    ∀ p < 12, ∀ q < 12, p / 3 < q / 3 → ⟪z (g p), z (g q)⟫_ℝ = 0 → (p, q) ∈ topp k := by
  have climb : ∀ n r (z : ℕ → E), Four z → r < 62 → 6 < (rep r).1 + n → Occ z (rep r).2 → ∃ (g : ℕ → ℕ) (r : ℕ), Good g ∧ r < 62 ∧
      ∀ p < 12, ∀ q < 12, p / 3 < q / 3 → ⟪z (g p), z (g q)⟫_ℝ = 0 → (p, q) ∈ (rep r).2 := by
    intro n
    induction n with
    | zero =>
      intro r z _ hr h
      have := rows_ok r hr
      simp only [rowB, Bool.and_eq_true, Nat.ble_eq] at this
      omega
    | succ n ih =>
      intro r z hz hr h o
      rcases step hz hr o with all | ⟨g, r', hg, hr', e, o'⟩
      · exact ⟨_, r, good_id, hr, all⟩
      · obtain ⟨g', r'', hg', hr'', k⟩ := ih r' _ (hz.move hg) hr' (by omega) o'
        exact ⟨_, r'', hg.comp hg', hr'', k⟩
  obtain ⟨g, r, hg, hr, h⟩ := climb 7 0 z hz (by norm_num) (by omega) (by intro e he; simp [rep, reps] at he)
  have e := emb_ok r hr
  simp only [embB, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beqT] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  have hp := perm_mem e2
  generalize perm (emb.getD r (0, 0)).2 = m at *
  generalize (emb.getD r (0, 0)).1 = k at *
  refine ⟨_, k, hg.comp hp, e1, fun p hp' q hq' pq o => ?_⟩
  have sw : ⟪z (g (pm m q)), z (g (pm m p))⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  have ne : pm m p / 3 ≠ pm m q / 3 := fun h => pq.ne (((hp p hp').2 q hq').2.2 h)
  have fin : ∀ f ∈ topp k, (pm m f.1 = pm m p ∧ pm m f.2 = pm m q) ∨ (pm m f.1 = pm m q ∧ pm m f.2 = pm m p) → (p, q) ∈ topp k := by
    intro f hf h
    obtain ⟨f1, f2, f3⟩ := top_lt k e1 f hf
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := ((hp _ f1).2 p hp').1 h1
      have b := ((hp _ f2).2 q hq').1 h2
      rw [← a, ← b]; exact hf
    · have a := ((hp _ f1).2 q hq').1 h1
      have b := ((hp _ f2).2 p hp').1 h2
      omega
  rcases lt_or_gt_of_ne ne with h' | h'
  · obtain ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := e3 _ (h _ (hp p hp').1 _ (hp q hq').1 h' o)
    · exact fin f hf (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact fin f hf (Or.inr ⟨h1.symm, h2.symm⟩)
  · obtain ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := e3 _ (h _ (hp q hq').1 _ (hp p hp').1 h' sw)
    · exact fin f hf (Or.inr ⟨h1.symm, h2.symm⟩)
    · exact fin f hf (Or.inl ⟨h1.symm, h2.symm⟩)

/-- **What a failure needs**: one renumbering and one pattern for all sets `B` that leave no choice. -/
theorem fail_block {z : ℕ → E} (hz : Four z) : ∃ (g : ℕ → ℕ) (k : ℕ), Good g ∧ k < 16 ∧
    ∀ B : ℕ → Prop, Fail z B → ∃ m ∈ block k, ∀ p, Nat.testBit m p = true → B (g p) := by
  obtain ⟨g, k, hg, hk, h⟩ := pattern hz
  refine ⟨g, k, hg, hk, fun B hB => ?_⟩
  refine ctB_sound (L := topp k) (B := fun p => B (g p)) ?_ _ 0 0 (by simp) (by simp) (ct_ok k hk)
  intro a' ha b' hb c' hc' d' hd
  by_contra n
  push Not at n
  obtain ⟨n1, n2, n3, n4, hg'⟩ := n
  -- the images of the four slots, one in each base
  have im : ∀ t < 4, ∃ p, (p = a' ∨ p = 3 + b' ∨ p = 6 + c' ∨ p = 9 + d') ∧ g p / 3 = t := by
    have l0 := (hg a' (by omega)).1; have l1 := (hg (3 + b') (by omega)).1; have l2 := (hg (6 + c') (by omega)).1; have l3 := (hg (9 + d') (by omega)).1
    have k01 := (hg a' (by omega)).2 (3 + b') (by omega) |>.2; have k02 := (hg a' (by omega)).2 (6 + c') (by omega) |>.2
    have k03 := (hg a' (by omega)).2 (9 + d') (by omega) |>.2; have k12 := (hg (3 + b') (by omega)).2 (6 + c') (by omega) |>.2
    have k13 := (hg (3 + b') (by omega)).2 (9 + d') (by omega) |>.2; have k23 := (hg (6 + c') (by omega)).2 (9 + d') (by omega) |>.2
    intro t ht
    by_contra no
    push Not at no
    have m0 := no a' (Or.inl rfl); have m1 := no (3 + b') (Or.inr (Or.inl rfl)); have m2 := no (6 + c') (Or.inr (Or.inr (Or.inl rfl)))
    have m3 := no (9 + d') (Or.inr (Or.inr (Or.inr rfl)))
    generalize g a' = x0 at *; generalize g (3 + b') = x1 at *; generalize g (6 + c') = x2 at *; generalize g (9 + d') = x3 at *
    omega
  obtain ⟨p0, h0, e0⟩ := im 0 (by omega); obtain ⟨p1, h1, e1⟩ := im 1 (by omega)
  obtain ⟨p2, h2, e2⟩ := im 2 (by omega); obtain ⟨p3, h3, e3⟩ := im 3 (by omega)
  have nB : ∀ p, (p = a' ∨ p = 3 + b' ∨ p = 6 + c' ∨ p = 9 + d') → ¬B (g p) := by
    rintro p (rfl | rfl | rfl | rfl) <;> assumption
  have lt : ∀ p, (p = a' ∨ p = 3 + b' ∨ p = 6 + c' ∨ p = 9 + d') → p < 12 := by rintro p (rfl | rfl | rfl | rfl) <;> omega
  have F := hB (g p0) (by omega) (g p1 - 3) (by omega) (g p2 - 6) (by omega) (g p3 - 9) (by omega)
  rw [show 3 + (g p1 - 3) = g p1 by omega, show 6 + (g p2 - 6) = g p2 by omega, show 9 + (g p3 - 9) = g p3 by omega] at F
  rcases F with F | F | F | F | ⟨p, hp, q, hq, pq, o⟩
  · exact nB _ h0 F
  · exact nB _ h1 F
  · exact nB _ h2 F
  · exact nB _ h3 F
  · have back : ∀ p ∈ [g p0, g p1, g p2, g p3], ∃ r, (r = a' ∨ r = 3 + b' ∨ r = 6 + c' ∨ r = 9 + d') ∧ p = g r := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨_, h0, rfl⟩
      · exact ⟨_, h1, rfl⟩
      · exact ⟨_, h2, rfl⟩
      · exact ⟨_, h3, rfl⟩
    obtain ⟨r, hr, rfl⟩ := back p hp
    obtain ⟨s, hs, rfl⟩ := back q hq
    have rs : r / 3 ≠ s / 3 := fun e => pq.ne (((hg r (lt r hr)).2 s (lt s hs)).2.1 e)
    have fin : ∀ r s, (r = a' ∨ r = 3 + b' ∨ r = 6 + c' ∨ r = 9 + d') → (s = a' ∨ s = 3 + b' ∨ s = 6 + c' ∨ s = 9 + d') → r / 3 < s / 3 →
        ⟪z (g r), z (g s)⟫_ℝ = 0 → False := fun r s hr hs rs o => by
      exact hg' _ (h r (lt r hr) s (lt s hs) rs o) (mk4_bit.2 hr) (mk4_bit.2 hs)
    rcases lt_or_gt_of_ne rs with h | h
    · exact fin r s hr hs h o
    · exact fin s r hs hr h (by rw [real_inner_comm]; exact o)

end FourLoose
