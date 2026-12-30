import FiveLoose.Statement
import OneException.Repair

/-!
# Two choices in each of four bases

Math-model 041d, section 1, first part.  If at most four pairwise disjoint bases have two marked rays each, one marked ray can be
chosen in every base such that no two are orthogonal (`two_choices`).  Used: two disjoint bases have at most one right angle between
them, and there is no ring of four right angles.  The combinatorial statement is checked over all `5⁶ = 15625` patterns of right
angles by the kernel (`table_ok`); no numbers of the text are used.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException
open scoped InnerProductSpace

namespace FiveLoose

section Bases
variable {V : Type} {x : V → E}

/-- No two members orthogonal in a ring of four. -/
theorem sq4 (hx : IsRays x) {a b c d : V} (h1 : (orthGraph x).Adj a b) (h2 : (orthGraph x).Adj b c) (h3 : (orthGraph x).Adj c d)
    (h4 : (orthGraph x).Adj d a) : a = c ∨ b = d := square hx a b c d h1 h2 h3 h4

theorem hit1 (hx : IsRays x) {A : Finset V} (hA : IsBase x A) {p u v : V} (hp : p ∉ A) (hu : u ∈ A) (hv : v ∈ A)
    (h1 : (orthGraph x).Adj p u) (h2 : (orthGraph x).Adj p v) : u = v :=
  hit_le (square hx) hA.2 (fun _ ha _ hb n => hA.1 ha hb n) hp hu hv h1 h2

/-- Two disjoint bases have at most one right angle between them. -/
theorem one_contact (hx : IsRays x) {A B : Finset V} (hA : IsBase x A) (hB : IsBase x B) (hd : Disjoint A B) {u u' v v' : V}
    (hu : u ∈ A) (hu' : u' ∈ A) (hv : v ∈ B) (hv' : v' ∈ B) (h1 : (orthGraph x).Adj u v) (h2 : (orthGraph x).Adj u' v') :
    u = u' ∧ v = v' := by
  have dA : ∀ {z}, z ∈ A → z ∉ B := fun h => Finset.disjoint_left.1 hd h
  have dB : ∀ {z}, z ∈ B → z ∉ A := fun h => Finset.disjoint_right.1 hd h
  by_cases e : u = u'
  · subst e; exact ⟨rfl, hit1 hx hB (dA hu) hv hv' h1 h2⟩
  by_cases e' : v = v'
  · subst e'; exact ⟨hit1 hx hA (dB hv) hu hu' h1.symm h2.symm, rfl⟩
  rcases sq4 hx h1 (hB.1 hv hv' e') h2.symm (hA.1 hu' hu (Ne.symm e)) with h | h
  · exact absurd hv' (h ▸ dA hu)
  · exact absurd hu' (h ▸ dB hv)

end Bases

/-! ### The table -/

/-- The digit of the pair `i, j` of bases: 0 no right angle, `1 + 2 s + t`: slot `s` of the first, slot `t` of the second. -/
def dig (c i j : ℕ) : ℕ :=
  match i, j with
  | 0, 1 => c % 5
  | 0, 2 => c / 5 % 5
  | 0, 3 => c / 25 % 5
  | 1, 2 => c / 125 % 5
  | 1, 3 => c / 625 % 5
  | 2, 3 => c / 3125 % 5
  | _, _ => 0

/-- Slot `s` of base `i` and slot `t` of base `j` are orthogonal, `i < j`. -/
def con (c i j s t : ℕ) : Bool := Nat.beq (dig c i j) (1 + 2 * s + t)

/-- The slot chosen in base `i` by the number `m`. -/
def pick (m i : ℕ) : ℕ := m / 2 ^ i % 2

def good (c m : ℕ) : Bool :=
  !(con c 0 1 (pick m 0) (pick m 1) || con c 0 2 (pick m 0) (pick m 2) || con c 0 3 (pick m 0) (pick m 3) ||
    con c 1 2 (pick m 1) (pick m 2) || con c 1 3 (pick m 1) (pick m 3) || con c 2 3 (pick m 2) (pick m 3))

/-- A ring of four right angles through the slots `m` of the four bases. -/
def ring (c m : ℕ) : Bool :=
  (con c 0 1 (pick m 0) (pick m 1) && con c 1 2 (pick m 1) (pick m 2) && con c 2 3 (pick m 2) (pick m 3) && con c 0 3 (pick m 0) (pick m 3)) ||
  (con c 0 1 (pick m 0) (pick m 1) && con c 1 3 (pick m 1) (pick m 3) && con c 2 3 (pick m 2) (pick m 3) && con c 0 2 (pick m 0) (pick m 2)) ||
  (con c 0 2 (pick m 0) (pick m 2) && con c 1 2 (pick m 1) (pick m 2) && con c 1 3 (pick m 1) (pick m 3) && con c 0 3 (pick m 0) (pick m 3))

def some16 (f : ℕ → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 || f 8 || f 9 || f 10 || f 11 || f 12 || f 13 || f 14 || f 15

/-- All `c` from `k` to `k + n - 1`. -/
def table : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => (some16 (good k) || some16 (ring k)) && table n (k + 1)

theorem table_ok : ∀ a < 125, table 125 (125 * a) = true := by decide +kernel

theorem table_spec : ∀ n k, table n k = true → ∀ c, k ≤ c → c < k + n → some16 (good c) = true ∨ some16 (ring c) = true := by
  intro n
  induction n with
  | zero => intro k _ c h1 h2; omega
  | succ n ih =>
    intro k h c h1 h2
    simp only [table, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases e : c = k
    · exact e ▸ h.1
    · exact ih _ h.2 c (by omega) (by omega)

theorem some16_spec {f : ℕ → Bool} (h : some16 f = true) : ∃ m, f m = true := by
  simp only [some16, Bool.or_eq_true] at h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;> exact ⟨_, h⟩

theorem pick_lt (m i : ℕ) : pick m i < 2 := Nat.mod_lt _ (by norm_num)

/-- **Two choices in four rows**, abstract form: `R i s j t` says that slot `s` of row `i` meets slot `t` of row `j`. -/
theorem choose4 (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (h1 : ∀ i j s t s' t', i < j → s < 2 → t < 2 → s' < 2 → t' < 2 → R i s j t → R i s' j t' → s = s' ∧ t = t')
    (h2 : ∀ f : ℕ → ℕ, (∀ i, f i < 2) → ¬(R 0 (f 0) 1 (f 1) ∧ R 1 (f 1) 2 (f 2) ∧ R 2 (f 2) 3 (f 3) ∧ R 0 (f 0) 3 (f 3)) ∧
      ¬(R 0 (f 0) 1 (f 1) ∧ R 1 (f 1) 3 (f 3) ∧ R 2 (f 2) 3 (f 3) ∧ R 0 (f 0) 2 (f 2)) ∧
      ¬(R 0 (f 0) 2 (f 2) ∧ R 1 (f 1) 2 (f 2) ∧ R 1 (f 1) 3 (f 3) ∧ R 0 (f 0) 3 (f 3))) :
    ∃ f : ℕ → ℕ, (∀ i, f i < 2) ∧ ∀ i j, i < j → j < 4 → ¬R i (f i) j (f j) := by
  have ex : ∀ i j, ∃ d < 5, i < j → ∀ s < 2, ∀ t < 2, (R i s j t ↔ d = 1 + 2 * s + t) := fun i j => by
    by_cases h : ∃ s < 2, ∃ t < 2, R i s j t
    · obtain ⟨s, hs, t, ht, h⟩ := h
      refine ⟨1 + 2 * s + t, by omega, fun hij s' hs' t' ht' => ⟨fun h' => ?_, fun e => ?_⟩⟩
      · obtain ⟨rfl, rfl⟩ := h1 i j s t s' t' hij hs ht hs' ht' h h'; rfl
      · obtain ⟨rfl, rfl⟩ : s = s' ∧ t = t' := by omega
        exact h
    · exact ⟨0, by norm_num, fun _ s hs t ht => ⟨fun h' => absurd ⟨s, hs, t, ht, h'⟩ h, fun e => by omega⟩⟩
  choose d hd hR using ex
  obtain ⟨c, hcd⟩ : ∃ c, c = d 0 1 + 5 * (d 0 2 + 5 * (d 0 3 + 5 * (d 1 2 + 5 * (d 1 3 + 5 * d 2 3)))) := ⟨_, rfl⟩
  have := hd 0 1; have := hd 0 2; have := hd 0 3; have := hd 1 2; have := hd 1 3; have := hd 2 3
  have hc : ∀ i j, i < j → j < 4 → dig c i j = d i j := fun i j hij hj => by
    have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [dig] <;> omega
  have hcon : ∀ i j m, i < j → j < 4 → (con c i j (pick m i) (pick m j) = true ↔ R i (pick m i) j (pick m j)) := fun i j m hij hj => by
    rw [hR i j hij _ (pick_lt _ _) _ (pick_lt _ _), con, Nat.beq_eq, hc i j hij hj]
  have hlt : c < 15625 := by omega
  rcases table_spec _ _ (table_ok (c / 125) (by omega)) c (by omega) (by omega) with h | h
  · obtain ⟨m, hm⟩ := some16_spec h
    refine ⟨pick m, pick_lt m, fun i j hij hj hr => ?_⟩
    have h3 := (hcon i j m hij hj).2 hr
    simp only [good, Bool.not_eq_true', Bool.or_eq_false_iff] at hm
    have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Bool.noConfusion (h3.symm.trans hm.1.1.1.1.1), Bool.noConfusion (h3.symm.trans hm.1.1.1.1.2), Bool.noConfusion (h3.symm.trans hm.1.1.1.2),
      Bool.noConfusion (h3.symm.trans hm.1.1.2), Bool.noConfusion (h3.symm.trans hm.1.2), Bool.noConfusion (h3.symm.trans hm.2)]
  · obtain ⟨m, hm⟩ := some16_spec h
    have h3 := h2 (pick m) (pick_lt m)
    simp only [ring, Bool.or_eq_true, Bool.and_eq_true, hcon 0 1 m (by norm_num) (by norm_num), hcon 0 2 m (by norm_num) (by norm_num),
      hcon 0 3 m (by norm_num) (by norm_num), hcon 1 2 m (by norm_num) (by norm_num), hcon 1 3 m (by norm_num) (by norm_num),
      hcon 2 3 m (by norm_num) (by norm_num)] at hm
    tauto

variable {V : Type} {x : V → E}

/-- **Two choices per base suffice for four bases.** -/
theorem two_choices (hx : IsRays x) {L : Finset (Finset V)} (hL : ∀ A ∈ L, IsBase x A) (hd : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B)
    (h4 : L.card ≤ 4) (P : V → Prop) (h2 : ∀ A ∈ L, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ P a ∧ P b) :
    ∃ c : Set V, Ind x c ∧ (∀ v ∈ c, P v) ∧ ∀ A ∈ L, ∃ v ∈ A, v ∈ c := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · exact ⟨∅, by simp [Ind], by simp, by simp⟩
  have : Nonempty V := ⟨(h2 A₀ hA₀).choose⟩
  choose! a ha b hb hab hPa hPb using h2
  let e := L.equivFin
  let B : ℕ → Finset V := fun i => if h : i < L.card then (e.symm ⟨i, h⟩ : Finset V) else ∅
  have hB : ∀ {i}, i < L.card → B i ∈ L := fun {i} h => by simp only [B, h, dite_true]; exact (e.symm ⟨i, h⟩).2
  have hBi : ∀ {i j}, i < L.card → j < L.card → i ≠ j → B i ≠ B j := fun {i j} hi hj n h => by
    simp only [B, hi, hj, dite_true] at h
    exact n (by simpa using e.symm.injective (Subtype.ext h))
  have hBs : ∀ A ∈ L, ∃ i < L.card, B i = A := fun A hA => ⟨e ⟨A, hA⟩, (e ⟨A, hA⟩).2, by simp [B]⟩
  let r : ℕ → ℕ → V := fun i s => if s = 0 then a (B i) else b (B i)
  have hr : ∀ {i} s, i < L.card → r i s ∈ B i := fun {i} s h => by
    simp only [r]; split_ifs; exacts [ha _ (hB h), hb _ (hB h)]
  have hrs : ∀ {i s s'}, i < L.card → s < 2 → s' < 2 → r i s = r i s' → s = s' := fun {i s s'} h h1 h2 h3 => by
    have := hab _ (hB h)
    simp only [r] at h3
    split_ifs at h3 <;> first | omega | exact absurd h3 this | exact absurd h3.symm this
  let R : ℕ → ℕ → ℕ → ℕ → Prop := fun i s j t => i < L.card ∧ j < L.card ∧ (orthGraph x).Adj (r i s) (r j t)
  have dis : ∀ {i j}, i < L.card → j < L.card → i ≠ j → Disjoint (B i) (B j) := fun hi hj n => hd _ (hB hi) _ (hB hj) (hBi hi hj n)
  have ner : ∀ {i j} s t, i < L.card → j < L.card → i ≠ j → r i s ≠ r j t := fun s t hi hj n h =>
    Finset.disjoint_left.1 (dis hi hj n) (hr s hi) (h ▸ hr t hj)
  obtain ⟨f, -, hf⟩ := choose4 R (fun i j s t s' t' hij hs ht hs' ht' h1 h2 => by
      obtain ⟨h3, h4⟩ := one_contact hx (hL _ (hB h1.1)) (hL _ (hB h1.2.1)) (dis h1.1 h1.2.1 hij.ne) (hr s h1.1) (hr s' h1.1) (hr t h1.2.1) (hr t' h1.2.1) h1.2.2 h2.2.2
      exact ⟨hrs h1.1 hs hs' h3, hrs h1.2.1 ht ht' h4⟩) fun f _ => by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h1, h2, h3, h5⟩
        rcases sq4 hx h1.2.2 h2.2.2 h3.2.2 h5.2.2.symm with h | h
        · exact ner _ _ h1.1 h2.2.1 (by norm_num) h
        · exact ner _ _ h1.2.1 h3.2.1 (by norm_num) h
      · rintro ⟨h1, h2, h3, h5⟩
        rcases sq4 hx h1.2.2 h2.2.2 h3.2.2.symm h5.2.2.symm with h | h
        · exact ner _ _ h1.1 h2.2.1 (by norm_num) h
        · exact ner _ _ h1.2.1 h3.1 (by norm_num) h
      · rintro ⟨h1, h2, h3, h5⟩
        rcases sq4 hx h1.2.2 h2.2.2.symm h3.2.2 h5.2.2.symm with h | h
        · exact ner _ _ h1.1 h2.1 (by norm_num) h
        · exact ner _ _ h1.2.1 h3.2.1 (by norm_num) h
  refine ⟨{v | ∃ i < L.card, v = r i (f i)}, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact hf i j h1 (by omega) ⟨hi, hj, h⟩
    · subst h1; exact h.ne rfl
    · exact hf j i h1 (by omega) ⟨hj, hi, h.symm⟩
  · rintro _ ⟨i, hi, rfl⟩
    simp only [r]; split_ifs; exacts [hPa _ (hB hi), hPb _ (hB hi)]
  · obtain ⟨i, hi, rfl⟩ := hBs A hA
    exact ⟨_, hr (f i) hi, i, hi, rfl⟩

end FiveLoose
