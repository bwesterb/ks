import ParityBlocks.Final18

/-!
# The two configurations of 057zzaz: finite facts (the small checks of 057zzbi)

READ THIS.  All boundaries of sublists of the ten and of the eleven bases with three or four rays (`small10`, `small11`); the strings of the colourings at the marks (`table6`, `five_T`, `five_Q`).  By the kernel, with `decide`.
Sets of rays are written as whole numbers: `dec m` is the set of the digits one of `m`.
-/

open Finset ParityBlocks
open EvenBases (mult used)

namespace TwoColumns

variable {n : ℕ}

/-- The set of the digits one. -/
def dec (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i.1 = true
theorem mem_dec {m : ℕ} {i : Fin n} : i ∈ dec n m ↔ m.testBit i.1 = true := by simp [dec]
theorem dec_xor (a b : ℕ) : dec n (a ^^^ b) = symmDiff (dec n a) (dec n b) := by
  ext i; rw [mem_symmDiff, mem_dec, mem_dec, mem_dec, Nat.testBit_xor]; cases a.testBit i <;> cases b.testBit i <;> decide
theorem dec_zero : dec n 0 = ∅ := by ext i; simp [mem_dec]

/-- The number of a list of rays. -/
def code (t : List (Fin n)) : ℕ := t.foldl (fun a i => a ^^^ 2 ^ i.1) 0
/-- All sums of sublists. -/
def sums : List ℕ → List ℕ
  | [] => [0]
  | a :: l => sums l ++ (sums l).map (a ^^^ ·)

/-- **The boundary of a sublist is one of the sums.** -/
theorem boundary_sums : ∀ (l : List (List (Fin n))), (∀ t ∈ l, t.toFinset = dec n (code t)) → ∀ T ⊆ fam l, ∃ m ∈ sums (l.map code), boundary T = dec n m
  | [], _, T, h => ⟨0, by simp [sums], by
      have : T = ∅ := subset_empty.1 (by simpa [fam] using h)
      subst this; rw [dec_zero]; simp [boundary, used]⟩
  | t :: l, ok, T, h => by
    have ok' : ∀ t ∈ l, t.toFinset = dec n (code t) := fun s hs => ok s (List.mem_cons_of_mem _ hs)
    have mem : ∀ s ∈ T, s = t.toFinset ∨ s ∈ fam l := fun s hs => by
      obtain ⟨r, hr, e⟩ := mem_fam.1 (h hs)
      rcases List.mem_cons.1 hr with rfl | hr
      exacts [Or.inl e.symm, Or.inr (mem_fam.2 ⟨r, hr, e⟩)]
    rw [List.map_cons, sums]
    by_cases k : t.toFinset ∈ T
    · obtain ⟨m, hm, e⟩ := boundary_sums l ok' (T.erase t.toFinset) fun s hs => (mem s (mem_of_mem_erase hs)).resolve_left (ne_of_mem_erase hs)
      refine ⟨code t ^^^ m, List.mem_append_right _ (List.mem_map_of_mem hm), ?_⟩
      rw [dec_xor, ← e, boundary_erase k, ← ok t List.mem_cons_self, symmDiff_comm (boundary T), symmDiff_symmDiff_cancel_left]
    · obtain ⟨m, hm, e⟩ := boundary_sums l ok' T fun s hs => (mem s hs).resolve_left fun q => k (q ▸ hs)
      exact ⟨m, List.mem_append_left _ hm, e⟩

set_option maxRecDepth 100000

theorem code10 : ∀ t ∈ ten, t.toFinset = dec 17 (code t) := by decide +kernel
theorem code11 : ∀ t ∈ eleven, t.toFinset = dec 18 (code t) := by decide +kernel

/-- The number of digits one below `n`. -/
def ones (n m : ℕ) : ℕ := ((List.range n).filter fun i => m.testBit i).length
theorem card_dec (n m : ℕ) : (dec n m).card = ones n m := by
  have e : (dec n m).map Fin.valEmbedding = ((List.range n).filter fun i => m.testBit i).toFinset := by
    ext i; simp only [mem_map, mem_dec, Fin.valEmbedding_apply, List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨j, h, e⟩ => e ▸ ⟨j.2, h⟩, fun h => ⟨⟨i, h.1⟩, h.2, rfl⟩⟩
  rw [← card_map, e, List.toFinset_card_of_nodup (List.nodup_range.filter _), ones]

/-- The sum of two of the listed triples with one common ray. -/
def geo (l : List ℕ) (n m : ℕ) : Bool := l.any fun a => l.any fun b => ones n (a &&& b) == 1 && m == a ^^^ b

theorem sums10_ok : (sums (ten.map code)).all (fun m => let k := ones 17 m; if k == 3 then (ten.map code).contains m else if k == 4 then m == 15 || geo (ten.map code) 17 m else true) = true := by decide +kernel
theorem sums11_ok : (sums (eleven.map code)).all (fun m => let k := ones 18 m; if k == 3 then (eleven.map code).contains m || m == 131078 else if k == 4 then geo (eleven.map code) 18 m || (eleven.map code).any (fun b => ones 18 (b &&& 131078) == 1 && m == 131078 ^^^ b) else true) = true := by decide +kernel
theorem sums10 (m : ℕ) (h : m ∈ sums (ten.map code)) : (ones 17 m = 3 → m ∈ ten.map code) ∧ (ones 17 m = 4 → m = 15 ∨ geo (ten.map code) 17 m = true) := by
  have := List.all_eq_true.1 sums10_ok m h
  constructor <;> intro k <;> simpa [k] using this
theorem sums11 (m : ℕ) (h : m ∈ sums (eleven.map code)) : (ones 18 m = 3 → m ∈ eleven.map code ∨ m = 131078) ∧
    (ones 18 m = 4 → geo (eleven.map code) 18 m = true ∨ (eleven.map code).any (fun b => ones 18 (b &&& 131078) == 1 && m == 131078 ^^^ b) = true) := by
  have := List.all_eq_true.1 sums11_ok m h
  constructor <;> intro k <;> simp only [k] at this
  · simpa using this
  · rw [← Bool.or_eq_true]; exact this

theorem dec_and (a b : ℕ) : dec n (a &&& b) = dec n a ∩ dec n b := by
  ext i; rw [mem_inter, mem_dec, mem_dec, mem_dec, Nat.testBit_and, Bool.and_eq_true]
theorem mem_code {l : List (List (Fin n))} (ok : ∀ t ∈ l, t.toFinset = dec n (code t)) {m : ℕ} (h : m ∈ l.map code) : dec n m ∈ fam l := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact mem_fam.2 ⟨t, ht, ok t ht⟩
theorem of_geo {l : List (List (Fin n))} (ok : ∀ t ∈ l, t.toFinset = dec n (code t)) {m : ℕ} (h : geo (l.map code) n m = true) : ∃ s ∈ fam l, ∃ t ∈ fam l, (s ∩ t).card = 1 ∧ dec n m = symmDiff s t := by
  rw [geo, List.any_eq_true] at h; obtain ⟨a, ha, h⟩ := h
  rw [List.any_eq_true] at h; obtain ⟨b, hb, h⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨_, mem_code ok ha, _, mem_code ok hb, by rw [← dec_and, card_dec, h.1], by rw [h.2, dec_xor]⟩

/-- **The boundaries with three or four rays among the ten bases.** -/
theorem small10 {T : Finset (Finset (Fin 17))} (h : T ⊆ fam ten) : ((boundary T).card = 3 → boundary T ∈ fam ten) ∧
    ((boundary T).card = 4 → boundary T = {0, 1, 2, 3} ∨ ∃ s ∈ fam ten, ∃ t ∈ fam ten, (s ∩ t).card = 1 ∧ boundary T = symmDiff s t) := by
  obtain ⟨m, hm, e⟩ := boundary_sums ten code10 T h
  obtain ⟨h3, h4⟩ := sums10 m hm
  rw [e, card_dec]
  refine ⟨fun k => mem_code code10 (h3 k), fun k => ?_⟩
  rcases h4 k with k | k
  · left; rw [k]; decide +kernel
  · exact Or.inr (of_geo code10 k)

/-- **The boundaries with three or four rays among the eleven bases.** -/
theorem small11 {T : Finset (Finset (Fin 18))} (h : T ⊆ fam eleven) : ((boundary T).card = 3 → boundary T ∈ fam eleven ∨ boundary T = ends3) ∧
    ((boundary T).card = 4 → (∃ s ∈ fam eleven, ∃ t ∈ fam eleven, (s ∩ t).card = 1 ∧ boundary T = symmDiff s t) ∨ ∃ t ∈ fam eleven, (t ∩ ends3).card = 1 ∧ boundary T = symmDiff ends3 t) := by
  obtain ⟨m, hm, e⟩ := boundary_sums eleven code11 T h
  obtain ⟨h3, h4⟩ := sums11 m hm
  have P : dec 18 131078 = ends3 := by decide +kernel
  rw [e, card_dec]
  refine ⟨fun k => (h3 k).imp (mem_code code11) fun k => by rw [k, P], fun k => ?_⟩
  rcases h4 k with k | k
  · exact Or.inl (of_geo code11 k)
  · right
    rw [List.any_eq_true] at k; obtain ⟨b, hb, k⟩ := k
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at k
    exact ⟨_, mem_code code11 hb, by rw [← P, ← dec_and, card_dec, k.1], by rw [k.2, dec_xor, P]⟩

/-- The bases at the three terminals are pairwise disjoint; and every terminal has two neighbours. -/
theorem ends_apart : ∀ s ∈ eleven, ∀ t ∈ eleven, (s.toFinset ∩ ends3).Nonempty → (t.toFinset ∩ ends3).Nonempty → s.toFinset = t.toFinset ∨ s.toFinset ∩ t.toFinset = ∅ := by decide +kernel
theorem ends_near : (∀ j, near eleven 1 j = true → j = 6 ∨ j = 7) ∧ (∀ j, near eleven 2 j = true → j = 10 ∨ j = 13) ∧ ∀ j, near eleven 17 j = true → j = 0 ∨ j = 3 := by decide +kernel
theorem ends_two (i : Fin 18) (hi : i ∈ ends3) : ∃ a b, ∀ j, near eleven i j = true → j = a ∨ j = b := by
  rw [ends3, mem_insert, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [⟨_, _, ends_near.1⟩, ⟨_, _, ends_near.2.1⟩, ⟨_, _, ends_near.2.2⟩]
theorem four_ok : ∀ t ∈ ten, (t.toFinset ∩ {0, 1, 2, 3}).card ≤ 1 := by decide +kernel
theorem three_ok : ∀ t ∈ eleven, (t.toFinset ∩ ends3).card ≤ 1 := by decide +kernel
/-- A basis has at most one of the four rays of the prism, and of the three terminals. -/
theorem one_of_four (t : Finset (Fin 17)) (h : t ∈ fam ten) : (t ∩ {0, 1, 2, 3}).card ≤ 1 := by obtain ⟨s, hs, rfl⟩ := mem_fam.1 h; exact four_ok s hs
theorem one_of_three (t : Finset (Fin 18)) (h : t ∈ fam eleven) : (t ∩ ends3).card ≤ 1 := by obtain ⟨s, hs, rfl⟩ := mem_fam.1 h; exact three_ok s hs

end TwoColumns
