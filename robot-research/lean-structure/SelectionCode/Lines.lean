import SelectionCode.Twelve

/-!
# The two patterns of 082c, section 3 (`flat12.txt`, lines 33 and 41)
-/

namespace SelectionCode

/-- `flat-data/flat12.txt`, line 33. -/
def line33 : Finset (Finset (Fin 29)) := {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {16, 17, 18}, {16, 19, 20}, {21, 22, 23}, {21, 24, 25}, {26, 27, 28}}
/-- `flat-data/flat12.txt`, line 41. -/
def line41 : Finset (Finset (Fin 29)) := {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {16, 17, 18}, {16, 19, 20}, {17, 21, 22}, {23, 24, 25}, {26, 27, 28}}

/-- The shared rays and the bases with two or three of them, with computable decisions. -/
def S33 : Finset (Fin 29) := {0, 1, 3, 5, 11, 16, 21}
def S41 : Finset (Fin 29) := {0, 1, 3, 9, 10, 16, 17}
def linkedD (T : Finset (Finset (Fin 29))) (S : Finset (Fin 29)) : Finset (Finset (Fin 29)) := T.filter fun t => 2 ≤ (t.filter fun v => v ∈ S).card

theorem shared33 : ∀ v : Fin 29, 2 ≤ (line33.filter fun t => v ∈ t).card ↔ v ∈ S33 := by decide +kernel
theorem shared41 : ∀ v : Fin 29, 2 ≤ (line41.filter fun t => v ∈ t).card ↔ v ∈ S41 := by decide +kernel
theorem linked33 : (linkedD line33 S33).card = 3 := by decide +kernel
theorem linked41 : (linkedD line41 S41).card = 4 := by decide +kernel

lemma mem33 : {0, 1, 2} ∈ line33 ∧ {3, 7, 8} ∈ line33 ∧ {1, 5, 6} ∈ line33 ∧ {5, 9, 10} ∈ line33 ∧ {11, 12, 13} ∈ line33 ∧ {16, 17, 18} ∈ line33 ∧ {21, 22, 23} ∈ line33 := by decide +kernel
lemma mem41 : {0, 1, 2} ∈ line41 ∧ {3, 7, 8} ∈ line41 ∧ {1, 5, 6} ∈ line41 ∧ {9, 12, 13} ∈ line41 ∧ {10, 14, 15} ∈ line41 ∧ {16, 19, 20} ∈ line41 ∧ {17, 21, 22} ∈ line41 := by decide +kernel

open Classical Module TriangleRules

lemma sharedD_eq {T : Finset (Finset (Fin 29))} {S : Finset (Fin 29)} (h : ∀ v : Fin 29, 2 ≤ (T.filter fun t => v ∈ t).card ↔ v ∈ S) : shared T = S := by
  ext v
  rw [← h v]
  simp only [shared, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.of_eq (congrArg (fun S : Finset (Finset (Fin 29)) => 2 ≤ S.card) (by ext t; simp [thr]))

lemma linkedD_eq {T : Finset (Finset (Fin 29))} {S : Finset (Fin 29)} (h : shared T = S) : linked T = linkedD T S := by
  ext t
  simp only [linked, linkedD, Finset.mem_filter, sharedOf, h]

variable {T : Finset (Finset (Fin 29))}

/-- A base with two zeros has three. -/
lemma peel {b : Fin 29 → F2} (hb : b ∈ code T) {p q r : Fin 29} (h : {p, q, r} ∈ T) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (h1 : b q = 0) (h2 : b r = 0) : b p = 0 := by
  have := hb _ h
  rwa [show ({p, q, r} : Finset (Fin 29)) = {p, q, r} from rfl, sum_three' pq pr qr, h1, h2, add_zero, add_zero] at this
where
  sum_three' {a b c : Fin 29} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {f : Fin 29 → F2} : ∑ v ∈ ({a, b, c} : Finset (Fin 29)), f v = f a + (f b + f c) := by
    rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton]

/-- **Line 33 has no cycle.** -/
theorem cycles33 : cycles line33 = ⊥ := by
  rw [eq_bot_iff]
  rintro b ⟨hb, hp⟩
  rw [sharedD_eq shared33] at hp
  obtain ⟨m0, m3, m1, m5, m11, m16, m21⟩ := mem33
  have p : ∀ v : Fin 29, v ∉ ({0, 1, 3, 5, 11, 16, 21} : Finset (Fin 29)) → b v = 0 := hp
  have h5 := peel hb m5 (by decide) (by decide) (by decide) (p 9 (by decide)) (p 10 (by decide))
  have h1 := peel hb m1 (by decide) (by decide) (by decide) h5 (p 6 (by decide))
  have h0 := peel hb m0 (by decide) (by decide) (by decide) h1 (p 2 (by decide))
  have h3 := peel hb m3 (by decide) (by decide) (by decide) (p 7 (by decide)) (p 8 (by decide))
  have h11 := peel hb m11 (by decide) (by decide) (by decide) (p 12 (by decide)) (p 13 (by decide))
  have h16 := peel hb m16 (by decide) (by decide) (by decide) (p 17 (by decide)) (p 18 (by decide))
  have h21 := peel hb m21 (by decide) (by decide) (by decide) (p 22 (by decide)) (p 23 (by decide))
  rw [Submodule.mem_bot]; funext v
  by_cases hv : v ∈ ({0, 1, 3, 5, 11, 16, 21} : Finset (Fin 29))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact p v hv

/-- **Line 41 has no cycle.** -/
theorem cycles41 : cycles line41 = ⊥ := by
  rw [eq_bot_iff]
  rintro b ⟨hb, hp⟩
  rw [sharedD_eq shared41] at hp
  obtain ⟨m0, m3, m1, m9, m10, m16, m17⟩ := mem41
  have p : ∀ v : Fin 29, v ∉ ({0, 1, 3, 9, 10, 16, 17} : Finset (Fin 29)) → b v = 0 := hp
  have h1 := peel hb m1 (by decide) (by decide) (by decide) (p 5 (by decide)) (p 6 (by decide))
  have h0 := peel hb m0 (by decide) (by decide) (by decide) h1 (p 2 (by decide))
  have h3 := peel hb m3 (by decide) (by decide) (by decide) (p 7 (by decide)) (p 8 (by decide))
  have h9 := peel hb m9 (by decide) (by decide) (by decide) (p 12 (by decide)) (p 13 (by decide))
  have h10 := peel hb m10 (by decide) (by decide) (by decide) (p 14 (by decide)) (p 15 (by decide))
  have h16 := peel hb m16 (by decide) (by decide) (by decide) (p 19 (by decide)) (p 20 (by decide))
  have h17 := peel hb m17 (by decide) (by decide) (by decide) (p 21 (by decide)) (p 22 (by decide))
  rw [Submodule.mem_bot]; funext v
  by_cases hv : v ∈ ({0, 1, 3, 9, 10, 16, 17} : Finset (Fin 29))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact p v hv

/-- **At least fifteen extra pairs on line 33, fourteen on line 41**, in every irredundant list of extra pairs and bases with two or three shared rays.  (Rays labelled as in the file.) -/
theorem lines {G : SimpleGraph (Fin 29)} (h : Facts G T) {I : Finset (Finset (Fin 29))} (hI : I ⊆ extraPairs G T ∪ linked T) (hR : Irredundant T I) :
    (T = line33 → 15 ≤ (I ∩ extraPairs G T).card) ∧ (T = line41 → 14 ≤ (I ∩ extraPairs G T).card) := by
  have e : Fintype.card (Fin 29) ≤ (I ∩ extraPairs G T).card + (linked T).card + 11 + finrank F2 (cycles T) := by
    convert h.extra_ge (I := I) (by convert hI) hR
  rw [Fintype.card_fin] at e
  constructor
  · intro k
    have c : (linked T).card = 3 := by rw [k, linkedD_eq (sharedD_eq shared33)]; exact linked33
    have z : finrank F2 (cycles T) = 0 := by rw [k, cycles33]; exact finrank_bot _ _
    omega
  · intro k
    have c : (linked T).card = 4 := by rw [k, linkedD_eq (sharedD_eq shared41)]; exact linked41
    have z : finrank F2 (cycles T) = 0 := by rw [k, cycles41]; exact finrank_bot _ _
    omega

end SelectionCode
