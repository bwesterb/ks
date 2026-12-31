import TypeCosts.Rays

/-!
# Finite graphs: types, counts and a small refuter for the kernel
-/

open TriangleRules Exchange Cutting

namespace TypeCosts

section Dec
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] {F : Finset (Finset W)} {u v : W}

theorem rays_eq : rays F u v = insert u (insert v (F.biUnion id)) := by ext w; simp [rays]

theorem extra_eq : extra G F u v = {e ∈ (insert u (insert v (F.biUnion id))).sym2 | e ∈ G.edgeSet ∧ ∀ t ∈ F, e ∉ t.sym2} := by
  ext e; rw [← rays_eq]; simp [extra]

/-- A finite set is a colouring: a decidable test. -/
def Good (G : SimpleGraph W) (F : Finset (Finset W)) (c : Finset W) : Prop :=
  (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

instance (c : Finset W) : Decidable (Good G F c) := inferInstanceAs (Decidable (_ ∧ _))

theorem Good.colours {c : Finset W} (h : Good G F c) : Colours G F (c : Set W) := ⟨h.1, h.2⟩

theorem occurs_of {p q : Bool} (c : Finset W) (h : Good G F c ∧ (u ∈ c ↔ p = true) ∧ (v ∈ c ↔ q = true)) : Occurs G F u v p q :=
  ⟨c, h.1.colours, by simpa using h.2.1, by simpa using h.2.2⟩

end Dec

/-! ### The refuter -/

section Refute
variable {n : ℕ}

/-- `Z` marks points known to be 0 (as a binary number); `ts` are triples that need a 1; `N a` marks the neighbours of `a`. -/
def refute (N : ℕ → ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | f + 1, ts, Z =>
    let num := fun t : ℕ × ℕ × ℕ => (if Z.testBit t.1 then 0 else 1) + (if Z.testBit t.2.1 then 0 else 1) + (if Z.testBit t.2.2 then 0 else 1)
    match ts.find? (fun t => num t == 0) with
    | some _ => true
    | none =>
      match (ts.find? fun t => num t == 1).or ((ts.find? fun t => num t == 2).or ts.head?) with
      | none => false
      | some t => [t.1, t.2.1, t.2.2].all fun a => Z.testBit a ||
          refute N f (ts.filter fun s => !(s.1 == a || s.2.1 == a || s.2.2 == a)) (Z ||| N a)

theorem refute_sound (N : ℕ → ℕ) {c : Set ℕ} (hN : ∀ a ∈ c, ∀ b ∈ c, (N a).testBit b = false) :
    ∀ (f : ℕ) (ts : List (ℕ × ℕ × ℕ)) (Z : ℕ), refute N f ts Z = true → (∀ a ∈ c, Z.testBit a = false) →
      (∀ t ∈ ts, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c) → False := by
  intro f
  induction f with
  | zero => intro ts Z h; simp [refute] at h
  | succ f ih =>
    intro ts Z h hZ ht
    unfold refute at h
    simp only at h
    split at h
    · rename_i t h0
      have h1 := List.find?_some h0
      have h2 := ht t (List.mem_of_find?_eq_some h0)
      simp only [beq_iff_eq, Nat.add_eq_zero_iff, ite_eq_left_iff, one_ne_zero, imp_false, Bool.not_eq_true, Bool.not_eq_false] at h1
      rcases h2 with k | k | k
      · rw [hZ _ k] at h1; exact absurd h1.1.1 (by simp)
      · rw [hZ _ k] at h1; exact absurd h1.1.2 (by simp)
      · rw [hZ _ k] at h1; exact absurd h1.2 (by simp)
    · split at h
      · simp at h
      · rename_i t h0
        have htm : t ∈ ts := by
          rw [Option.or_eq_some_iff] at h0
          rcases h0 with k | ⟨-, k⟩
          · exact List.mem_of_find?_eq_some k
          rw [Option.or_eq_some_iff] at k
          rcases k with k | ⟨-, k⟩
          · exact List.mem_of_find?_eq_some k
          · exact List.mem_of_mem_head? k
        rw [List.all_eq_true] at h
        have go : ∀ a ∈ [t.1, t.2.1, t.2.2], a ∈ c → False := by
          intro a ha hac
          have k := h a ha
          rw [hZ a hac, Bool.false_or] at k
          refine ih _ _ k (fun b hb => ?_) (fun s hs => ht s (List.mem_filter.1 hs).1)
          rw [Nat.testBit_or, hZ b hb, hN a hac b hb]; rfl
        rcases ht t htm with k | k | k
        · exact go _ (by simp) k
        · exact go _ (by simp) k
        · exact go _ (by simp) k

/-- The list of triples as a set of sets of points of `Fin n`. -/
def tri (n : ℕ) [NeZero n] (ts : List (ℕ × ℕ × ℕ)) : Finset (Finset (Fin n)) :=
  (ts.map fun t => {Fin.ofNat n t.1, Fin.ofNat n t.2.1, Fin.ofNat n t.2.2}).toFinset

/-- Marks for the values `p` at `u`. -/
def mark (N : ℕ → ℕ) (u : ℕ) (p : Bool) : ℕ := if p then N u else 2 ^ u

/-- The test that `N` are neighbours in `G`. -/
def NOK (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) : Prop := ∀ a b : Fin n, (N a).testBit b = true → G.Adj a b

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (N : ℕ → ℕ) : Decidable (NOK G N) := inferInstanceAs (Decidable (∀ _ _, _))

theorem no_colours_of [NeZero n] {G : SimpleGraph (Fin n)} {N : ℕ → ℕ} {ts : List (ℕ × ℕ × ℕ)} (hN : NOK G N)
    (hts : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) {f : ℕ} {Z : ℕ} (h : refute N f ts Z = true) {c : Set (Fin n)}
    (hc : Colours G (tri n ts) c) (hZ : ∀ a ∈ c, Z.testBit (a : Fin n) = false) : False := by
  refine refute_sound N (c := {k | ∃ a ∈ c, (a : ℕ) = k}) ?_ f ts Z h ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    by_contra k
    exact hc.indep a ha b hb (hN a b (by simpa using k))
  · rintro _ ⟨a, ha, rfl⟩; exact hZ a ha
  · intro t ht
    obtain ⟨l1, l2, l3⟩ := hts t ht
    obtain ⟨a, ha, hac⟩ := hc.meets {Fin.ofNat n t.1, Fin.ofNat n t.2.1, Fin.ofNat n t.2.2} (by
      unfold tri; rw [List.mem_toFinset, List.mem_map]; exact ⟨t, ht, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl ⟨_, hac, Nat.mod_eq_of_lt l1⟩
    · exact Or.inr (Or.inl ⟨_, hac, Nat.mod_eq_of_lt l2⟩)
    · exact Or.inr (Or.inr ⟨_, hac, Nat.mod_eq_of_lt l3⟩)

theorem mark_ok {G : SimpleGraph (Fin n)} {N : ℕ → ℕ} {F : Finset (Finset (Fin n))} (hN : NOK G N) {c : Set (Fin n)} (hc : Colours G F c)
    {u : Fin n} {p : Bool} (hu : u ∈ c ↔ p = true) : ∀ a ∈ c, (mark N u p).testBit (a : Fin n) = false := by
  intro a ha
  by_contra k
  rw [Bool.not_eq_false] at k
  cases p
  · simp only [mark, Bool.false_eq_true, if_false, Nat.testBit_two_pow, decide_eq_true_eq] at k
    have : u = a := Fin.ext k
    subst this
    simp [ha] at hu
  · simp only [mark, if_true] at k
    exact hc.indep u (hu.2 rfl) a ha (hN u a k)

/-- **The type of two terminals by computation**: a witness for every pair of values in `T`, a refutation for the others. -/
theorem hasType_of [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {N : ℕ → ℕ} {ts : List (ℕ × ℕ × ℕ)} (hN : NOK G N)
    (hts : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) {u v : Fin n} {T : Finset (Bool × Bool)} (f : ℕ) (w : Bool → Bool → Finset (Fin n))
    (h : ∀ p q, if (p, q) ∈ T then Good G (tri n ts) (w p q) ∧ (u ∈ w p q ↔ p = true) ∧ (v ∈ w p q ↔ q = true)
      else refute N f ts (mark N u p ||| mark N v q) = true) : HasType G (tri n ts) u v T := by
  intro p q
  have k := h p q
  split_ifs at k with hT
  · exact iff_of_true (occurs_of _ k) hT
  · refine iff_of_false ?_ hT
    rintro ⟨c, hc, h1, h2⟩
    refine no_colours_of hN hts k hc fun a ha => ?_
    rw [Nat.testBit_or, mark_ok hN hc h1 a ha, mark_ok hN hc h2 a ha]; rfl

theorem forces_of [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {N : ℕ → ℕ} {ts : List (ℕ × ℕ × ℕ)} (hN : NOK G N)
    (hts : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) {u : Fin n} (f : ℕ) (w : Finset (Fin n)) (hw : Good G (tri n ts) w) (p : Bool)
    (h : refute N f ts (mark N u p) = true) : (∃ c, Colours G (tri n ts) c) ∧ ∀ c, Colours G (tri n ts) c → ¬(u ∈ c ↔ p = true) :=
  ⟨⟨w, hw.colours⟩, fun _ hc hu => no_colours_of hN hts h hc (mark_ok hN hc hu)⟩

end Refute

end TypeCosts
