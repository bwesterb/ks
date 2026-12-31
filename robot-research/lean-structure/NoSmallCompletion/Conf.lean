import NoSmallCompletion.Facts

/-! # At most five outside rays, as a finite structure

`W` is the set of outside rays, `H` orthogonality among them, `S u a` says that `u` is orthogonal to the old ray `a` (056ao4, section 1: the support of `u`). -/

open NineTriples

namespace NoSmallCompletion

/-- What the geometry gives about the outside rays. -/
structure Conf (W : Type) where
  H : W → W → Prop
  S : W → Fin 26 → Prop
  /-- the right angle of the graph in the support of `u`, if there is one: `u` is an *anchor* -/
  ed : W → Option (Fin 22)
  κ : Bool
  sym : ∀ {u v}, H u v → H v u
  irr : ∀ {u}, ¬H u u
  /- two different rays have one common normal -/
  o1 : ∀ {u v x y}, u ≠ v → H u x → H v x → H u y → H v y → x = y
  o2 : ∀ {u v x a}, u ≠ v → H u x → H v x → S u a → S v a → False
  o3 : ∀ {u v a b}, u ≠ v → S u a → S v a → S u b → S v b → a = b
  o4 : ∀ {u v a b}, H u v → S u a → S v b → ¬G26.Adj a b
  o5 : ∀ {u v w a}, H u v → H u w → S u a → S v a → S w a → v = w
  /- the table of section 1 -/
  ed_some : ∀ {u e}, ed u = some e → S u (ae e) ∧ S u (be e)
  ed_all : ∀ {u p q}, S u p → S u q → G26.Adj p q → ∃ e, ed u = some e ∧ (p = ae e ∧ q = be e ∨ p = be e ∧ q = ae e)
  ed_third : ∀ {u e b}, ed u = some e → S u b → b = ae e ∨ b = be e ∨ (e = 3 ∧ b = 21)
  pairs : ∀ {u v p q r s}, H u v → S u p → S u q → p ≠ q → S v r → S v s → r ≠ s →
    ∃ i, kind i = κ ∧ (∃ k, bA i k = p) ∧ (∃ k, bA i k = q) ∧ (∃ k, bB i k = r) ∧ ∃ k, bB i k = s

namespace Conf

variable {W : Type} (C : Conf W)

/-- The outside rays can be coloured together with one of the listed old colourings `c`; `J` are the outside rays with value 1. -/
def Ex : Prop := ∃ c ∈ cs, ∃ J : W → Prop, (∀ u v, J u → J v → ¬C.H u v) ∧ (∀ u a, J u → C.S u a → c.testBit a = false) ∧
  (∀ u v w, C.H u v → C.H u w → C.H v w → J u ∨ J v ∨ J w) ∧ (∀ u v a, C.H u v → C.S u a → C.S v a → c.testBit a = true ∨ J u ∨ J v) ∧
  ∀ u p q, C.S u p → C.S u q → G26.Adj p q → c.testBit p = true ∨ c.testBit q = true ∨ J u

variable {C}

lemma ne_of {u v : W} (h : C.H u v) : u ≠ v := fun e => C.irr (by rw [e] at h; exact h)

lemma edge_ne : ∀ e : Fin 22, ae e ≠ be e := by decide
lemma edge_adj : ∀ e : Fin 22, G26.Adj (ae e) (be e) := by decide +kernel

/-- Two anchors are never orthogonal. -/
lemma noBoth {u v : W} {e f : Fin 22} (h : C.H u v) (hu : C.ed u = some e) (hv : C.ed v = some f) : False := by
  have a := C.ed_some hu; have b := C.ed_some hv
  obtain ⟨i, -, ⟨k, h1⟩, ⟨k', h2⟩, ⟨l, h3⟩, ⟨l', h4⟩⟩ := C.pairs h a.1 a.2 (edge_ne e) b.1 b.2 (edge_ne f)
  exact d1 i k k' l l' ⟨by rw [h1, h2]; exact edge_adj e, by rw [h3, h4]; exact edge_adj f⟩

def Big (C : Conf W) (u : W) : Prop := ∃ a b, a ≠ b ∧ C.S u a ∧ C.S u b
def Sml (C : Conf W) (u : W) : Prop := ∃ s : Option (Fin 26), ∀ a, C.S u a ↔ s = some a

lemma sml_or_big (u : W) : C.Sml u ∨ C.Big u := by
  by_cases h : ∃ a, C.S u a
  · obtain ⟨a, ha⟩ := h
    by_cases h' : ∃ b, C.S u b ∧ a ≠ b
    · obtain ⟨b, hb, n⟩ := h'; exact Or.inr ⟨a, b, n, ha, hb⟩
    · exact Or.inl ⟨some a, fun b => ⟨fun hb => by by_contra n; exact h' ⟨b, hb, fun e => n (by rw [e])⟩, fun e => by cases e; exact ha⟩⟩
  · exact Or.inl ⟨none, fun a => ⟨fun ha => absurd ⟨a, ha⟩ h, fun e => by cases e⟩⟩

lemma Big.not_sml {u : W} (h : C.Big u) : ¬C.Sml u := fun ⟨s, hs⟩ => by
  obtain ⟨a, b, n, ha, hb⟩ := h
  exact n (Option.some.inj (((hs a).1 ha).symm.trans ((hs b).1 hb)))

lemma anchor_big {u : W} {e : Fin 22} (h : C.ed u = some e) : C.Big u := ⟨_, _, edge_ne e, C.ed_some h⟩
lemma sml_ed {u : W} (h : C.Sml u) {e : Fin 22} (he : C.ed u = some e) : False := (anchor_big he).not_sml h

/-- An outside ray with two old neighbours has at most one such neighbour. -/
lemma nbig {u v w : W} (h : C.H u v) (h' : C.H u w) (bu : C.Big u) (bv : C.Big v) (bw : C.Big w) : v = w := by
  by_contra n
  obtain ⟨a, b, nab, ha, hb⟩ := bu
  obtain ⟨p, q, npq, hp, hq⟩ := bv
  obtain ⟨r, s, nrs, hr, hs⟩ := bw
  obtain ⟨i, ki, ⟨k1, e1⟩, ⟨k2, e2⟩, ⟨l1, e3⟩, ⟨l2, e4⟩⟩ := C.pairs h ha hb nab hp hq npq
  obtain ⟨j, kj, ⟨k3, e5⟩, ⟨k4, e6⟩, ⟨l3, e7⟩, ⟨l4, e8⟩⟩ := C.pairs h' ha hb nab hr hs nrs
  have ij := d4 i j k1 k2 k3 k4 (ki.trans kj.symm) (by rw [e1, e2]; exact nab) (e1.trans e5.symm) (e2.trans e6.symm)
  subst ij
  have share : ∀ x, C.S v x → C.S w x → False := fun x => C.o2 n (C.sym h) (C.sym h')
  rcases d5 l1 l2 l3 l4 (fun e => npq (by rw [← e3, ← e4, e])) (fun e => nrs (by rw [← e7, ← e8, e])) with e | e | e | e
  · exact share p hp (by rw [← e3, e, e7]; exact hr)
  · exact share p hp (by rw [← e3, e, e8]; exact hs)
  · exact share q hq (by rw [← e4, e, e7]; exact hr)
  · exact share q hq (by rw [← e4, e, e8]; exact hs)

/-- If `u`, `v` and an old ray form a base, `u` or `v` has no other old neighbour. -/
lemma msmall {u v : W} {a : Fin 26} (h : C.H u v) (hu : C.S u a) (hv : C.S v a) : C.Sml u ∨ C.Sml v := by
  rcases sml_or_big (C := C) u with s | ⟨p, q, n, hp, hq⟩
  · exact Or.inl s
  rcases sml_or_big (C := C) v with s | ⟨r, s, n', hr, hs⟩
  · exact Or.inr s
  exfalso
  obtain ⟨b, hb, nb⟩ : ∃ b, C.S u b ∧ a ≠ b := by
    by_cases e : a = p
    · exact ⟨q, hq, by rw [e]; exact n⟩
    · exact ⟨p, hp, e⟩
  obtain ⟨b', hb', nb'⟩ : ∃ b, C.S v b ∧ a ≠ b := by
    by_cases e : a = r
    · exact ⟨s, hs, by rw [e]; exact n'⟩
    · exact ⟨r, hr, e⟩
  obtain ⟨i, -, ⟨k, h1⟩, -, ⟨l, h2⟩, -⟩ := C.pairs h hu hb nb hv hb' nb'
  exact d2 i k l (h1.trans h2.symm)

/-- The anchor with three old neighbours has no neighbour with two. -/
lemma sp_nobig {u v : W} (h : C.H u v) (hu : C.Big u) (hv : C.ed v = some 3) : False := by
  obtain ⟨p, q, n, hp, hq⟩ := hu
  have b := C.ed_some hv
  obtain ⟨i, -, ⟨k, h1⟩, ⟨k', h2⟩, -⟩ := C.pairs (C.sym h) b.1 b.2 (edge_ne 3) hp hq n
  exact d3 i k k' ⟨h1, h2⟩

/-- If an anchor `v` is in a base with an outside and an old ray, it is the one with three old neighbours. -/
lemma m_anchor {u v : W} {a : Fin 26} (h : C.H u v) (hu : C.S u a) (hv : C.S v a) {e : Fin 22} (he : C.ed v = some e) : e = 3 ∧ a = 21 := by
  have s := C.ed_some he
  rcases C.ed_third he hv with r | r | r
  · exact absurd (r ▸ edge_adj e) (C.o4 h hu s.2)
  · exact absurd (r ▸ (edge_adj e).symm) (C.o4 h hu s.1)
  · exact r

/-- The anchor with three old neighbours is unique. -/
lemma sp_unique {u v : W} (hu : C.ed u = some 3) (hv : C.ed v = some 3) : u = v := by
  by_contra n
  have a := C.ed_some hu; have b := C.ed_some hv
  exact edge_ne 3 (C.o3 n a.1 b.1 a.2 b.2)

/-- For orthogonal `u`, `v` one option records which of them is an anchor. -/
lemma pick2 {u v : W} (h : C.H u v) : ∃ o, (∀ e, C.ed u = some e → o = some e) ∧ (∀ e, C.ed v = some e → o = some e) ∧ (o = C.ed u ∨ o = C.ed v) := by
  cases hu : C.ed u with
  | none => exact ⟨C.ed v, fun e he => (by cases he), fun e he => he, Or.inr rfl⟩
  | some e => exact ⟨some e, fun f hf => hf, fun f hf => (noBoth h hu hf).elim, Or.inl rfl⟩

lemma wv_false {w : W} {e : Fin 22} {s : Option (Fin 26)} (he : C.ed w = some e) (hn : e = 3 ∨ ∃ u, C.H w u ∧ ∀ a, s = some a → C.S u a) :
    wv s (some e) = false := by
  by_contra h
  cases s with
  | none => simp [wv] at h
  | some a =>
    rw [Bool.not_eq_false] at h
    simp only [wv, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨h3, h⟩ := h
    obtain ⟨u, hu, hs⟩ := hn.resolve_left h3
    have sa := hs a rfl
    have s := C.ed_some he
    rcases h with ((h | h) | h) | h
    · exact C.o4 hu s.2 sa (h ▸ (edge_adj e).symm)
    · exact C.o4 hu s.1 sa (h ▸ edge_adj e)
    · exact C.o4 (C.sym hu) sa s.1 h
    · exact C.o4 (C.sym hu) sa s.2 h

lemma wx_false {s : Option (Fin 26)} {o : Option (Fin 22)} (h : wv s o = false) : wx s o = false := by
  cases s <;> cases o <;> simp_all [wv, wx]

/-- Reading a hit from a fact. -/
lemma hv {w : W} {e : Fin 22} {s : Option (Fin 26)} {o : Option (Fin 22)} {c : ℕ} (h : (wv s o || ht o c) = true) (he : C.ed w = some e)
    (ho : o = some e) (hn : e = 3 ∨ ∃ u, C.H w u ∧ ∀ a, s = some a → C.S u a) : c.testBit (ae e) = true ∨ c.testBit (be e) = true := by
  rw [ho, wv_false he hn, Bool.false_or] at h
  simpa [ht] using h
lemma hx {w : W} {e : Fin 22} {s : Option (Fin 26)} {o : Option (Fin 22)} {c : ℕ} (h : (wx s o || ht o c) = true) (he : C.ed w = some e)
    (ho : o = some e) (hn : e = 3 ∨ ∃ u, C.H w u ∧ ∀ a, s = some a → C.S u a) : c.testBit (ae e) = true ∨ c.testBit (be e) = true := by
  rw [ho, wx_false (wv_false he hn), Bool.false_or] at h
  simpa [ht] using h

lemma zr_zero {u : W} {s : Option (Fin 26)} {c : ℕ} (hs : ∀ a, C.S u a ↔ s = some a) (h : zr s c = true) {a : Fin 26} (ha : C.S u a) : c.testBit a = false := by
  rw [(hs a).1 ha] at h; simpa [zr] using h

/-- **Extension.**  `I` is a set of outside rays without a right angle, 0 on its supports, that meets every triangle of outside rays and every base with one old ray that `c`
misses; every anchor outside `I` that is orthogonal to a member of `I`, or is number 3, is hit by `c`.  Then the other anchors that `c` misses can be added. -/
theorem ext {c : ℕ} (hc : c ∈ cs) (I : W → Prop) (ind : ∀ u v, I u → I v → ¬C.H u v) (zero : ∀ u a, I u → C.S u a → c.testBit a = false)
    (tri : ∀ u v w, C.H u v → C.H u w → C.H v w → I u ∨ I v ∨ I w) (mm : ∀ u v a, C.H u v → C.S u a → C.S v a → c.testBit a = true ∨ I u ∨ I v)
    (nd : ∀ w e, C.ed w = some e → ¬I w → (e = 3 ∨ ∃ u, C.H w u ∧ I u) → c.testBit (ae e) = true ∨ c.testBit (be e) = true) : C.Ex := by
  refine ⟨c, hc, fun u => I u ∨ (¬I u ∧ ∃ e, C.ed u = some e ∧ c.testBit (ae e) = false ∧ c.testBit (be e) = false), ?_, ?_, ?_, ?_, ?_⟩
  · have mix : ∀ u v, I u → (¬I v ∧ ∃ e, C.ed v = some e ∧ c.testBit (ae e) = false ∧ c.testBit (be e) = false) → ¬C.H v u := by
      rintro u v hu ⟨hv, e, he, h1, h2⟩ h
      rcases nd v e he hv (Or.inr ⟨u, h, hu⟩) with h | h
      · rw [h1] at h; cases h
      · rw [h2] at h; cases h
    rintro u v (hu | hu) (hv | hv) h
    · exact ind u v hu hv h
    · exact mix u v hu hv (C.sym h)
    · exact mix v u hv hu h
    · obtain ⟨-, e, he, -⟩ := hu
      obtain ⟨-, f, hf, -⟩ := hv
      exact noBoth h he hf
  · rintro u a (hu | ⟨hu, e, he, h1, h2⟩) ha
    · exact zero u a hu ha
    · rcases C.ed_third he ha with r | r | ⟨r, -⟩
      · rw [r]; exact h1
      · rw [r]; exact h2
      · rcases nd u e he hu (Or.inl r) with h | h
        · rw [h1] at h; cases h
        · rw [h2] at h; cases h
  · intro u v w h1 h2 h3
    exact (tri u v w h1 h2 h3).imp Or.inl (Or.imp Or.inl Or.inl)
  · intro u v a h1 h2 h3
    exact (mm u v a h1 h2 h3).imp_right (Or.imp Or.inl Or.inl)
  · intro u p q hp hq h
    obtain ⟨e, he, r⟩ := C.ed_all hp hq h
    by_cases hu : I u
    · exact Or.inr (Or.inr (Or.inl hu))
    by_cases h1 : c.testBit (ae e) = true
    · rcases r with ⟨r, -⟩ | ⟨-, r⟩
      · exact Or.inl (by rw [r]; exact h1)
      · exact Or.inr (Or.inl (by rw [r]; exact h1))
    by_cases h2 : c.testBit (be e) = true
    · rcases r with ⟨-, r⟩ | ⟨r, -⟩
      · exact Or.inr (Or.inl (by rw [r]; exact h2))
      · exact Or.inl (by rw [r]; exact h2)
    exact Or.inr (Or.inr (Or.inr ⟨hu, e, he, by simpa using h1, by simpa using h2⟩))

end Conf

end NoSmallCompletion
