import TypeCosts.Statement
import SevenApart.Four

/-!
# Sections 1 to 3 of 057, for any graph without a 4-cycle

`fail_two`: section 1.  `implication`: section 2.  `equality_six`: section 3.
-/

open SevenApart (NoSquare four_triples triangle_share)

namespace TypeCosts

variable {W : Type*} {G : SimpleGraph W} {F : Finset (Finset W)} {r s x y : W}

/-- No two joined points. -/
def Ind (G : SimpleGraph W) (c : Set W) : Prop := ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b

theorem Ind.insert {c : Set W} (h : Ind G c) {y : W} (hy : ∀ a ∈ c, ¬G.Adj y a) : Ind G (insert y c) := by
  rintro a (rfl | ha) b (rfl | hb)
  · exact G.irrefl
  · exact hy b hb
  · exact fun e => hy a ha e.symm
  · exact h a ha b hb

theorem ind_pair (h : ¬G.Adj r s) : Ind G {r, s} := by
  refine Ind.insert (c := {s}) ?_ ?_
  · rintro a rfl b rfl; exact G.irrefl
  · rintro a rfl; exact h

/-- A point outside a triangle is joined to at most one of its points. -/
theorem near_unique (hG : NoSquare G) {t : Finset W} (ht : G.IsNClique 3 t) (hs : s ∉ t) {a b : W} (ha : a ∈ t) (hb : b ∈ t)
    (h1 : G.Adj s a) (h2 : G.Adj s b) : a = b := by
  classical
  by_contra hab
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ t, w ∉ ({a, b} : Finset W) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    have := ht.card_eq
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  exact hG s a w b (fun h => hs (h ▸ hw)) hab h1 (ht.isClique ha hw (Ne.symm hwn.1)) (ht.isClique hw hb hwn.2) h2.symm

/-- Two different points have at most one common neighbour. -/
theorem common_unique (hG : NoSquare G) (hxy : x ≠ y) {p q : W} (h1 : G.Adj x p) (h2 : G.Adj y p) (h3 : G.Adj x q) (h4 : G.Adj y q) :
    p = q := by
  by_contra h
  exact hG x p y q hxy h h1 h2.symm h4 h3.symm

theorem triple_eq {t : Finset W} (ht : G.IsNClique 3 t) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w, w ∈ t ↔ w = a ∨ w = b ∨ w = c := by
  classical
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  exact ⟨a, b, c, h1.ne, h2.ne, h3.ne, by simp⟩

/-- A base with a named member. -/
theorem triple_at {t : Finset W} (ht : G.IsNClique 3 t) {a : W} (ha : a ∈ t) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w, w ∈ t ↔ w = a ∨ w = b ∨ w = c := by
  obtain ⟨p, q, z, h1, h2, h3, h⟩ := triple_eq ht
  rcases (h a).1 ha with rfl | rfl | rfl
  · exact ⟨q, z, h1, h2, h3, h⟩
  · exact ⟨p, z, h1.symm, h3, h2, fun w => by rw [h w]; tauto⟩
  · exact ⟨p, q, h2.symm, h3.symm, h1, fun w => by rw [h w]; tauto⟩

/-- **Section 1**: disjoint triples have at most one contact. -/
theorem one_contact (hG : NoSquare G) {t t' : Finset W} (ht : G.IsNClique 3 t) (ht' : G.IsNClique 3 t') (hd : Disjoint t t') {a a' b b' : W}
    (ha : a ∈ t) (ha' : a' ∈ t) (hb : b ∈ t') (hb' : b' ∈ t') (h : G.Adj a b) (h' : G.Adj a' b') : a = a' ∧ b = b' := by
  have n1 : a ∉ t' := fun e => Finset.disjoint_left.1 hd ha e
  have n2 : a' ∉ t' := fun e => Finset.disjoint_left.1 hd ha' e
  have n3 : b ∉ t := fun e => Finset.disjoint_left.1 hd e hb
  by_cases e : a = a'
  · subst e; exact ⟨rfl, near_unique hG ht' n1 hb hb' h h'⟩
  by_cases e' : b = b'
  · subst e'; exact ⟨near_unique hG ht n3 ha ha' h.symm h'.symm, rfl⟩
  exact (hG a b b' a' (fun k => n1 (k ▸ hb')) (fun k => n2 (k ▸ hb)) h (ht'.isClique hb hb' e') h'.symm (ht.isClique ha' ha (Ne.symm e))).elim

/-- An unmet triple is forced or has two free slots. -/
theorem forced_or (hG : NoSquare G) {t : Finset W} (ht : G.IsNClique 3 t) (hr : r ∉ t) (hs : s ∉ t) :
    (∃ p q z, Forced G r s t p q z) ∨ ∃ z ∈ t, ∃ z' ∈ t, z ≠ z' ∧ (¬G.Adj r z ∧ ¬G.Adj s z) ∧ ¬G.Adj r z' ∧ ¬G.Adj s z' := by
  obtain ⟨a, b, c, h1, h2, h3, h⟩ := triple_eq ht
  have ma : a ∈ t := (h a).2 (by simp)
  have mb : b ∈ t := (h b).2 (by simp)
  have mc : c ∈ t := (h c).2 (by simp)
  have ur := fun {a b} ha hb => near_unique hG ht hr (a := a) (b := b) ha hb
  have us := fun {a b} ha hb => near_unique hG ht hs (a := a) (b := b) ha hb
  have mk : ∀ p q z, p ∈ t → q ∈ t → z ∈ t → p ≠ q → p ≠ z → q ≠ z → (∀ w, w ∈ t ↔ w = p ∨ w = q ∨ w = z) → G.Adj r p → G.Adj s q →
      ∃ p q z, Forced G r s t p q z := fun p q z hp hq hz n1 n2 n3 e k1 k2 =>
    ⟨p, q, z, e, n1, n2, n3, hr, hs, k1, k2, fun k => n2 (ur hp hz k1 k), fun k => n3 (us hq hz k2 k)⟩
  by_cases ra : G.Adj r a
  · have rb : ¬G.Adj r b := fun k => h1 (ur ma mb ra k)
    have rc : ¬G.Adj r c := fun k => h2 (ur ma mc ra k)
    by_cases sb : G.Adj s b
    · exact Or.inl (mk a b c ma mb mc h1 h2 h3 h ra sb)
    by_cases sc : G.Adj s c
    · exact Or.inl (mk a c b ma mc mb h2 h1 h3.symm (fun w => by rw [h w]; tauto) ra sc)
    exact Or.inr ⟨b, mb, c, mc, h3, ⟨rb, sb⟩, rc, sc⟩
  by_cases rb : G.Adj r b
  · have rc : ¬G.Adj r c := fun k => h3 (ur mb mc rb k)
    by_cases sa : G.Adj s a
    · exact Or.inl (mk b a c mb ma mc h1.symm h3 h2 (fun w => by rw [h w]; tauto) rb sa)
    by_cases sc : G.Adj s c
    · exact Or.inl (mk b c a mb mc ma h3 h1.symm h2.symm (fun w => by rw [h w]; tauto) rb sc)
    exact Or.inr ⟨a, ma, c, mc, h2, ⟨ra, sa⟩, rc, sc⟩
  by_cases sa : G.Adj s a
  · have sb : ¬G.Adj s b := fun k => h1 (us ma mb sa k)
    have sc : ¬G.Adj s c := fun k => h2 (us ma mc sa k)
    by_cases rc : G.Adj r c
    · exact Or.inl (mk c a b mc ma mb h2.symm h3.symm h1 (fun w => by rw [h w]; tauto) rc sa)
    exact Or.inr ⟨b, mb, c, mc, h3, ⟨rb, sb⟩, rc, sc⟩
  by_cases sb : G.Adj s b
  · have sc : ¬G.Adj s c := fun k => h3 (us mb mc sb k)
    by_cases rc : G.Adj r c
    · exact Or.inl (mk c b a mc mb ma h3.symm h2.symm h1.symm (fun w => by rw [h w]; tauto) rc sb)
    exact Or.inr ⟨a, ma, c, mc, h2, ⟨ra, sa⟩, rc, sc⟩
  exact Or.inr ⟨a, ma, b, mb, h1, ⟨ra, sa⟩, rb, sb⟩

theorem Forced.mem {t : Finset W} {p q z : W} (h : Forced G r s t p q z) : p ∈ t ∧ q ∈ t ∧ z ∈ t :=
  ⟨(h.eq p).2 (by simp), (h.eq q).2 (by simp), (h.eq z).2 (by simp)⟩

theorem exists_avail (hG : NoSquare G) {t : Finset W} (ht : G.IsNClique 3 t) (hr : r ∉ t) (hs : s ∉ t) :
    ∃ z ∈ t, ¬G.Adj r z ∧ ¬G.Adj s z := by
  rcases forced_or hG ht hr hs with ⟨p, q, z, h⟩ | ⟨z, hz, -, -, -, h, -⟩
  · exact ⟨z, h.mem.2.2, h.rz, h.sz⟩
  · exact ⟨z, hz, h⟩

/-- Two unmet triples: a choice, or both are forced with joined outputs. -/
theorem core_two (hG : NoSquare G) {t₁ t₂ : Finset W} (h₁ : G.IsNClique 3 t₁) (h₂ : G.IsNClique 3 t₂) (r1 : r ∉ t₁) (s1 : s ∉ t₁)
    (r2 : r ∉ t₂) (s2 : s ∉ t₂) :
    (∃ a ∈ t₁, ∃ b ∈ t₂, (¬G.Adj r a ∧ ¬G.Adj s a) ∧ (¬G.Adj r b ∧ ¬G.Adj s b) ∧ ¬G.Adj a b) ∨ Gadget G r s t₁ t₂ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc, hno⟩ := hcon
  have H : ∀ a ∈ t₁, ∀ b ∈ t₂, (¬G.Adj r a ∧ ¬G.Adj s a) → (¬G.Adj r b ∧ ¬G.Adj s b) → G.Adj a b := fun a ha b hb k k' => by
    by_contra h; exact hc ⟨a, ha, b, hb, k, k', h⟩
  obtain ⟨a₀, ha₀, ka₀⟩ := exists_avail hG h₁ r1 s1
  obtain ⟨b₀, hb₀, kb₀⟩ := exists_avail hG h₂ r2 s2
  rcases forced_or hG h₁ r1 s1 with ⟨p₁, q₁, z₁, f₁⟩ | ⟨z, hz, z', hz', hne, k, k'⟩
  swap
  · have : b₀ ∉ t₁ := fun e => G.irrefl (H b₀ e b₀ hb₀ kb₀ kb₀)
    exact hne (near_unique hG h₁ this hz hz' (H z hz b₀ hb₀ k kb₀).symm (H z' hz' b₀ hb₀ k' kb₀).symm)
  rcases forced_or hG h₂ r2 s2 with ⟨p₂, q₂, z₂, f₂⟩ | ⟨z, hz, z', hz', hne, k, k'⟩
  swap
  · have : a₀ ∉ t₂ := fun e => G.irrefl (H a₀ ha₀ a₀ e ka₀ ka₀)
    exact hne (near_unique hG h₂ this hz hz' (H a₀ ha₀ z hz ka₀ k) (H a₀ ha₀ z' hz' ka₀ k'))
  have k1 : ¬G.Adj r z₁ ∧ ¬G.Adj s z₁ := ⟨f₁.rz, f₁.sz⟩
  have k2 : ¬G.Adj r z₂ ∧ ¬G.Adj s z₂ := ⟨f₂.rz, f₂.sz⟩
  have hz := H z₁ f₁.mem.2.2 z₂ f₂.mem.2.2 k1 k2
  refine hno ⟨Finset.disjoint_left.2 fun w w1 w2 => ?_, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, hz⟩
  have n1 : z₁ ∉ t₂ := fun e => G.irrefl (H z₁ f₁.mem.2.2 z₁ e k1 k1)
  have hw : z₁ ≠ w := fun e => n1 (e ▸ w2)
  have := near_unique hG h₂ n1 w2 f₂.mem.2.2 (h₁.isClique f₁.mem.2.2 w1 hw) hz
  exact G.irrefl (H z₂ (this ▸ w1) z₂ f₂.mem.2.2 k2 k2)

/-- `r` and `s` can be 1 together. -/
def Together (G : SimpleGraph W) (F : Finset (Finset W)) (r s : W) : Prop := ∃ c, Colours G F c ∧ r ∈ c ∧ s ∈ c

/-- Two more points finish the selection, together with a triple none of whose points is joined to `r` or `s`. -/
theorem finish (hG : NoSquare G) (hrs : ¬G.Adj r s) (C : Finset W) {a b : W} (ka : ¬G.Adj r a ∧ ¬G.Adj s a) (kb : ¬G.Adj r b ∧ ¬G.Adj s b)
    (hab : ¬G.Adj a b)
    (hcov : ∀ t ∈ F, r ∈ t ∨ s ∈ t ∨ a ∈ t ∨ b ∈ t ∨ t = C ∧ G.IsNClique 3 C ∧ ∀ z ∈ C, ¬G.Adj r z ∧ ¬G.Adj s z) : Together G F r s := by
  have i0 : Ind G {b, r, s} := (ind_pair hrs).insert (by rintro z (rfl | rfl) k; exacts [kb.1 k.symm, kb.2 k.symm])
  have i1 : Ind G {a, b, r, s} := i0.insert (by
    rintro z (rfl | rfl | rfl) k
    · exact hab k
    · exact ka.1 k.symm
    · exact ka.2 k.symm)
  by_cases hC : a ∉ C ∧ b ∉ C ∧ G.IsNClique 3 C ∧ ∀ z ∈ C, ¬G.Adj r z ∧ ¬G.Adj s z
  · obtain ⟨aC, bC, cC, gC⟩ := hC
    obtain ⟨z, hz, k1, k2⟩ := exists_avail hG cC aC bC
    refine ⟨{z, a, b, r, s}, ⟨i1.insert ?_, fun t ht => ?_⟩, by simp, by simp⟩
    · rintro w (rfl | rfl | rfl | rfl) k
      · exact k1 k.symm
      · exact k2 k.symm
      · exact (gC z hz).1 k.symm
      · exact (gC z hz).2 k.symm
    · rcases hcov t ht with h | h | h | h | ⟨rfl, -⟩
      · exact ⟨r, h, by simp⟩
      · exact ⟨s, h, by simp⟩
      · exact ⟨a, h, by simp⟩
      · exact ⟨b, h, by simp⟩
      · exact ⟨z, hz, by simp⟩
  · refine ⟨{a, b, r, s}, ⟨i1, fun t ht => ?_⟩, by simp, by simp⟩
    rcases hcov t ht with h | h | h | h | ⟨rfl, h1, h2⟩
    · exact ⟨r, h, by simp⟩
    · exact ⟨s, h, by simp⟩
    · exact ⟨a, h, by simp⟩
    · exact ⟨b, h, by simp⟩
    · by_cases ha : a ∈ t
      · exact ⟨a, ha, by simp⟩
      · by_cases hb : b ∈ t
        · exact ⟨b, hb, by simp⟩
        · exact absurd ⟨ha, hb, h1, h2⟩ hC

/-- **Section 1.**  `r, s` not joined and never 1 together.  If at most two triples `U` are not met by `r, s`, apart from one triple `C`
none of whose points is joined to `r` or `s`, then `U` consists of two triples that form a gadget. -/
theorem fail_two (hG : NoSquare G) (hrs : ¬G.Adj r s) (h : ¬Together G F r s) (C : Finset W) (U : Finset (Finset W)) (hU : U.card ≤ 2)
    (hUF : ∀ t ∈ U, G.IsNClique 3 t ∧ r ∉ t ∧ s ∉ t)
    (hcov : ∀ t ∈ F, r ∈ t ∨ s ∈ t ∨ t ∈ U ∨ t = C ∧ G.IsNClique 3 C ∧ ∀ z ∈ C, ¬G.Adj r z ∧ ¬G.Adj s z) :
    ∃ t₁ t₂, (∀ t, t ∈ U ↔ t = t₁ ∨ t = t₂) ∧ Gadget G r s t₁ t₂ := by
  classical
  have kr : ¬G.Adj r r ∧ ¬G.Adj s r := ⟨G.irrefl, fun k => hrs k.symm⟩
  obtain h0 | h0 | h0 : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  · rw [Finset.card_eq_zero] at h0; subst h0
    exact (h (finish hG hrs C kr kr G.irrefl fun t ht => by
      rcases hcov t ht with k | k | k | k
      · exact Or.inl k
      · tauto
      · simp at k
      · tauto)).elim
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 h0
    obtain ⟨c, r1, s1⟩ := hUF t (by simp)
    obtain ⟨z, hz, kz⟩ := exists_avail hG c r1 s1
    exact (h (finish hG hrs C kz kz G.irrefl fun t' ht => by
      rcases hcov t' ht with k | k | k | k
      · tauto
      · tauto
      · rw [Finset.mem_singleton] at k; subst k; tauto
      · tauto)).elim
  · obtain ⟨t₁, t₂, -, rfl⟩ := Finset.card_eq_two.1 h0
    obtain ⟨c1, r1, s1⟩ := hUF t₁ (by simp)
    obtain ⟨c2, r2, s2⟩ := hUF t₂ (by simp)
    refine ⟨t₁, t₂, by simp, ?_⟩
    rcases core_two hG c1 c2 r1 s1 r2 s2 with ⟨a, ha, b, hb, ka, kb, hab⟩ | k
    · exact (h (finish hG hrs C ka kb hab fun t' ht => by
        rcases hcov t' ht with k | k | k | k
        · tauto
        · tauto
        · rw [Finset.mem_insert, Finset.mem_singleton] at k
          rcases k with rfl | rfl <;> tauto
        · tauto)).elim
    · exact k

theorem Gadget.ne {t₁ t₂ : Finset W} (h : Gadget G r s t₁ t₂) : t₁ ≠ t₂ := by
  rintro rfl
  obtain ⟨hd, p, q, z, -, -, -, f, -⟩ := h
  exact Finset.disjoint_left.1 hd f.mem.1 f.mem.1

open Classical in
/-- At most four triples not met by `r, s`, and `r, s` never 1 together: one of the triples is forced. -/
theorem forced_exists (hG : NoSquare G) (hF : ∀ t ∈ F, G.IsNClique 3 t) (hrs : ¬G.Adj r s) (h : ¬Together G F r s)
    (h4 : (F.filter fun t => r ∉ t ∧ s ∉ t).card ≤ 4) : ∃ t ∈ F, ∃ p q z, Forced G r s t p q z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, c1, c2, c3⟩ := four_triples hG (F.filter fun t => r ∉ t ∧ s ∉ t) (fun t ht => hF t (Finset.mem_filter.1 ht).1) h4
    ({z | ¬G.Adj r z ∧ ¬G.Adj s z} : Set W) (fun t ht => by
      obtain ⟨ht, hr, hs⟩ := Finset.mem_filter.1 ht
      rcases forced_or hG (hF t ht) hr hs with ⟨p, q, z, f⟩ | ⟨z, hz, z', hz', k⟩
      · exact (hcon t ht p q z f).elim
      · exact ⟨z, hz, z', hz', k.1, k.2.1, k.2.2⟩)
  refine h ⟨insert r (insert s c), ⟨Ind.insert (Ind.insert c2 ?_) ?_, fun t ht => ?_⟩, by simp, by simp⟩
  · exact fun a ha => (c1 ha).2
  · rintro a (rfl | ha)
    · exact hrs
    · exact (c1 ha).1
  · by_cases hr : r ∈ t
    · exact ⟨r, hr, by simp⟩
    by_cases hs : s ∈ t
    · exact ⟨s, hs, by simp⟩
    obtain ⟨a, ha, hac⟩ := c3 t (Finset.mem_filter.2 ⟨ht, hr, hs⟩)
    exact ⟨a, ha, by simp [hac]⟩

open Classical in
/-- If at most four triples miss `x`, then `x` can be 1. -/
theorem select_one (hG : NoSquare G) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h4 : (F.filter fun t => x ∉ t).card ≤ 4) :
    ∃ c, Colours G F c ∧ x ∈ c := by
  by_contra h
  have h' : ¬Together G F x x := fun ⟨c, h1, h2, _⟩ => h ⟨c, h1, h2⟩
  obtain ⟨t, ht, p, q, z, f⟩ := forced_exists hG hF G.irrefl h' (by simpa using h4)
  exact f.pq (near_unique hG (hF t ht) f.r_out f.mem.1 f.mem.2.1 f.rp f.sq)

end TypeCosts
