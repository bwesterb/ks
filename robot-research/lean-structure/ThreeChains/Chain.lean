import FieldRecovered.Main

/-! # Section 1: a shortest chain at one axis

`Full G S v c₁ c₂ N s x y u w`: bases `{c_(s k), x k, y k}`, `k = 0, …, N`, at the two blockers of `v` in turn, with `u ⊥ x 0`, `y k ⊥ x (k+1)`, `y N ⊥ w` and two members `u`, `w` of `S`
that are not blockers of `v`. -/

open TriangleRules OneFailure AnyDeletion

namespace ThreeChains

variable {V : Type} {G : SimpleGraph V} {S : Set V} {v c1 c2 : V}

structure Half (G : SimpleGraph V) (S : Set V) (v c1 c2 : V) (N : ℕ) (s : ℕ → Bool) (x y : ℕ → V) (u : V) : Prop where
  base : ∀ k ≤ N, Base G (cen c1 c2 (s k)) (x k) (y k) ∧ x k ≠ v ∧ y k ≠ v
  next : ∀ k < N, s (k + 1) = !s k ∧ G.Adj (y k) (x (k + 1))
  start : u ∈ S ∧ ¬G.Adj v u ∧ G.Adj (x 0) u

structure Full (G : SimpleGraph V) (S : Set V) (v c1 c2 : V) (N : ℕ) (s : ℕ → Bool) (x y : ℕ → V) (u w : V) : Prop extends Half G S v c1 c2 N s x y u where
  stop : w ∈ S ∧ ¬G.Adj v w ∧ G.Adj (y N) w

/-- Another side at the end. -/
theorem Half.ext {N : ℕ} {s : ℕ → Bool} {x y : ℕ → V} {u : V} (h : Half G S v c1 c2 N s x y u) {p q : V} (hb : Base G (cen c1 c2 (!s N)) p q) (pv : p ≠ v) (qv : q ≠ v) (e : G.Adj (y N) p) :
    ∃ s' x' y', Half G S v c1 c2 (N + 1) s' x' y' u ∧ s' (N + 1) = !s N ∧ x' (N + 1) = p ∧ y' (N + 1) = q := by
  refine ⟨fun k => if k ≤ N then s k else !s N, fun k => if k ≤ N then x k else p, fun k => if k ≤ N then y k else q, ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩, by simp, by simp, by simp⟩
  · by_cases l : k ≤ N
    · simp only [l, if_true]; exact h.base k l
    · simp only [l, if_false]; exact ⟨hb, pv, qv⟩
  · by_cases l : k < N
    · have l' : k + 1 ≤ N := l
      simp only [l.le, l', if_true]; exact h.next k l
    · obtain rfl : k = N := by omega
      simpa using e
  · simpa using h.start

/-- Two rays have at most one common perpendicular. -/
theorem common (sq : OneCut.NoSquare G) {a b s t : V} (ab : a ≠ b) (as : G.Adj a s) (bs : G.Adj b s) (at' : G.Adj a t) (bt : G.Adj b t) : s = t := by
  by_contra n
  exact sq s a t b n ab as.symm at' bt.symm bs

/-- The other leaf is determined. -/
theorem partner (sq : OneCut.NoSquare G) {c y z z' : V} (h : Base G c y z) (h' : Base G c y z') : z = z' := common sq h.1.ne h.2.1 h.2.2 h'.2.1 h'.2.2

/-- A chain exists if all bases without `v` are met by `S`. -/
theorem exists_full {X : V → E} (hx : IsKS X) (d : SignField.DeletionColouring (orthGraph X) S v) (hB : ∀ s, s ∈ blockers (orthGraph X) S v ↔ s = c1 ∨ s = c2) :
    ∃ N s x y u w, Full (orthGraph X) S v c1 c2 N s x y u w := by
  have sq := square_of_ks hx
  -- a half chain with a given last leaf
  have half : ∀ {s y}, Forced X S v c1 c2 s y → ∃ N s' x' y' u, Half (orthGraph X) S v c1 c2 N s' x' y' u ∧ s' N = s ∧ y' N = y := by
    intro s y f
    induction f with
    | start s y z c h hc nc zc => exact ⟨0, fun _ => s, fun _ => z, fun _ => y, c, ⟨fun k _ => ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2.2, h.2.1⟩, fun k hk => absurd hk (Nat.not_lt_zero k), hc, nc, zc⟩, rfl, rfl⟩
    | step s y y' z' f h yz ih =>
      obtain ⟨N, s', x', y'', u, H, e1, e2⟩ := ih
      obtain ⟨s2, x2, y2, H2, g1, g2, g3⟩ := H.ext (p := z') (q := y') (by rw [e1]; exact ⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩) h.2.2 h.2.1 (by rw [e2]; exact yz)
      exact ⟨N + 1, s2, x2, y2, u, H2, by rw [g1, e1], g3⟩
  -- the chain back from a second forced leaf
  have back : ∀ {s z}, Forced X S v c1 c2 s z → ∀ {y}, Star X v c1 c2 s z y → ∀ {N s' x' y' u}, Half (orthGraph X) S v c1 c2 N s' x' y' u → s' N = s → y' N = y →
      ∃ N s x y u w, Full (orthGraph X) S v c1 c2 N s x y u w := by
    intro s z f
    induction f with
    | start s z y' c h hc nc yc =>
      intro y hy N s' x' y'' u H e1 e2
      rw [partner sq h.1 hy.1, ← e2] at yc
      exact ⟨N, s', x', y'', u, c, H, hc, nc, yc⟩
    | step s p z y' f h py ih =>
      intro y hy N s' x' y'' u H e1 e2
      rw [partner sq h.1 hy.1] at py
      obtain ⟨q, hq⟩ := f.star
      obtain ⟨s2, x2, y2, H2, g1, g2, g3⟩ := H.ext (p := p) (q := q) (by rw [e1, Bool.not_not]; exact hq.1) hq.2.1 hq.2.2 (by rw [e2]; exact py.symm)
      exact ih hq H2 (by rw [g1, e1, Bool.not_not]) g3
  obtain ⟨s, y, z, st, fy, fz⟩ := conflict hx d hB
  obtain ⟨N, s', x', y', u, H, e1, e2⟩ := half fy
  exact back fz st.swap H e1 e2

/-- **A shortest chain**: no member of `S` except the centre, `u` at the beginning and `w` at the end is perpendicular to a leaf. -/
theorem exists_short {X : V → E} (hx : IsKS X) (d : SignField.DeletionColouring (orthGraph X) S v) (hB : ∀ s, s ∈ blockers (orthGraph X) S v ↔ s = c1 ∨ s = c2) :
    ∃ N s x y u w, Full (orthGraph X) S v c1 c2 N s x y u w ∧ ∀ k ≤ N, ∀ d ∈ S, ¬(orthGraph X).Adj v d → ((orthGraph X).Adj (x k) d → k = 0) ∧ ((orthGraph X).Adj (y k) d → k = N) := by
  classical
  have ex := exists_full hx d hB
  obtain ⟨s, x, y, u, w, H⟩ := Nat.find_spec ex
  refine ⟨_, s, x, y, u, w, H, fun k hk d hd nd => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra k0
    refine Nat.find_min ex (m := Nat.find ex - k) (by omega) ⟨fun l => s (k + l), fun l => x (k + l), fun l => y (k + l), d, w, ⟨fun l hl => H.base _ (by omega), fun l hl => H.next (k + l) (by omega), hd, nd, h⟩, ?_⟩
    have := H.stop
    rwa [show Nat.find ex = k + (Nat.find ex - k) by omega] at this
  · by_contra k0
    exact Nat.find_min ex (m := k) (by omega) ⟨s, x, y, u, d, ⟨fun l hl => H.base _ (by omega), fun l hl => H.next l (by omega), H.start⟩, hd, nd, h⟩

end ThreeChains
