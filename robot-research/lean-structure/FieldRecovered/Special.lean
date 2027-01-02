import FieldRecovered.Kept

/-! # Section 2: one plane changes its sign; the four possible interiors -/

open TriangleRules OneFailure

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- `p` is a multiple of `q`: the same ray. -/
def Ray (p q : Fin 3 → ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ ∀ i, p i = r * q i

/-- The interiors in `S`. -/
def ints (S : Set V) (a : V → Fin 3 → ℝ) : Set V := {t | t ∈ S ∧ ∀ i, a t i ≠ 0}

/-- The ray (2) of the text: `(1, αβ, -β) - αβγ (1, α'β', -β')`. -/
def form (α α' β β' γ : ℝ) : Fin 3 → ℝ := ![1 - α * β * γ, α * β - α * β * γ * (α' * β'), -β + α * β * γ * β']

/-- **The exceptional form** of the theorem of 107k, in coordinates: two blockers `(0,1,α)`, `(0,1,α')` of the axis 0 with slopes of one sign, two blockers `(β,0,1)`, `(β',0,1)` of the axis 1 and two
blockers `(1,γ,0)`, `(1,γ',0)` of the axis 2 with slopes of opposite signs; the relations (1); every interior is one of four rays; there are two to four interiors. -/
structure Exceptional (S : Set V) (a : V → Fin 3 → ℝ) (α α' β β' γ γ' : ℝ) : Prop where
  pos : 0 < α ∧ α < α'
  neg : β * β' < 0 ∧ γ * γ' < 0
  prod : α * α' * (β * β') * (γ * γ') = 1
  rel : 1 + β * β' + α * α' * (β * β') = 0
  blk0 : ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ Ray (a s) ![0, 1, α] ∧ Ray (a s') ![0, 1, α'] ∧ ∀ r ∈ S, a r 0 = 0 → r = s ∨ r = s'
  blk1 : ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ Ray (a s) ![β, 0, 1] ∧ Ray (a s') ![β', 0, 1] ∧ ∀ r ∈ S, a r 1 = 0 → r = s ∨ r = s'
  blk2 : ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ Ray (a s) ![1, γ, 0] ∧ Ray (a s') ![1, γ', 0] ∧ ∀ r ∈ S, a r 2 = 0 → r = s ∨ r = s'
  four : ∀ t ∈ ints S a, ∃ x x' y, ((x = β ∧ x' = β') ∨ (x = β' ∧ x' = β)) ∧ (y = γ ∨ y = γ') ∧ Ray (a t) (form α α' x x' y)
  number : 2 ≤ (ints S a).ncard ∧ (ints S a).ncard ≤ 4

/-- The slopes of the two blockers of a plane have the same sign. -/
def SameSign (S : Set V) (a : V → Fin 3 → ℝ) (i j k : Fin 3) : Prop := ∀ s ∈ S, ∀ s' ∈ S, a s i = 0 → a s' i = 0 → 0 < (a s j * a s k) * (a s' j * a s' k)

/-- The six blockers by kind. -/
structure Six (S : Set V) (a : V → Fin 3 → ℝ) (u w : Fin 3 → ℝ) (s s' q q' p p' : V) : Prop where
  mem : s ∈ S ∧ s' ∈ S ∧ q ∈ S ∧ q' ∈ S ∧ p ∈ S ∧ p' ∈ S
  ne : s ≠ s' ∧ q ≠ q' ∧ p ≠ p'
  zero : a s 0 = 0 ∧ a s' 0 = 0 ∧ a q 1 = 0 ∧ a q' 1 = 0 ∧ a p 2 = 0 ∧ a p' 2 = 0
  e0 : a s 1 * u 1 + a s 2 * u 2 = 0 ∧ a s' 1 * w 1 + a s' 2 * w 2 = 0
  e1 : a q 2 * u 2 + a q 0 * u 0 = 0 ∧ a q' 2 * w 2 + a q' 0 * w 0 = 0
  e2 : a p 0 * u 0 + a p 1 * w 1 = 0 ∧ a p' 0 * w 0 + a p' 1 * u 1 = 0
  all : (∀ r ∈ S, a r 0 = 0 → r = s ∨ r = s') ∧ (∀ r ∈ S, a r 1 = 0 → r = q ∨ r = q') ∧ ∀ r ∈ S, a r 2 = 0 → r = p ∨ r = p'

theorem exists_six (T : Two G F S a b) {t : V} {u w : Fin 3 → ℝ} (m : Mv S a b (-1) t u w) (un : ∀ i, u i ≠ 0) (wn : ∀ i, w i ≠ 0) : ∃ s s' q q' p p', Six S a u w s s' q q' p p' := by
  obtain ⟨s, hs, s', hs', n0, z0, z0', su, sw, all0⟩ := exact T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (un 1) (wn 1) m.p0
  obtain ⟨q, hq, q', hq', n1, z1, z1', qu, qw, all1⟩ := exact T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) (un 2) (wn 2) m.p1
  obtain ⟨p, hp, p', hp', n2, z2, z2', pu, pw, all2⟩ := exact T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (un 0) (wn 0) (m.p2' rfl)
  exact ⟨s, s', q, q', p, p', ⟨hs, hs', hq, hq', hp, hp'⟩, ⟨n0, n1, n2⟩, ⟨z0, z0', z1, z1', z2, z2'⟩, ⟨su, sw⟩, ⟨qu, qw⟩, ⟨pu, pw⟩, ⟨all0, all1, all2⟩⟩

/-- With one plane changed every interior moves. -/
theorem Nor.moves {t : V} (N : Nor S a b (-1)) (T : Two G F S a b) (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) : Moves (fun i => a t i - b t i) fun i => a t i + b t i := by
  by_contra no
  obtain ⟨r, r2, h⟩ := not_moves no
  obtain ⟨p, hp, -, -, -, p0, -⟩ := T.pair 2
  have q := T.sq p hp t ht
  have k := N.k2 p hp p0
  have e0 := N.kept p hp 2 p0 0; have e1 := N.kept p hp 2 p0 1
  unfold dt at q
  rw [p0, (T.zero hp 2).2 p0, h 0, h 1, h 2] at q
  have : (a p 0 * a p 1) * (a t 0 * a t 1) = 0 := by
    linear_combination (-1 / 4) * q + (1 / 4) * ((b p 0 * a t 0 + b p 1 * a t 1) ^ 2) * r2 + (1 / 4) * (a t 0) ^ 2 * e0 + (1 / 4) * (a t 1) ^ 2 * e1 + (1 / 2) * (a t 0 * a t 1) * k
  exact mul_ne_zero (mul_ne_zero (T.side hp (by decide) p0) (T.side hp (by decide) p0)) (mul_ne_zero (int 0) (int 1)) this

/-- **Just one product is positive**: in one plane the two slopes have the same sign. -/
theorem some_same {t : V} (N : Nor S a b (-1)) (T : Two G F S a b) (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) : SameSign S a 0 1 2 ∨ SameSign S a 1 2 0 ∨ SameSign S a 2 0 1 := by
  obtain ⟨u, w, m, un, wn⟩ : ∃ u w, Mv S a b (-1) t u w ∧ (∀ i, u i ≠ 0) ∧ ∀ i, w i ≠ 0 := ⟨_, _, N.mv T ht, (N.mv T ht).ne T int (N.moves T ht int)⟩
  obtain ⟨s, s', q, q', p, p', X⟩ := exists_six T m un wn
  have pp := m.perp; unfold dt at pp
  obtain ⟨hs, hs', hq, hq', hp, hp'⟩ := X.mem
  obtain ⟨z0, z0', z1, z1', z2, z2'⟩ := X.zero
  -- products of slopes against the products `u i * w i`
  have pos : ∀ {y z y' z' : V} {i j k : Fin 3} {A B C D : ℝ}, (∀ r ∈ S, a r i = 0 → r = y ∨ r = y') → a y j ≠ 0 → a y k ≠ 0 → a y' j ≠ 0 → a y' k ≠ 0 → A ≠ 0 → D ≠ 0 → B ≠ 0 → C ≠ 0 →
      a y j * A + a y k * B = 0 → a y' j * C + a y' k * D = 0 → 0 < (A * C) * (B * D) → SameSign S a i j k := by
    intro y z y' z' i j k A B C D al n1 n2 n3 n4 hA hD hB hC h h' pos r hr r' hr' r0 r0'
    have sq : ∀ x, a x j ≠ 0 → a x k ≠ 0 → 0 < (a x j * a x k) * (a x j * a x k) := fun x h1 h2 => mul_self_pos.2 (mul_ne_zero h1 h2)
    have cr : 0 < (a y j * a y k) * (a y' j * a y' k) := by
      have e : (a y j * a y k) * (a y' j * a y' k) * ((A * C) * (B * D)) = (a y j * A) ^ 2 * (a y' j * C) ^ 2 := by
        have e1 : a y k * B = -(a y j * A) := by linarith
        have e2 : a y' k * D = -(a y' j * C) := by linarith
        linear_combination (a y j * A * (a y' j * C) * (a y' k * D)) * e1 - (a y j * A * (a y' j * C) * (a y j * A)) * e2
      have n : 0 < (a y j * A) ^ 2 * (a y' j * C) ^ 2 := by have := mul_ne_zero n1 hA; have := mul_ne_zero n3 hC; positivity
      rw [← e] at n
      exact pos_of_mul_pos_left n pos.le |> fun h => h
    rcases al r hr r0 with rfl | rfl <;> rcases al r' hr' r0' with rfl | rfl
    exacts [sq _ n1 n2, cr, by rw [mul_comm]; exact cr, sq _ n3 n4]
  have nz : ∀ i, u i * w i ≠ 0 := fun i => mul_ne_zero (un i) (wn i)
  have g : 0 < (u 1 * w 1) * (u 2 * w 2) ∨ 0 < (u 2 * w 2) * (u 0 * w 0) ∨ 0 < (u 0 * w 0) * (u 1 * w 1) := by
    by_contra k; push Not at k
    have h0 := lt_of_le_of_ne k.1 (mul_ne_zero (nz 1) (nz 2)); have h1 := lt_of_le_of_ne k.2.1 (mul_ne_zero (nz 2) (nz 0)); have h2 := lt_of_le_of_ne k.2.2 (mul_ne_zero (nz 0) (nz 1))
    have := mul_pos_of_neg_of_neg h0 h1
    have sq : 0 < (u 2 * w 2) ^ 2 := by have := nz 2; positivity
    have e : (u 1 * w 1 * (u 2 * w 2)) * (u 2 * w 2 * (u 0 * w 0)) = (u 0 * w 0 * (u 1 * w 1)) * (u 2 * w 2) ^ 2 := by ring
    rw [e] at this
    exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h2.le sq.le))
  rcases g with g | g | g
  · exact Or.inl (pos (z := s) (z' := s) X.all.1 (T.side hs (by decide) z0) (T.side hs (by decide) z0) (T.side hs' (by decide) z0') (T.side hs' (by decide) z0') (un 1) (wn 2) (un 2) (wn 1) X.e0.1 X.e0.2 g)
  · exact Or.inr (Or.inl (pos (z := s) (z' := s) X.all.2.1 (T.side hq (by decide) z1) (T.side hq (by decide) z1) (T.side hq' (by decide) z1') (T.side hq' (by decide) z1') (un 2) (wn 0) (un 0) (wn 2) X.e1.1 X.e1.2 g))
  · exact Or.inr (Or.inr (pos (z := s) (z' := s) X.all.2.2 (T.side hp (by decide) z2) (T.side hp (by decide) z2) (T.side hp' (by decide) z2') (T.side hp' (by decide) z2') (un 0) (un 1) (wn 1) (wn 0) X.e2.1 X.e2.2
      (by linarith [g])))

/-- **Sections 1 and 2**: the exceptional form, if the plane 0 is the one with slopes of one sign and these are positive. -/
theorem exceptional_of (N : Nor S a b (-1)) (T : Two G F S a b) (pos : ∀ s ∈ S, a s 0 = 0 → 0 < a s 1 * a s 2) (ex : (ints S a).Nonempty) : ∃ α α' β β' γ γ', Exceptional S a α α' β β' γ γ' := by
  -- two different blockers of each axis, by slope
  obtain ⟨t, ht, int⟩ := ex
  obtain ⟨u, w, m, un, wn⟩ : ∃ u w, Mv S a b (-1) t u w ∧ (∀ i, u i ≠ 0) ∧ ∀ i, w i ≠ 0 := ⟨_, _, N.mv T ht, (N.mv T ht).ne T int (N.moves T ht int)⟩
  obtain ⟨s, s', q, q', p, p', X⟩ := exists_six T m un wn
  -- choose the names so that `s` has the smaller slope
  have lt : a s 2 * a s' 1 * (a s 1 * a s' 1) ≠ a s' 2 * a s 1 * (a s 1 * a s' 1) := fun e => by
    have hs1 := T.side X.mem.1 (by decide : (0 : Fin 3) ≠ 1) X.zero.1; have hs1' := T.side X.mem.2.1 (by decide : (0 : Fin 3) ≠ 1) X.zero.2.1
    exact X.ne.1 (T.A.para (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) X.zero.1 X.zero.2.1 (by linear_combination -(mul_right_cancel₀ (mul_ne_zero hs1 hs1') e)))
  wlog l : a s 2 / a s 1 < a s' 2 / a s' 1 generalizing u w s s' q q' p p' with W
  · refine W w u m.swap wn un s' s q' q p' p ⟨⟨X.mem.2.1, X.mem.1, X.mem.2.2.2.1, X.mem.2.2.1, X.mem.2.2.2.2.2, X.mem.2.2.2.2.1⟩, ⟨X.ne.1.symm, X.ne.2.1.symm, X.ne.2.2.symm⟩,
      ⟨X.zero.2.1, X.zero.1, X.zero.2.2.2.1, X.zero.2.2.1, X.zero.2.2.2.2.2, X.zero.2.2.2.2.1⟩, ⟨X.e0.2, X.e0.1⟩, ⟨X.e1.2, X.e1.1⟩, ⟨X.e2.2, X.e2.1⟩,
      ⟨fun r hr h => (X.all.1 r hr h).symm, fun r hr h => (X.all.2.1 r hr h).symm, fun r hr h => (X.all.2.2 r hr h).symm⟩⟩ (fun e => lt (by linear_combination -e)) ?_
    refine lt_of_le_of_ne (not_lt.1 l) fun e => lt ?_
    have hs1 := T.side X.mem.1 (by decide : (0 : Fin 3) ≠ 1) X.zero.1; have hs1' := T.side X.mem.2.1 (by decide : (0 : Fin 3) ≠ 1) X.zero.2.1
    rw [div_eq_div_iff hs1' hs1] at e
    linear_combination -(a s 1 * a s' 1) * e
  clear lt
  obtain ⟨hs, hs', hq, hq', hp, hp'⟩ := X.mem
  obtain ⟨z0, z0', z1, z1', z2, z2'⟩ := X.zero
  have s1 := T.side hs (by decide : (0 : Fin 3) ≠ 1) z0; have s1' := T.side hs' (by decide : (0 : Fin 3) ≠ 1) z0'
  have q2 := T.side hq (by decide : (1 : Fin 3) ≠ 2) z1; have q2' := T.side hq' (by decide : (1 : Fin 3) ≠ 2) z1'
  have p0 := T.side hp (by decide : (2 : Fin 3) ≠ 0) z2; have p0' := T.side hp' (by decide : (2 : Fin 3) ≠ 0) z2'
  have p1 := T.side hp (by decide : (2 : Fin 3) ≠ 1) z2; have p1' := T.side hp' (by decide : (2 : Fin 3) ≠ 1) z2'
  generalize eα : a s 2 / a s 1 = α at l; generalize eα' : a s' 2 / a s' 1 = α' at l
  obtain ⟨β, eβ⟩ : ∃ β, β = a q 0 / a q 2 := ⟨_, rfl⟩
  obtain ⟨β', eβ'⟩ : ∃ β, β = a q' 0 / a q' 2 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ β, β = a p 1 / a p 0 := ⟨_, rfl⟩
  obtain ⟨γ', eγ'⟩ : ∃ β, β = a p' 1 / a p' 0 := ⟨_, rfl⟩
  have r0 : Ray (a s) ![0, 1, α] := ⟨a s 1, s1, fun i => by fin_cases i <;> simp [z0, ← eα] <;> field_simp⟩
  have r0' : Ray (a s') ![0, 1, α'] := ⟨a s' 1, s1', fun i => by fin_cases i <;> simp [z0', ← eα'] <;> field_simp⟩
  have r1 : Ray (a q) ![β, 0, 1] := ⟨a q 2, q2, fun i => by fin_cases i <;> simp [z1, eβ] <;> field_simp⟩
  have r1' : Ray (a q') ![β', 0, 1] := ⟨a q' 2, q2', fun i => by fin_cases i <;> simp [z1', eβ'] <;> field_simp⟩
  have r2 : Ray (a p) ![1, γ, 0] := ⟨a p 0, p0, fun i => by fin_cases i <;> simp [z2, eγ] <;> field_simp⟩
  have r2' : Ray (a p') ![1, γ', 0] := ⟨a p' 0, p0', fun i => by fin_cases i <;> simp [z2', eγ'] <;> field_simp⟩
  have α0 : 0 < α := by
    have := pos s hs z0
    have e : α = a s 1 * a s 2 / (a s 1) ^ 2 := by rw [← eα]; field_simp
    rw [e]; positivity
  -- the six equations in slopes
  have E0 : u 1 = -α * u 2 := by have := X.e0.1; rw [← eα]; field_simp; linear_combination this
  have E0' : w 1 = -α' * w 2 := by have := X.e0.2; rw [← eα']; field_simp; linear_combination this
  have E1 : u 2 = -β * u 0 := by have := X.e1.1; rw [eβ]; field_simp; linear_combination this
  have E1' : w 2 = -β' * w 0 := by have := X.e1.2; rw [eβ']; field_simp; linear_combination this
  have E2 : u 0 = -γ * w 1 := by have := X.e2.1; rw [eγ]; field_simp; linear_combination this
  have E2' : w 0 = -γ' * u 1 := by have := X.e2.2; rw [eγ']; field_simp; linear_combination this
  have pp := m.perp; unfold dt at pp
  have uw0 := mul_ne_zero (un 0) (wn 0)
  have rel : 1 + β * β' + α * α' * (β * β') = 0 := by
    refine (mul_eq_zero.1 (?_ : (u 0 * w 0) * (1 + β * β' + α * α' * (β * β')) = 0)).resolve_left uw0
    rw [E0, E0', E1, E1'] at pp; linear_combination pp
  have prod : α * α' * (β * β') * (γ * γ') = 1 := by
    refine mul_left_cancel₀ uw0 ?_
    have h1 : u 0 = -γ * (-α' * (-β' * w 0)) := by rw [← E1', ← E0']; exact E2
    have h2 : w 0 = -γ' * (-α * (-β * u 0)) := by rw [← E1, ← E0]; exact E2'
    calc u 0 * w 0 * (α * α' * (β * β') * (γ * γ')) = (-γ * (-α' * (-β' * w 0))) * (-γ' * (-α * (-β * u 0))) := by ring
      _ = u 0 * w 0 * 1 := by rw [← h1, ← h2, mul_one]
  have α0' := α0.trans l
  have αα := mul_pos α0 α0'
  have nβ : β * β' < 0 := by by_contra k; push Not at k; nlinarith [mul_nonneg αα.le k]
  have nγ : γ * γ' < 0 := by
    by_contra k; push Not at k
    have := mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg αα nβ).le k
    linarith
  -- every interior
  have four : ∀ t ∈ ints S a, ∃ x x' y, ((x = β ∧ x' = β') ∨ (x = β' ∧ x' = β)) ∧ (y = γ ∨ y = γ') ∧ Ray (a t) (form α α' x x' y) := by
    intro v ⟨hv, iv⟩
    obtain ⟨u', w', m', un', wn'⟩ : ∃ u w, Mv S a b (-1) v u w ∧ (∀ i, u i ≠ 0) ∧ ∀ i, w i ≠ 0 := ⟨_, _, N.mv T hv, (N.mv T hv).ne T iv (N.moves T hv iv)⟩
    obtain ⟨c, c', d, d', g, g', Y⟩ := exists_six T m' un' wn'
    -- the smaller slope goes with the first vector
    obtain ⟨u', w', d, d', g', un', sm, h0, h0', h1, h1', h2', hd, hd', dd, hg', dz, dz', gz'⟩ : ∃ (u' w' : Fin 3 → ℝ) (d d' g' : V), (∀ i, u' i ≠ 0) ∧ (∀ i, u' i + w' i = 2 * a v i) ∧
        a s 1 * u' 1 + a s 2 * u' 2 = 0 ∧ a s' 1 * w' 1 + a s' 2 * w' 2 = 0 ∧ a d 2 * u' 2 + a d 0 * u' 0 = 0 ∧ a d' 2 * w' 2 + a d' 0 * w' 0 = 0 ∧ a g' 0 * w' 0 + a g' 1 * u' 1 = 0 ∧
        d ∈ S ∧ d' ∈ S ∧ d ≠ d' ∧ g' ∈ S ∧ a d 1 = 0 ∧ a d' 1 = 0 ∧ a g' 2 = 0 := by
      rcases Y.all.1 s hs z0 with e | e
      · have e' : s' = c' := (Y.all.1 s' hs' z0').resolve_left fun k => X.ne.1 (e.trans k.symm)
        exact ⟨u', w', d, d', g', un', m'.sum, e ▸ Y.e0.1, e' ▸ Y.e0.2, Y.e1.1, Y.e1.2, Y.e2.2, Y.mem.2.2.1, Y.mem.2.2.2.1, Y.ne.2.1, Y.mem.2.2.2.2.2, Y.zero.2.2.1, Y.zero.2.2.2.1, Y.zero.2.2.2.2.2⟩
      · have e' : s' = c := (Y.all.1 s' hs' z0').resolve_right fun k => X.ne.1 (e.trans k.symm)
        exact ⟨w', u', d', d, g, wn', m'.swap.sum, e ▸ Y.e0.2, e' ▸ Y.e0.1, Y.e1.2, Y.e1.1, Y.e2.1, Y.mem.2.2.2.1, Y.mem.2.2.1, Y.ne.2.1.symm, Y.mem.2.2.2.2.1, Y.zero.2.2.2.1, Y.zero.2.2.1, Y.zero.2.2.2.2.1⟩
    have B : ∀ {d : V} {x : ℝ} {y : Fin 3 → ℝ}, (d = q ∧ x = β ∨ d = q' ∧ x = β') → a d 2 * y 2 + a d 0 * y 0 = 0 → y 2 = -x * y 0 := fun {d x y} h e => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [eβ]; field_simp; linear_combination e
      · rw [eβ']; field_simp; linear_combination e
    obtain ⟨x, x', hx, o1, o2⟩ : ∃ x x', ((x = β ∧ x' = β') ∨ (x = β' ∧ x' = β)) ∧ (d = q ∧ x = β ∨ d = q' ∧ x = β') ∧ (d' = q ∧ x' = β ∨ d' = q' ∧ x' = β') := by
      rcases X.all.2.1 d hd dz with e | e <;> rcases X.all.2.1 d' hd' dz' with e' | e'
      exacts [absurd (e.trans e'.symm) dd, ⟨β, β', Or.inl ⟨rfl, rfl⟩, Or.inl ⟨e, rfl⟩, Or.inr ⟨e', rfl⟩⟩, ⟨β', β, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨e, rfl⟩, Or.inl ⟨e', rfl⟩⟩, absurd (e.trans e'.symm) dd]
    obtain ⟨y, hy, e2⟩ : ∃ y, (y = γ ∨ y = γ') ∧ w' 0 = -y * u' 1 := by
      rcases X.all.2.2 g' hg' gz' with e | e
      · exact ⟨γ, Or.inl rfl, by rw [e] at h2'; rw [eγ]; field_simp; linear_combination h2'⟩
      · exact ⟨γ', Or.inr rfl, by rw [e] at h2'; rw [eγ']; field_simp; linear_combination h2'⟩
    have f0 : u' 1 = -α * u' 2 := by rw [← eα]; field_simp; linear_combination h0
    have f0' : w' 1 = -α' * w' 2 := by rw [← eα']; field_simp; linear_combination h0'
    have f1 := B o1 h1; have f1' := B o2 h1'
    refine ⟨x, x', y, hx, hy, u' 0 / 2, div_ne_zero (un' 0) two_ne_zero, fun i => ?_⟩
    have w0 : w' 0 = -(α * x * y) * u' 0 := by rw [e2, f0, f1]; ring
    have sm := sm i
    fin_cases i <;> simp only [form, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at sm ⊢
    · rw [w0] at sm; linear_combination (-1 / 2) * sm
    · rw [f0', f1', w0, f0, f1] at sm; linear_combination (-1 / 2) * sm
    · rw [f1', w0, f1] at sm; linear_combination (-1 / 2) * sm
  have same : ∀ {v v' : V} {c : Fin 3 → ℝ}, Ray (a v) c → Ray (a v') c → v = v' := fun {v v' c} ⟨r, hr, h⟩ ⟨r', _, h'⟩ => by
    by_contra n
    exact T.A.line v v' n (r' / r) fun i => by rw [h, h']; field_simp
  have up : ∃ A : Finset V, ints S a ⊆ A ∧ A.card ≤ 4 := by
    classical
    have pick : ∀ c : Fin 3 → ℝ, ∃ v : V, ∀ v' : V, Ray (a v') c → v' = v := fun c => by
      by_cases h : ∃ v, Ray (a v) c
      · obtain ⟨v, hv⟩ := h; exact ⟨v, fun v' h' => same h' hv⟩
      · exact ⟨t, fun v' h' => absurd ⟨v', h'⟩ h⟩
    choose P hP using pick
    refine ⟨{P (form α α' β β' γ), P (form α α' β β' γ'), P (form α α' β' β γ), P (form α α' β' β γ')}, fun v hv => ?_, Finset.card_le_four⟩
    obtain ⟨x, x', y, hx, hy, h⟩ := four v hv
    have := hP _ v h
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with rfl | rfl <;> simp [← this]
  obtain ⟨A, sub, cA⟩ := up
  have fin : (ints S a).Finite := A.finite_toSet.subset sub
  refine ⟨α, α', β, β', γ, γ', ⟨α0, l⟩, ⟨nβ, nγ⟩, prod, rel, ⟨s, hs, s', hs', X.ne.1, r0, r0', X.all.1⟩, ⟨q, hq, q', hq', X.ne.2.1, r1, r1', X.all.2.1⟩,
    ⟨p, hp, p', hp', X.ne.2.2, r2, r2', X.all.2.2⟩, four, ?_, (Set.ncard_le_ncard sub A.finite_toSet).trans (by rw [Set.ncard_coe_finset]; exact cA)⟩
  -- at least two interiors
  by_contra k
  have one : ∀ v ∈ S, (∀ i, a v i ≠ 0) → v = t := fun v hv iv => by
    by_contra n
    have : 1 < (ints S a).ncard := (Set.one_lt_ncard fin).2 ⟨v, ⟨hv, iv⟩, t, ⟨ht, int⟩, n⟩
    omega
  obtain ⟨v, hv, v0, h⟩ := one_interior T ht int one
  obtain ⟨v', hv', v0', h'⟩ := one_interior T.symm (t := t) ht (fun i k => int i ((T.zero ht i).1 k)) fun r hr ir => one r hr fun i k => ir i ((T.zero hr i).2 k)
  have g1 : 0 < a t 1 * a t 2 := (pos_iff_pos_of_mul_pos h).1 (pos v hv v0)
  have v0a := (T.zero hv' 0).1 v0'
  have g2 : 0 < b t 1 * b t 2 := (pos_iff_pos_of_mul_pos h').1 (by rw [N.k0 v' hv' v0a]; exact pos v' hv' v0a)
  have e1 := m.sum 1; have e2 := m.sum 2; have e3 := m.dif 1 2
  have sumpos : 0 < u 1 * u 2 + w 1 * w 2 := by
    have : 2 * (u 1 * u 2 + w 1 * w 2) = (2 * a t 1) * (2 * a t 2) + 4 * (b t 1 * b t 2) := by rw [← e1, ← e2, ← e3]; ring
    linarith
  rw [E0, E0'] at sumpos
  nlinarith [mul_nonneg α0.le (sq_nonneg (u 2)), mul_nonneg α0'.le (sq_nonneg (w 2))]

/-- Two placements with the plane 0 in which the slopes are positive, and with one plane changed. -/
structure Good (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a b : V → Fin 3 → ℝ) : Prop where
  two : Two G F S a b
  nor : Nor S a b (-1)
  pos : ∀ s ∈ S, a s 0 = 0 → 0 < a s 1 * a s 2

/-- After a cyclic exchange of the axes and a choice of their directions. -/
theorem exists_good (T : Two G F S a b) (K : Kept S a b) (mov : ¬Same S a b) (ex : (ints S a).Nonempty) :
    ∃ (c : Fin 3) (e : Fin 3 → ℝ) (b' : V → Fin 3 → ℝ), (∀ i, e i ^ 2 = 1) ∧ Good G (fun i => F (i + c)) S (fun v i => e i * a v (i + c)) b' := by
  -- with the plane 0
  have first : ∀ {F : Fin 3 → V} {a b : V → Fin 3 → ℝ}, Two G F S a b → Kept S a b → ¬Same S a b → (ints S a).Nonempty → SameSign S a 0 1 2 →
      ∃ (e : Fin 3 → ℝ) (b' : V → Fin 3 → ℝ), (∀ i, e i ^ 2 = 1) ∧ Good G F S (fun v i => e i * a v i) b' := by
    intro F a b T K mov ex ss
    obtain ⟨s, hs, -, -, -, s0, -⟩ := T.pair 0
    have n := mul_ne_zero (T.side hs (by decide : (0 : Fin 3) ≠ 1) s0) (T.side hs (by decide : (0 : Fin 3) ≠ 2) s0)
    let g : ℝ := if 0 < a s 1 * a s 2 then 1 else -1
    have g2 : g ^ 2 = 1 := by simp only [g]; split_ifs <;> norm_num
    have gp : 0 < g * (a s 1 * a s 2) := by
      simp only [g]; split_ifs with k
      · rw [one_mul]; exact k
      · have := lt_of_le_of_ne (not_lt.1 k) n; linarith
    have gn : g ≠ 0 := fun k => by rw [k] at g2; norm_num at g2
    let e : Fin 3 → ℝ := ![1, g, 1]
    have e2 : ∀ i, e i ^ 2 = 1 := fun i => by fin_cases i <;> simp [e, g2]
    have en : ∀ i, e i ≠ 0 := fun i k => by have := e2 i; rw [k] at this; norm_num at this
    have T' : Two G F S (fun v i => e i * a v i) b := (T.symm.flip e e2).symm
    have z : ∀ v i, e i * a v i = 0 ↔ a v i = 0 := fun v i => by rw [mul_eq_zero, or_iff_right (en i)]
    have K' : Kept S (fun v i => e i * a v i) b := fun v hv i h j => by rw [K v hv i ((z v i).1 h) j, mul_pow, e2, one_mul]
    have mov' : ¬Same S (fun v i => e i * a v i) b := fun ⟨d, d2, h⟩ => mov ⟨fun i => d i * e i, fun i => by rw [mul_pow, d2, e2]; norm_num, fun v hv => by
      obtain ⟨r, hr⟩ := h v hv; exact ⟨r, fun i => by rw [hr i]; ring⟩⟩
    obtain ⟨d, d2, r, hr, N⟩ := exists_nor T' K'
    have T'' := T'.flip d d2
    rcases hr with rfl | rfl
    · exact (not_one T'' N fun h => mov' (h.flip d2)).elim
    refine ⟨e, _, e2, T'', N, fun v hv v0 => ?_⟩
    have h := ss s hs v hv s0 ((z v 0).1 v0)
    show 0 < g * a v 1 * (1 * a v 2)
    have : 0 < (g * (a s 1 * a s 2)) * (g * (a v 1 * a v 2)) := by
      have e : (g * (a s 1 * a s 2)) * (g * (a v 1 * a v 2)) = a s 1 * a s 2 * (a v 1 * a v 2) := by linear_combination (a s 1 * a s 2 * (a v 1 * a v 2)) * g2
      rw [e]; exact h
    have := (pos_iff_pos_of_mul_pos this).1 gp
    linarith
  -- which plane
  obtain ⟨t, ht, int⟩ := ex
  obtain ⟨d, d2, r, hr, N⟩ := exists_nor T K
  have T' := T.flip d d2
  rcases hr with rfl | rfl
  · exact (not_one T' N fun h => mov (h.flip d2)).elim
  have sm : ∀ {F : Fin 3 → V} {a b : V → Fin 3 → ℝ}, ¬Same S a b → ¬Same S (fun v i => a v (i + 1)) fun v i => b v (i + 1) := fun {F a b} mov ⟨d, d2, h⟩ => mov ⟨fun i => d (i + 2), fun i => d2 _, fun v hv => by
    obtain ⟨r, hr⟩ := h v hv
    exact ⟨r, fun i => by have := hr (i + 2); simp only [(by decide : ∀ i : Fin 3, i + 2 + 1 = i)] at this; exact this⟩⟩
  have Kc : ∀ {a b : V → Fin 3 → ℝ}, Kept S a b → Kept S (fun v i => a v (i + 1)) fun v i => b v (i + 1) := fun K v hv i h j => K v hv (i + 1) h (j + 1)
  have ic : ∀ c : Fin 3, t ∈ ints S fun v i => a v (i + c) := fun c => ⟨ht, fun i => int _⟩
  rcases some_same N T' ht int with h | h | h
  · obtain ⟨e, b', e2, X⟩ := first T K mov ⟨t, ht, int⟩ h
    exact ⟨0, e, b', e2, by simpa using X⟩
  · obtain ⟨e, b', e2, X⟩ := first T.cyc (Kc K) (sm (F := F) mov) ⟨t, ic 1⟩ h
    exact ⟨1, e, b', e2, X⟩
  · obtain ⟨e, b', e2, X⟩ := first T.cyc.cyc (Kc (Kc K)) (sm (F := F) (sm (F := F) mov)) ⟨t, by have := ic 2; simpa [add_assoc] using this⟩ h
    exact ⟨2, e, b', e2, by simpa [add_assoc] using X⟩

/-- **The theorem of 107k if the squared coordinates of the blockers are kept.** -/
theorem kept_case (T : Two G F S a b) (K : Kept S a b) (mov : ¬Same S a b) (ex : (ints S a).Nonempty) :
    ∃ (c : Fin 3) (e : Fin 3 → ℝ), (∀ i, e i ^ 2 = 1) ∧ ∃ α α' β β' γ γ', Exceptional S (fun v i => e i * a v (i + c)) α α' β β' γ γ' := by
  obtain ⟨c, e, b', e2, X⟩ := exists_good T K mov ex
  exact ⟨c, e, e2, exceptional_of X.nor X.two X.pos (ex.imp fun t ht => ⟨ht.1, fun i k => ht.2 (i + c) ((mul_eq_zero.1 k).resolve_left fun k => by have := e2 i; rw [k] at this; norm_num at this)⟩)⟩

end FieldRecovered
