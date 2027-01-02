import ComponentsAtThree.Contacts
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A prime above three that moves `C` gives a labelling (081j, section 2)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable ConnectedUnits

namespace ComponentsAtThree

/-! ### The index of the rays of labels `A` and `B` -/

/-- A vector integral at 2 has an odd integral multiple. -/
theorem odd_multiple {u : Fin 3 → ℚ} (h : AtV 2 u) : ∃ (N : ℤ) (Y : Fin 3 → ℤ), N % 2 = 1 ∧ ∀ k, (Y k : ℚ) = N * u k := by
  have o : ∀ k, ((u k).den : ℤ) % 2 = 1 := fun k => by have : ¬2 ∣ (u k).den := h k; omega
  have e : ∀ k, (u k) * (u k).den = (u k).num := fun k => Rat.mul_den_eq_num _
  refine ⟨(u 0).den * (u 1).den * (u 2).den, ![(u 0).num * (u 1).den * (u 2).den, (u 1).num * (u 0).den * (u 2).den, (u 2).num * (u 0).den * (u 1).den], ?_, fun k => ?_⟩
  · have a := o 0; have b := o 1; have c := o 2
    rw [Int.mul_emod, Int.mul_emod _ ((u 1).den : ℤ), a, b, c]; rfl
  · fin_cases k <;> simp <;> [rw [← e 0]; rw [← e 1]; rw [← e 2]] <;> ring

/-- Of the coordinates of a vector of squared length 1 modulo 4 one is odd. -/
theorem one_odd : ∀ a b c : ZMod 4, a * a + b * b + c * c = 1 → (a * a = 1 ∧ b * b = 0 ∧ c * c = 0) ∨ (a * a = 0 ∧ b * b = 1 ∧ c * c = 0) ∨ (a * a = 0 ∧ b * b = 0 ∧ c * c = 1) := by decide

theorem odd_of_sq : ∀ k : ZMod 4, (k * k = 1 → k.val % 2 = 1) ∧ (k * k = 0 → k.val % 2 = 0) := by decide

theorem one_odd' {Y : Fin 3 → ℤ} (h : (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2) % 4 = 1) : ∃ i, Y i % 2 = 1 ∧ ∀ j, j ≠ i → Y j % 2 = 0 := by
  have s : ∀ k : ℤ, k * k % 4 = 1 ∧ k % 2 = 1 ∨ k * k % 4 = 0 ∧ k % 2 = 0 := fun k => by
    rcases Int.emod_two_eq_zero_or_one k with e | e
    · right; obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      exact ⟨by rw [hm, show 2 * m * (2 * m) = 4 * (m * m) by ring]; omega, e⟩
    · left; obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      exact ⟨by rw [hm, show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by ring]; omega, e⟩
  rcases s (Y 0) with a | a <;> rcases s (Y 1) with b | b <;> rcases s (Y 2) with c | c <;> try omega
  · exact ⟨0, a.2, fun j hj => by fin_cases j; exacts [absurd rfl hj, b.2, c.2]⟩
  · exact ⟨1, b.2, fun j hj => by fin_cases j; exacts [a.2, absurd rfl hj, c.2]⟩
  · exact ⟨2, c.2, fun j hj => by fin_cases j; exacts [a.2, b.2, absurd rfl hj]⟩

section
variable {V : Type} {x : V → E} {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y)
include R

/-- **The index** of an `A` or `B` ray: two of them at a right angle have different indices. -/
theorem exists_index : ∃ σ : V → Fin 3, ∀ u v, (L u = .A ∨ L u = .B) → (L v = .A ∨ L v = .B) → ⟪x u, x v⟫_ℝ = 0 → σ u ≠ σ v := by
  have ch : ∀ v, ∃ (i : Fin 3) (N : ℤ) (Y : Fin 3 → ℤ), (∀ k, (Y k : ℚ) = N * y v k) ∧ ((L v = .A ∨ L v = .B) → Y i % 2 = 1 ∧ ∀ j, j ≠ i → Y j % 2 = 0) := fun v => by
    obtain ⟨N, Y, hN, hY⟩ := odd_multiple (R.two v)
    by_cases l : L v = .A ∨ L v = .B
    · have e : Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2 = N * N * (val a (L v) : ℕ) := by
        have := R.len v; unfold dq at this
        have h : ((Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2 : ℤ) : ℚ) = ((N * N * (val a (L v) : ℕ) : ℤ) : ℚ) := by push_cast; rw [hY, hY, hY, ← this]; ring
        exact_mod_cast h
      have N4 : N * N % 4 = 1 := by
        obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 1 := ⟨N / 2, by omega⟩
        rw [hm, show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by ring]; omega
      have v4 : ((val a (L v) : ℕ) : ℤ) % 4 = 1 := by have := R.a5; rcases l with l | l <;> rw [l] <;> simp only [val] <;> omega
      obtain ⟨i, hi⟩ := one_odd' (Y := Y) (by rw [e, Int.mul_emod, N4, v4]; rfl)
      exact ⟨i, N, Y, hY, fun _ => hi⟩
    · exact ⟨0, N, Y, hY, fun h => (l h).elim⟩
  choose σ N Y hY h using ch
  refine ⟨σ, fun u v lu lv o e => ?_⟩
  have z : Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2 = 0 := by
    have d := (R.orth u v).2 o; unfold dq at d
    have : ((Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2 : ℤ) : ℚ) = 0 := by push_cast; rw [hY, hY, hY, hY, hY, hY]; linear_combination (N u * N v : ℚ) * d
    exact_mod_cast this
  obtain ⟨a1, a2⟩ := h u lu
  obtain ⟨b1, b2⟩ := h v lv
  rw [← e] at b1 b2
  have od : ∀ {m n : ℤ}, m % 2 = 1 → n % 2 = 1 → m * n % 2 = 1 := fun h k => by rw [Int.mul_emod, h, k]; rfl
  have ev : ∀ {m n : ℤ}, m % 2 = 0 → m * n % 2 = 0 := fun h => by rw [Int.mul_emod, h]; simp
  generalize σ u = i at a1 a2 b1 b2
  have k := od a1 b1
  fin_cases i
  · have := ev (n := Y v 1) (a2 1 (by decide)); have := ev (n := Y v 2) (a2 2 (by decide)); simp at *; omega
  · have := ev (n := Y v 0) (a2 0 (by decide)); have := ev (n := Y v 2) (a2 2 (by decide)); simp at *; omega
  · have := ev (n := Y v 0) (a2 0 (by decide)); have := ev (n := Y v 1) (a2 1 (by decide)); simp at *; omega

/-! ### The forest of `C` and `W` -/

/-- The graph of right angles between rays of the labels `C` and `W`. -/
def cwGraph (x : V → E) (L : V → Lab) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ⟪x u, x v⟫_ℝ = 0 ∧ cw L u = true ∧ cw L v = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit R in
/-- Joined in the graph of rays: joined in the graph of rays and frames. -/
theorem reach_frames {u v : V} (h : (cwGraph x L).Reachable u v) : (sideGraph (inFrame x) (cw L) true).Reachable (.inl u) (.inl v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | cons h _ ih =>
    obtain ⟨F, a, b⟩ := exists_frame (G := orthGraph x) ⟨h.1, h.2.1⟩
    exact ((adj_side h.2.2.1 a).reachable.trans (adj_side (mem := inFrame x) h.2.2.2 b).symm.reachable).trans ih

/-- **The graph is a forest** when a prime above three moves `C`. -/
theorem cw_acyclic (hx : IsRays x) (Ax : Axes x) {p : ℕ} (pp : p.Prime) (p3 : 3 < p) {P : ValuationSubring ℝ} (hP : Over p P) (hC : ∀ v y z, TurnAt x v y z → L v = .C → sqCos (x y) (x z) ∉ P) :
    (cwGraph x L).IsAcyclic := by
  have ac : (sideGraph (inFrame x) (cw L) true).IsAcyclic := acyclic_of (realSystem hx Ax).once fun p q F G c => (cw_path R hx Ax pp p3 hP hC c).1
  rw [isAcyclic_iff_forall_adj_isBridge] at ac ⊢
  intro u v uv r
  obtain ⟨F, hu, hv⟩ := exists_frame (G := orthGraph x) ⟨uv.1, uv.2.1⟩
  have br := ac (adj_side (mem := inFrame x) uv.2.2.1 hu)
  refine br ?_
  have mv : ((sideGraph (inFrame x) (cw L) true).deleteEdges {s(.inl u, .inr F)}).Adj (.inl v) (.inr F) := by
    rw [deleteEdges_adj]; refine ⟨adj_side uv.2.2.2 hv, fun h => uv.1 ?_⟩
    simpa using (Set.mem_singleton_iff.1 h).symm
  refine Reachable.trans ?_ mv.reachable
  obtain ⟨w⟩ := r
  have step : ∀ {b c}, ((cwGraph x L).deleteEdges {s(u, v)}).Adj b c → ((sideGraph (inFrame x) (cw L) true).deleteEdges {s(.inl u, .inr F)}).Reachable (.inl b) (.inl c) := fun {b c} h => by
    rw [deleteEdges_adj] at h
    obtain ⟨h, n⟩ := h
    obtain ⟨G, hb, hc⟩ := exists_frame (G := orthGraph x) ⟨h.1, h.2.1⟩
    have ok : ∀ {e f}, s(e, f) = s(b, c) → e ∈ G → f ∈ G → cw L e = true → cw L f = true → e ≠ f → ((sideGraph (inFrame x) (cw L) true).deleteEdges {s(.inl u, .inr F)}).Adj (.inl e) (.inr G) := fun {e f} ef he hf ce cf nef => by
      rw [deleteEdges_adj]; refine ⟨adj_side ce he, fun k => n ?_⟩
      have k : e = u ∧ G = F := by simpa using Set.mem_singleton_iff.1 k
      obtain ⟨rfl, rfl⟩ := k
      have : f = v := by_contra fun m => two_cw R hx he hf hv nef uv.1 m ce cf uv.2.2.2
      rw [← ef, this]; exact Set.mem_singleton _
    exact (ok rfl hb hc h.2.2.1 h.2.2.2 h.1).reachable.trans (ok Sym2.eq_swap hc hb h.2.2.2 h.2.2.1 h.1.symm).symm.reachable
  have : ∀ {b c} (w : ((cwGraph x L).deleteEdges {s(u, v)}).Walk b c), ((sideGraph (inFrame x) (cw L) true).deleteEdges {s(.inl u, .inr F)}).Reachable (.inl b) (.inl c) := fun w => by
    induction w with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (step h).trans ih
  exact this w

/-- **Section 2**: with `A` connected, no prime above three moves `C`. -/
theorem C_still (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v)
    {p : ℕ} (pp : p.Prime) (p3 : 3 < p) {P : ValuationSubring ℝ} (hP : Over p P) : ∀ v y z, TurnAt x v y z → L v = .C → sqCos (x y) (x z) ∈ P := by
  classical
  by_contra no
  push Not at no
  obtain ⟨v0, y0, z0, t0, l0, n0⟩ := no
  have hx := R.crit.1.isRays
  obtain ⟨Ax⟩ := exists_axes hx
  have hC : ∀ v y z, TurnAt x v y z → L v = .C → sqCos (x y) (x z) ∉ P := fun v u z t lv h => by
    have := (R.spread p pp (by omega) P hP v0 y0 z0 t0 (by rw [l0]; decide) n0 v u z t (lv.trans l0.symm) h).1
    rw [lv] at this; cases this
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  have lne : ∀ {u v : V} {l m : Lab}, L u = l → L v = m → l ≠ m → u ≠ v := fun h k n e => n (h.symm.trans ((congrArg L e).trans k))
  obtain ⟨σ, hσ⟩ := exists_index R
  have T := cw_acyclic R hx Ax pp p3 hP hC
  -- the edges between two `C` neighbours of a selected `A` ray are left out
  let S : Set (Sym2 V) := {e | ∃ u c c', e = s(c, c') ∧ L u = .A ∧ σ u = 0 ∧ L c = .C ∧ L c' = .C ∧ ⟪x u, x c⟫_ℝ = 0 ∧ ⟪x u, x c'⟫_ℝ = 0}
  let H := (cwGraph x L).deleteEdges S
  have HT : H ≤ cwGraph x L := deleteEdges_le _
  have acH : H.IsAcyclic := T.anti HT
  let κ := acH.coloringTwo
  let Z : V → Prop := fun c => L c = .C ∧ ∃ u, L u = .A ∧ σ u = 0 ∧ ⟪x u, x c⟫_ℝ = 0
  have uniq : ∀ z z', Z z → Z z' → H.Reachable z z' → z = z' := by
    rintro z z' ⟨lz, u, lu, su, uz⟩ ⟨lz', u', lu', su', uz'⟩ r
    by_contra n
    obtain ⟨-, G, g1, g2⟩ := frame_with hx uz
    obtain ⟨-, G', g1', g2'⟩ := frame_with hx uz'
    have cz := cw_iff.2 (Or.inl lz); have cz' := cw_iff.2 (Or.inl lz')
    have W : ∀ {w} {F : Frame (orthGraph x)} {u}, u ∈ F → L u = .A → w ∈ F → L w ≠ .W := fun {w F u} hu lu hw lw => by
      have := (R.types u w (adj hu hw (lne lu lw (by decide)))).1 lu; rw [lw] at this; rcases this with h | h | h <;> cases h
    by_cases e : G = G'
    · subst e
      have zz := adj g2 g2' n
      have uu : u = u' := by_contra fun m => R.aac u u' z (adj g1 g1' m) uz (adj g1' g2 (lne lu' lz (by decide))) lu lu' lz
      subst uu
      have b := (isAcyclic_iff_forall_adj_isBridge.1 T) (show (cwGraph x L).Adj z z' from ⟨n, zz, cz, cz'⟩)
      refine b (r.mono fun p q h => ?_)
      rw [deleteEdges_adj] at h ⊢
      exact ⟨h.1, fun k => h.2 (by rw [Set.mem_singleton_iff.1 k]; exact ⟨u, z, z', rfl, lu, su, lz, lz', uz, uz'⟩)⟩
    · have rc : (sideGraph (inFrame x) (cw L) true).Reachable (.inr G) (.inr G') :=
        (adj_side cz g2).symm.reachable.trans ((reach_frames (r.mono HT)).trans (adj_side (mem := inFrame x) cz' g2').reachable)
      have near := (contact_pair R hr h4 Ax lu lu' lz lz' g1 g2 g1' g2' e (con u u' lu lu') rc).2.2.2 p pp (by omega) P hP
      obtain ⟨_, v, c⟩ := chain_of rc e
      rcases (cw_path R hx Ax pp p3 hP hC c).2 with k | ⟨lv, k, -⟩
      · exact k near
      · exact W g1 lu k lv
  let β : V → Fin 2 := fun v => if h : ∃ z, Z z ∧ H.Reachable v z then κ h.choose else 0
  have βadj : ∀ {u v}, H.Adj u v → β u = β v := fun {u v} h => by
    by_cases e : ∃ z, Z z ∧ H.Reachable u z
    · have e' : ∃ z, Z z ∧ H.Reachable v z := e.imp fun z k => ⟨k.1, h.symm.reachable.trans k.2⟩
      change (if h : ∃ z, Z z ∧ H.Reachable u z then κ h.choose else 0) = if h : ∃ z, Z z ∧ H.Reachable v z then κ h.choose else 0
      rw [dif_pos e, dif_pos e', uniq _ _ e.choose_spec.1 e'.choose_spec.1 (e.choose_spec.2.symm.trans (h.reachable.trans e'.choose_spec.2))]
    · have e' : ¬∃ z, Z z ∧ H.Reachable v z := fun k => e (k.imp fun z k => ⟨k.1, h.reachable.trans k.2⟩)
      change (if h : ∃ z, Z z ∧ H.Reachable u z then κ h.choose else 0) = if h : ∃ z, Z z ∧ H.Reachable v z then κ h.choose else 0
      rw [dif_neg e, dif_neg e']
  have βZ : ∀ {z}, Z z → β z = κ z := fun {z} h => by
    have e : ∃ z', Z z' ∧ H.Reachable z z' := ⟨z, h, Reachable.refl _⟩
    change (if h : ∃ z', Z z' ∧ H.Reachable z z' then κ h.choose else 0) = _
    rw [dif_pos e, ← uniq _ _ h e.choose_spec.1 e.choose_spec.2]
  let f : V → Prop := fun v => cw L v = true ∧ κ v ≠ β v
  have two : ∀ p q r : Fin 2, p ≠ q → (p ≠ r ∧ ¬q ≠ r) ∨ (¬p ≠ r ∧ q ≠ r) := by decide
  have fH : ∀ {u v}, H.Adj u v → (f u ∧ ¬f v) ∨ (¬f u ∧ f v) := fun {u v} h => by
    have c := (HT h).2.2
    have k := two (κ u) (κ v) (β u) (κ.valid h)
    have b := βadj h
    rcases k with k | k
    · exact Or.inl ⟨⟨c.1, k.1⟩, fun m => k.2 (b ▸ m.2)⟩
    · exact Or.inr ⟨fun m => k.1 m.2, ⟨c.2, b ▸ k.2⟩⟩
  have fZ : ∀ {z}, Z z → ¬f z := fun h k => k.2 (βZ h).symm
  let g : V → Prop := fun v => ((L v = .A ∨ L v = .B) ∧ σ v = 0) ∨ f v
  have gC : ∀ {v}, L v = .C → (g v ↔ f v) := fun {v} l => ⟨fun h => h.resolve_left (by rw [l]; rintro ⟨h | h, -⟩ <;> cases h), Or.inr⟩
  have gW : ∀ {v}, L v = .W → (g v ↔ f v) := fun {v} l => ⟨fun h => h.resolve_left (by rw [l]; rintro ⟨h | h, -⟩ <;> cases h), Or.inr⟩
  have gD : ∀ {v}, L v = .D → ¬g v := fun {v} l h => by
    rcases h with ⟨h, -⟩ | h
    · rw [l] at h; rcases h with h | h <;> cases h
    · have := cw_iff.1 h.1; rw [l] at this; rcases this with h | h <;> cases h
  have gAB : ∀ {v}, (L v = .A ∨ L v = .B) → (g v ↔ σ v = 0) := fun {v} l => by
    refine ⟨fun h => h.elim And.right fun h => ?_, fun h => Or.inl ⟨l, h⟩⟩
    have := cw_iff.1 h.1; rcases l with l | l <;> rw [l] at this <;> rcases this with h | h <;> cases h
  -- edges of the forest: an edge that is left out has both ends zero
  have edge : ∀ {u v}, (cwGraph x L).Adj u v → H.Adj u v ∨ (Z u ∧ Z v ∧ ∃ q, L q = .A ∧ σ q = 0 ∧ ⟪x q, x u⟫_ℝ = 0 ∧ ⟪x q, x v⟫_ℝ = 0) := fun {u v} h => by
    by_cases k : s(u, v) ∈ S
    · right
      obtain ⟨w, c, c', e, lw, sw, lc, lc', h1, h2⟩ := k
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨⟨lc, w, lw, sw, h1⟩, ⟨lc', w, lw, sw, h2⟩, w, lw, sw, h1, h2⟩, ⟨⟨lc', w, lw, sw, h2⟩, ⟨lc, w, lw, sw, h1⟩, w, lw, sw, h2, h1⟩]
    · exact Or.inl ((deleteEdges_adj).2 ⟨h, k⟩)
  have AC : ∀ {u v}, L u = .A → L v = .C → ⟪x u, x v⟫_ℝ = 0 → ¬(g u ∧ g v) := fun {u v} lu lv h k =>
    fZ ⟨lv, u, lu, (gAB (Or.inl lu)).1 k.1, h⟩ ((gC lv).1 k.2)
  have pairs : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → ¬(g u ∧ g v) := by
    intro u v h k
    obtain ⟨t1, t2, t3, t4, t5⟩ := R.types u v h
    obtain ⟨t1', t2', t3', t4', t5'⟩ := R.types v u (sym h)
    have AB : (L u = .A ∨ L u = .B) → (L v = .A ∨ L v = .B) → False := fun a b => hσ u v a b h (((gAB a).1 k.1).trans ((gAB b).1 k.2).symm)
    have CW : cw L u = true → cw L v = true → (g u ↔ f u) → (g v ↔ f v) → False := fun a b c d => by
      have ku := c.1 k.1; have kv := d.1 k.2
      rcases edge (show (cwGraph x L).Adj u v from ⟨ne h, h, a, b⟩) with m | m
      · rcases fH m with m | m; exacts [m.2 kv, m.1 ku]
      · exact fZ m.1 ku
    cases lu : L u <;> cases lv : L v
    all_goals first
      | exact gD lu k.1
      | exact gD lv k.2
      | exact AC lu lv h k
      | exact AC lv lu (sym h) k.symm
      | (refine AB ?_ ?_ <;> first | exact Or.inl lu | exact Or.inl lv | exact Or.inr lu | exact Or.inr lv)
      | (refine CW (cw_iff.2 ?_) (cw_iff.2 ?_) (gC lu) (gC lv) <;> first | exact Or.inl lu | exact Or.inl lv | exact Or.inr lu | exact Or.inr lv)
      | (refine CW (cw_iff.2 ?_) (cw_iff.2 ?_) (gC lu) (gW lv) <;> first | exact Or.inl lu | exact Or.inl lv | exact Or.inr lu | exact Or.inr lv)
      | (refine CW (cw_iff.2 ?_) (cw_iff.2 ?_) (gW lu) (gC lv) <;> first | exact Or.inl lu | exact Or.inl lv | exact Or.inr lu | exact Or.inr lv)
      | (simp [lu, lv] at t1 t2 t3 t4 t5 t1' t2' t3' t4' t5')
  -- three different indices
  have three : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → i = 0 ∨ j = 0 ∨ k = 0 := by decide
  have allAB : ∀ {u v w}, (L u = .A ∨ L u = .B) → (L v = .A ∨ L v = .B) → (L w = .A ∨ L w = .B) → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → g u ∨ g v ∨ g w :=
    fun {u v w} a b c uv uw vw => by
      rw [gAB a, gAB b, gAB c]; exact three _ _ _ (hσ u v a b uv) (hσ u w a c uw) (hσ v w b c vw)
  have ACC : ∀ {u v w}, L u = .A → L v = .C → L w = .C → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → g u ∨ g v ∨ g w := fun {u v w} a b c uv uw vw => by
    rcases edge (show (cwGraph x L).Adj v w from ⟨ne vw, vw, cw_iff.2 (Or.inl b), cw_iff.2 (Or.inl c)⟩) with m | ⟨-, -, q, lq, sq, h1, h2⟩
    · right; rw [gC b, gC c]; rcases fH m with m | m; exacts [Or.inl m.1, Or.inr m.2]
    · left; rw [gAB (Or.inl a)]
      have uq : u = q := by_contra fun uq => OneCut.noSquare_orthGraph hx u v q w uq (ne vw) ⟨ne uv, uv⟩ ⟨(ne h1).symm, sym h1⟩ ⟨ne h2, h2⟩ ⟨(ne uw).symm, sym uw⟩
      rw [uq]; exact sq
  have CWD : ∀ {u v}, L u = .C → L v = .W → ⟪x u, x v⟫_ℝ = 0 → g u ∨ g v := fun {u v} a b h => by
    rcases edge (show (cwGraph x L).Adj u v from ⟨ne h, h, cw_iff.2 (Or.inl a), cw_iff.2 (Or.inr b)⟩) with m | ⟨-, ⟨m, -⟩, -⟩
    · rw [gC a, gW b]; rcases fH m with m | m; exacts [Or.inl m.1, Or.inr m.2]
    · rw [b] at m; cases m
  have bD : ∀ {u v w}, L u = .D → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → g v ∨ g w := fun {u v w} l uv uw vw => by
    rcases R.base_D uv uw vw l with ⟨h, h'⟩ | ⟨h, h'⟩; exacts [(CWD h' h (sym vw)).symm, CWD h h' vw]
  have bW : ∀ {u v w}, L u = .W → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → g u ∨ g v ∨ g w := fun {u v w} l uv uw vw => by
    rcases R.base_W uv uw vw l with ⟨h, h'⟩ | ⟨h, h'⟩; exacts [(CWD h l (sym uv)).elim (fun k => Or.inr (Or.inl k)) Or.inl, (CWD h' l (sym uw)).elim (fun k => Or.inr (Or.inr k)) Or.inl]
  refine no_labelling R.crit g pairs fun u v w uv uw vw => ?_
  have t1 := R.types u v uv; have t2 := R.types u w uw; have t3 := R.types v w vw
  have CCC : L u = .C → L v = .C → L w = .C → False := fun a b c => by
    obtain ⟨F, hu, hv, hw⟩ := frame_of_triangle (x := x) ⟨ne uv, uv⟩ ⟨ne uw, uw⟩ ⟨ne vw, vw⟩
    exact two_cw R hx hu hv hw (ne uv) (ne uw) (ne vw) (cw_iff.2 (Or.inl a)) (cw_iff.2 (Or.inl b)) (cw_iff.2 (Or.inl c))
  cases lu : L u <;> cases lv : L v <;> cases lw : L w
  all_goals first
    | exact (bW lu uv uw vw)
    | exact (bW lv (sym uv) vw uw).elim (fun k => Or.inr (Or.inl k)) fun k => k.elim Or.inl fun k => Or.inr (Or.inr k)
    | exact (bW lw (sym uw) (sym vw) uv).elim (fun k => Or.inr (Or.inr k)) fun k => k.elim Or.inl fun k => Or.inr (Or.inl k)
    | exact Or.inr (bD lu uv uw vw)
    | exact (bD lv (sym uv) vw uw).elim Or.inl fun k => Or.inr (Or.inr k)
    | exact (bD lw (sym uw) (sym vw) uv).elim Or.inl fun k => Or.inr (Or.inl k)
    | (refine allAB ?_ ?_ ?_ uv uw vw <;> first | exact Or.inl lu | exact Or.inl lv | exact Or.inr lu | exact Or.inr lv | exact Or.inl lw | exact Or.inr lw)
    | exact ACC lu lv lw uv uw vw
    | exact (ACC lv lu lw (sym uv) vw uw).elim (fun k => Or.inr (Or.inl k)) fun k => k.elim Or.inl fun k => Or.inr (Or.inr k)
    | exact (ACC lw lu lv (sym uw) (sym vw) uv).elim (fun k => Or.inr (Or.inr k)) fun k => k.elim Or.inl fun k => Or.inr (Or.inl k)
    | exact (CCC lu lv lw).elim
    | exact (R.aac u v w uv uw vw lu lv lw).elim
    | exact (R.aac u w v uw uv (sym vw) lu lw lv).elim
    | exact (R.aac v w u vw (sym uv) (sym uw) lv lw lu).elim
    | (simp [lu, lv, lw] at t1 t2 t3)

end
end ComponentsAtThree
