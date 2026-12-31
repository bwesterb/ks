import AnyDeletion.Statement

/-!
# One leaf of every pair, chosen by its overlap with one direction (064 section 1, used in 064j sections 1 to 3)

If the centres of all the bases are at a right angle to one direction `p`, take in each base the leaf with the larger overlap with `p`: no two of them are at a right angle.
(The text uses this for `p` a ray of the system, and 056br for two centres.  For two centres `p` can be their common normal, so 056br is not needed.)
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure

namespace AnyDeletion

variable {V : Type} {x : V → E}

theorem overlap (hx : BowTies.IsRays x) {p : E} (p0 : p ≠ 0) {U : V → V → V → Prop} (hU : ∀ n y z, U n y z → Base (orthGraph x) n y z ∧ ⟪x n, p⟫_ℝ = 0) :
    ∃ M : Set V, (∀ n y z, U n y z → y ∈ M ∨ z ∈ M) ∧ (∀ a ∈ M, ∀ b ∈ M, ¬(orthGraph x).Adj a b) ∧ ∀ m ∈ M, ∃ n y z, U n y z ∧ (m = y ∨ m = z) := by
  classical
  have sq := OneCut.noSquare_orthGraph hx
  let r : V → V → Prop := WellOrderingRel
  let B : V → V → Prop := fun m m' => cosSq p (x m') < cosSq p (x m) ∨ cosSq p (x m') = cosSq p (x m) ∧ r m m'
  let Ok : V → V → V → Prop := fun n m m' => Base (orthGraph x) n m m' ∧ ⟪x n, p⟫_ℝ = 0 ∧ B m m'
  have half : ∀ {n m m'}, Ok n m m' → 1 / 2 ≤ cosSq p (x m) := fun {n m m'} ⟨hb, o, b⟩ => by
    have := base_sum p0 (hx.ne_zero n) (hx.ne_zero m) (hx.ne_zero m') hb.1.2 hb.2.1.2 hb.2.2.2
    have h0 := (cosSq_eq_zero p0 (hx.ne_zero n)).2 (by rw [real_inner_comm]; exact o)
    rcases b with b | ⟨b, -⟩ <;> linarith
  have nz : ∀ {n m m'}, Ok n m m' → ⟪p, x m⟫_ℝ ≠ 0 := fun {n m m'} h o => by
    have := half h
    rw [(cosSq_eq_zero p0 (hx.ne_zero _)).2 o] at this; norm_num at this
  have opp : ∀ {n m m' k l l'}, Ok n m m' → Ok k l l' → (orthGraph x).Adj m l → m' = l := fun {n m m' k l l'} h h' a => by
    have o := plane_of_half p0 (hx.ne_zero _) (hx.ne_zero _) a.2 (by linarith [half h, half h']) h.2.1 h.1.1.2 (nz h')
    have nl : n ≠ l := fun e => nz h' (by rw [← e, real_inner_comm]; exact h.2.1)
    by_contra ne
    exact sq m' m l n ne h.1.1.ne.symm h.1.2.2.symm a (⟨nl.symm, by rw [real_inner_comm]; exact o⟩) h.1.2.1
  refine ⟨{m | ∃ n m', (U n m m' ∨ U n m' m) ∧ Ok n m m'}, fun n y z h => ?_, ?_, ?_⟩
  · obtain ⟨hb, o⟩ := hU n y z h
    have hb' := Base.swap hb
    rcases lt_trichotomy (cosSq p (x y)) (cosSq p (x z)) with c | c | c
    · exact Or.inr ⟨n, y, Or.inr h, hb', o, Or.inl c⟩
    · rcases trichotomous_of r y z with d | d | d
      · exact Or.inl ⟨n, z, Or.inl h, hb, o, Or.inr ⟨c.symm, d⟩⟩
      · exact absurd d hb.2.2.ne
      · exact Or.inr ⟨n, y, Or.inr h, hb', o, Or.inr ⟨c, d⟩⟩
    · exact Or.inl ⟨n, z, Or.inl h, hb, o, Or.inl c⟩
  · rintro a ⟨n, a', -, h⟩ b ⟨k, b', -, h'⟩ e
    have e1 := opp h h' e
    have e2 := opp h' h e.symm
    subst e1; subst e2
    rcases h.2.2 with c | ⟨c, d⟩ <;> rcases h'.2.2 with c' | ⟨c', d'⟩
    · exact lt_asymm c c'
    · exact c.ne c'.symm
    · exact c'.ne c.symm
    · exact asymm_of r d d'
  · rintro m ⟨n, m', h | h, -⟩
    exacts [⟨n, m, m', h, Or.inl rfl⟩, ⟨n, m', m, h, Or.inr rfl⟩]

end AnyDeletion
