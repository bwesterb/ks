import StrongLinks.Criterion
import SevenAndThree.Main

/-!
# Seven bases with a table of contacts, and their colourings

READ THIS.  `five_more`: seven bases whose right angles are exactly those of a table, a palette of colourings that fits the table, and the certified inequality: some colouring of the palette extends to at
most five further bases.  `exactly_full`: the complete seven has exactly the right angles of its table.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree

namespace StrongLinks

variable {V : Type} {x : V → E}

/-- The rays that the colouring `s` selects. -/
def picked (e : Fin 7 → Fin 3 → V) (s : Fin 7 → Fin 3) : Set V := {v | ∃ j, v = e j (s j)}

theorem picked_eq (e : Fin 7 → Fin 3 → V) (s : Fin 7 → Fin 3) : (fun k : Fin 7 × Fin 3 => e k.1 k.2) '' chosen s = picked e s := by
  ext v; constructor
  · rintro ⟨⟨j, a⟩, h, rfl⟩; exact ⟨j, by rw [show a = s j from h]⟩
  · rintro ⟨j, rfl⟩; exact ⟨(j, s j), rfl, rfl⟩

/-- The palette fits the table: selected rays are not in contact. -/
def Fits (T : Table 7) (P : Palette) : Prop := ∀ c i j, i ≠ j → ¬(T i j = some (P c i) ∧ T j i = some (P c j))

theorem fits_full : Fits full fullPal := by unfold Fits; decide +kernel
theorem fits_missing : ∀ m, Fits (missing m) (missingPal m) := by unfold Fits; decide +kernel

theorem hit_check : ∀ i j k : Fin 7, (decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) && decide (full i j = full i k) && decide (full j i = full j k) && decide (full k i = full k j)) = false ∨
    ∀ c, (decide (full i j = some (fullPal c i)) || decide (full j i = some (fullPal c j)) || decide (full k i = some (fullPal c k))) = true := by decide +kernel

/-- Each transverse triple of the complete seven is hit. -/
theorem hit_full (i j k : Fin 7) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) (h4 : full i j = full i k) (h5 : full j i = full j k) (h6 : full k i = full k j) (c : Fin 24) :
    full i j = some (fullPal c i) ∨ full j i = some (fullPal c j) ∨ full k i = some (fullPal c k) := by
  have := (hit_check i j k).resolve_left (by simp [h1, h2, h3, h4, h5, h6]) c
  simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using this

theorem adj_of (hx : RealRays x) {v w : V} (h : ⟪x v, x w⟫_ℝ = 0) : (orthGraph x).Adj v w := ⟨fun k => hx.1 w (inner_self_eq_zero.1 (k ▸ h)), h⟩

theorem picked_independent (hx : RealRays x) {e : Fin 7 → Fin 3 → V} {T : Table 7} {P : Palette} (ex : Exactly x e T) (f : Fits T P) (c : Fin 24) : Independent (orthGraph x) (picked e (P c)) := by
  rintro v ⟨i, rfl⟩ w ⟨j, rfl⟩ a
  by_cases ij : i = j
  · subst ij; exact (orthGraph x).loopless.irrefl _ a
  · exact f c i j ij ((ex.contact i j ij _ _).1 a.2)

/-- The same bases as unit vectors. -/
theorem drawn (hx : RealRays x) {e : Fin 7 → Fin 3 → V} {T : Table 7} (ex : Exactly x e T) : Drawn (fun k : Fin 7 × Fin 3 => ‖x (e k.1 k.2)‖⁻¹ • x (e k.1 k.2)) T := by
  have n0 : ∀ v, ‖x v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.1 v))
  have z : ∀ v w, ⟪‖x v‖⁻¹ • x v, ‖x w‖⁻¹ • x w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := fun v w => by
    rw [real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right (n0 v), or_iff_right (n0 w)]
  refine ⟨fun k => Turns.nx_norm hx.1 _, fun k l kl r h => ?_, fun i a b ab => (z _ _).2 (ex.base i a b ab), fun i j a b h => ?_, fun i j ij a b => (z _ _).trans (ex.contact i j ij a b)⟩
  · have ne : e k.1 k.2 ≠ e l.1 l.2 := fun h => kl (Prod.ext (ex.disjoint _ _ _ _ h).1 (ex.disjoint _ _ _ _ h).2)
    refine hx.2 _ _ ne (‖x (e l.1 l.2)‖ * (r * ‖x (e k.1 k.2)‖⁻¹)) ?_
    have := congrArg (fun z => ‖x (e l.1 l.2)‖ • z) h
    simpa only [smul_inv_smul₀ (norm_ne_zero_iff.2 (hx.1 _)), smul_smul] using this
  · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Five more bases** for a table with a certified inequality. -/
theorem five_more (hx : RealRays x) {e : Fin 7 → Fin 3 → V} {T : Table 7} {P : Palette} (ex : Exactly x e T) (f : Fits T P) (cert : ∀ u, Drawn u T → Certified u (fun c => chosen (P c)) 0.711)
    {N : Finset (Finset V)} (hN : N.card ≤ 5) (bN : ∀ B ∈ N, (orthGraph x).IsNClique 3 B) : ∃ c S, picked e (P c) ⊆ S ∧ Independent (orthGraph x) S ∧ ∀ B ∈ N, ∃ v ∈ B, v ∈ S := by
  obtain ⟨c, S, h1, h2, h3⟩ := extend_five hx (fun k : Fin 7 × Fin 3 => e k.1 k.2) (P := fun c => chosen (P c)) (fun c => by rw [picked_eq]; exact picked_independent hx ex f c) (cert _ (drawn hx ex)) (by norm_num) hN bN
  exact ⟨c, S, by rw [picked_eq] at h1; exact h1, h2, h3⟩

/-- **The complete seven has exactly the right angles of its table.** -/
theorem exactly_full (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) (s : AsShown x e) : Exactly x e full := by
  obtain ⟨X, Y, Z, t, C, h⟩ := config_shown hx he s
  refine ⟨he.base, he.disjoint, fun i j ij a b => ?_⟩
  have := h.inner (num i a) (num j b)
  rw [rayOf_num, rayOf_num, edge_table] at this
  rw [this]; unfold full
  simp only [if_neg ij, if_neg (Ne.symm ij), Option.some.injEq]
  constructor
  · rintro (⟨k, -⟩ | ⟨-, rfl, rfl⟩)
    · exact absurd k ij
    · exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨ij, h1.symm, h2.symm⟩

/-- An extension of a colouring of the palette is a colouring of the seven bases and the transverse triples. -/
theorem colours_full (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (ex : Exactly x e full) {c : Fin 24} {S : Set V} (h1 : picked e (fullPal c) ⊆ S) (h2 : Independent (orthGraph x) S) {N : Finset (Finset V)}
    (h3 : ∀ B ∈ N, ∃ v ∈ B, v ∈ S) : Colours x e N S where
  independent := h2
  new := h3
  triangle := fun i j k a b d ab ad bd => by
    have inj : ∀ i a b, (orthGraph x).Adj (e i a) (e i b) → a ≠ b := fun i a b h k => h.1 (by rw [k])
    have t : ∀ {i j a b}, i ≠ j → (orthGraph x).Adj (e i a) (e j b) → full i j = some a ∧ full j i = some b := fun ij h => (ex.contact _ _ ij _ _).1 h.2
    have m : ∀ i a, a = fullPal c i → e i a ∈ S := fun i a h => h1 ⟨i, by rw [h]⟩
    have three : ∀ a b d s : Fin 3, a ≠ b → a ≠ d → b ≠ d → a = s ∨ b = s ∨ d = s := by decide
    by_cases ij : i = j
    · subst ij
      by_cases ik : i = k
      · subst ik
        exact (three a b d (fullPal c i) (inj _ _ _ ab) (inj _ _ _ ad) (inj _ _ _ bd)).imp (m _ _) (Or.imp (m _ _) (m _ _))
      · exact absurd (Option.some.inj ((t ik ad).1.symm.trans (t ik bd).1)) (inj _ _ _ ab)
    by_cases ik : i = k
    · subst ik; exact absurd (Option.some.inj ((t ij ab).1.symm.trans (t (Ne.symm ij) bd).2)) (inj _ _ _ ad)
    by_cases jk : j = k
    · subst jk; exact absurd (Option.some.inj ((t ij ab).2.symm.trans (t ij ad).2)) (inj _ _ _ bd)
    have q := hit_full i j k ij ik jk ((t ij ab).1.trans (t ik ad).1.symm) ((t ij ab).2.trans (t jk bd).1.symm) ((t ik ad).2.trans (t jk bd).2.symm) c
    rw [(t ij ab).1, (t ij ab).2, (t ik ad).2, Option.some.injEq, Option.some.injEq, Option.some.injEq] at q
    exact q.imp (m _ _) (Or.imp (m _ _) (m _ _))

end StrongLinks
