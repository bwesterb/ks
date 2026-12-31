import LastPattern.Profile
import LastPattern.Forms
import SixResidual.Patterns

/-!
# The eight bases away from the frame (056j, sections 3 and 4)

The base `{a, b, c}` is the frame.  `eight N`: the eight bases without a ray of it.  Each has a *kind* with respect to the coordinates
(`Named.kind`): interior, with an absent octant, or a side base with a label and a sign.  The numbers of side bases follow from `k(a)`,
`k(b)`, `C` (`Named.sides_count`); the octant argument of 056 section 3 gives all six kinds of side bases (`Named.all_kinds`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines
open SixResidual (HasKind InOct pos)
open TwelveInterior (Pl dot)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {a b c d e y : V}

local notation "𝔾" => orthGraph x

theorem word_inl : ∀ m, (word (.inl m)).card = 3 := by decide
theorem word_inr : ∀ i b, (word (.inr (i, b))).card = 2 ∧ plane (word (.inr (i, b))) = i := by decide

/-- Two interior rays at right angles to the same ray of the plane `i` have the same sign for `i`. -/
theorem same_sign {i : Fin 3} {p q : Fin 4} {h u v : TwelveInterior.Vec} (hh : Pl i h) (hu : InOct p u) (hv : InOct q v)
    (h1 : dot h u = 0) (h2 : dot h v = 0) : pos p i = pos q i := by
  have s := TwelveInterior.same_of_dot hh h1 h2
  obtain ⟨j', k', hj', hk', hjk', -, -⟩ := TwelveInterior.three i
  have o1 := SixResidual.oct_sign hu hj' hk' hjk'
  have o2 := SixResidual.oct_sign hv hj' hk' hjk'
  have s := s j' k' hj' hk'
  have e : (u j' * u k') * (v j' * v k') = (u j' * v k') ^ 2 := by linear_combination -(u j' * v k') * s
  have : 0 < (u j' * u k') * (v j' * v k') := by
    rw [e]; have := pow_pos (abs_pos.2 (mul_ne_zero (hu.ne j') (hv.ne k'))) 2; rwa [sq_abs] at this
  cases h1 : pos p i <;> cases h2 : pos q i <;> try rfl
  · nlinarith [o1.2 h1, o2.1 h2]
  · nlinarith [o1.1 h1, o2.2 h2]

theorem pos_inj : ∀ p q : Fin 4, (∀ i, pos p i = pos q i) → p = q := by decide

theorem other_octant : ∀ (i : Fin 3) (b : Bool) (m : Fin 4), ∃ C, C ≠ m ∧ (!pos C i) = b := by decide

/-- A ray has one octant. -/
theorem oct_unique {p q : Fin 4} {u : TwelveInterior.Vec} (hp : InOct p u) (hq : InOct q u) : p = q := by
  refine pos_inj p q fun i => ?_
  obtain ⟨j, k, hj, hk, hjk, -, -⟩ := TwelveInterior.three i
  have o1 := SixResidual.oct_sign hp hj hk hjk
  have o2 := SixResidual.oct_sign hq hj hk hjk
  cases h1 : pos p i <;> cases h2 : pos q i <;> try rfl
  · linarith [o1.2 h1, o2.1 h2]
  · linarith [o1.1 h1, o2.2 h2]

/-- `SixResidual.sg` as a whole number. -/
def sgz (q : Fin 4) (i : Fin 3) : ℤ := if q = i.succ then -1 else 1
theorem sg_eq (q i) : SixResidual.sg q i = sgz q i := by unfold SixResidual.sg sgz; split_ifs <;> simp
theorem sgz_mul : ∀ q d : Fin 4, (∀ i, sgz (q ^^^ d) i * sgz d i = sgz q i) ∨ ∀ i, sgz (q ^^^ d) i * sgz d i = -sgz q i := by decide

/-- The change of signs that moves the octant `0` to `d`. -/
theorem oct_flip (d : Fin 4) {q : Fin 4} {u : TwelveInterior.Vec} (h : InOct q u) : InOct (q ^^^ d) fun i => SixResidual.sg d i * u i := by
  obtain ⟨s, hs⟩ := h
  have : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ i, SixResidual.sg (q ^^^ d) i * SixResidual.sg d i = r * SixResidual.sg q i := by
    simp only [sg_eq]
    rcases sgz_mul q d with h | h
    · exact ⟨1, Or.inl rfl, fun i => by rw [one_mul]; exact_mod_cast h i⟩
    · exact ⟨-1, Or.inr rfl, fun i => by rw [neg_one_mul]; exact_mod_cast h i⟩
  obtain ⟨r, hr, h⟩ := this
  refine ⟨s * r, fun i => ?_⟩
  have e : s * r * (SixResidual.sg (q ^^^ d) i * (SixResidual.sg d i * u i)) = (r * r) * (s * (SixResidual.sg q i * u i)) := by
    rw [← mul_assoc (SixResidual.sg (q ^^^ d) i), h]; ring
  rw [e, show r * r = 1 by rcases hr with rfl | rfl <;> norm_num, one_mul]
  exact hs i

namespace Named

/-- The axes. -/
def ax (_ : Named x a b c d e y) : Fin 3 → V := ![a, b, c]

theorem ax_adj (N : Named x a b c d e y) (i j : Fin 3) (h : i ≠ j) : (𝔾).Adj (N.ax i) (N.ax j) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | exact N.ab
    | exact N.ac
    | exact N.bc
    | exact N.ab.symm
    | exact N.ac.symm
    | exact N.bc.symm

theorem mem_B (N : Named x a b c d e y) {v : V} : v ∈ ({a, b, c} : Finset V) ↔ ∃ i, v = N.ax i := by
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [ax]

/-- The unit vectors on the axes. -/
noncomputable def fr (N : Named x a b c d e y) (i : Fin 3) : E := ‖x (N.ax i)‖⁻¹ • x (N.ax i)

theorem fr_ne (N : Named x a b c d e y) (h : IsKS x) (i : Fin 3) : ‖x (N.ax i)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero _))

theorem fr_orth (N : Named x a b c d e y) (h : IsKS x) : Orthonormal ℝ N.fr := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold fr; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero _))]
  · simp only [fr, real_inner_smul_left, real_inner_smul_right, (N.ax_adj i j hij).2, mul_zero]

/-- The coordinates of a ray. -/
noncomputable def co (N : Named x a b c d e y) (v : V) : TwelveInterior.Vec := TwelveInterior.coords N.fr (x v)

theorem co_zero (N : Named x a b c d e y) (h : IsKS x) {i : Fin 3} {v : V} : N.co v i = 0 ↔ ⟪x (N.ax i), x v⟫_ℝ = 0 := by
  unfold co TwelveInterior.coords fr
  rw [real_inner_smul_left, mul_eq_zero]
  simp [h.ne_zero]

/-- Orthogonal in coordinates. -/
theorem co_dot (N : Named x a b c d e y) (h : IsKS x) (u v : V) : dot (N.co u) (N.co v) = ⟪x u, x v⟫_ℝ :=
  (TwelveInterior.inner_eq_dot (N.fr_orth h) _ _).symm

/-! ### The eight bases -/

/-- The bases without a ray of the frame. -/
noncomputable def eight (_ : Named x a b c d e y) : Finset (Finset V) := {t ∈ bases 𝔾 | a ∉ t ∧ b ∉ t ∧ c ∉ t}

theorem mem_eight (N : Named x a b c d e y) {t : Finset V} : t ∈ N.eight ↔ t ∈ bases 𝔾 ∧ a ∉ t ∧ b ∉ t ∧ c ∉ t := by simp [eight]

theorem eight_ax (N : Named x a b c d e y) {t : Finset V} (ht : t ∈ N.eight) (i : Fin 3) : N.ax i ∉ t := by
  obtain ⟨-, h⟩ := N.mem_eight.1 ht
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- The second base through `a`. -/
theorem wing (N : Named x a b c d e y) (hf : Flat 𝔾) : ∃ p q, ({a, p, q} : Finset V) ∈ bases 𝔾 ∧ ({a, p, q} : Finset V) ≠ {a, b, c} ∧
    ({a, p, q} : Finset V) ≠ {b, d, e} ∧ ¬IsShared 𝔾 p ∧ ¬IsShared 𝔾 q := by
  obtain ⟨W, hW, aW, hne⟩ : ∃ W ∈ bases 𝔾, a ∈ W ∧ W ≠ {a, b, c} := by
    obtain ⟨s, t, hs, ht, hst, as, at'⟩ := two_bases hf N.sa
    by_cases k : s = {a, b, c}
    · exact ⟨t, ht, at', fun h => hst (k.trans h.symm)⟩
    · exact ⟨s, hs, as, k⟩
  obtain ⟨p, q, ap, aq, pq, rfl⟩ := tri_mem (mem_bases.1 hW) aW
  have key : ∀ u ∈ ({a, p, q} : Finset V), u ≠ a → ¬IsShared 𝔾 u := fun u hu hua hs => by
    rcases (N.shared u).1 hs with rfl | rfl | rfl | rfl
    · exact hua rfl
    · rcases third hf N.B N.D hW (u := u) (by simp) (by simp) hu N.BD with h | h
      · exact hne h
      · exact N.ad _ hW aW (h ▸ by simp)
    · exact N.ad _ hW aW hu
    · exact (N.iso _ hW hu).1 aW
  exact ⟨p, q, hW, hne, fun h => N.ad _ hW aW (h ▸ by simp), key p (by simp) ap.ne', key q (by simp) aq.ne'⟩

section
variable (N : Named x a b c d e y) (hf : Flat (orthGraph x)) {p q : V} (hW : ({a, p, q} : Finset V) ∈ bases (orthGraph x))
  (hWB : ({a, p, q} : Finset V) ≠ {a, b, c})
include N hf hW hWB

/-- **The bases**: the three through the frame and the eight others. -/
theorem bases_cases (t : Finset V) (ht : t ∈ bases 𝔾) : t = {a, b, c} ∨ t = {a, p, q} ∨ t = {b, d, e} ∨ t ∈ N.eight := by
  by_cases h1 : a ∈ t
  · rcases third hf N.B hW ht (u := a) (by simp) (by simp) h1 hWB.symm with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  by_cases h2 : b ∈ t
  · rcases third hf N.B N.D ht (u := b) (by simp) (by simp) h2 N.BD with h | h
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  by_cases h3 : c ∈ t
  · exact Or.inl (base_eq' hf N.c_priv ht N.B h3 (by simp))
  · exact Or.inr (Or.inr (Or.inr (N.mem_eight.2 ⟨ht, h1, h2, h3⟩)))

theorem WD : ({a, p, q} : Finset V) ≠ {b, d, e} := fun h => N.ad _ hW (by simp) (h ▸ by simp)

theorem three_card : ({{a, b, c}, {a, p, q}, {b, d, e}} : Finset (Finset V)).card = 3 :=
  Finset.card_eq_three.2 ⟨_, _, _, hWB.symm, N.BD, WD N hf hW hWB, rfl⟩

theorem eight_card (h11 : (bases 𝔾).card = 11) : N.eight.card = 8 := by
  have h : bases 𝔾 = {{a, b, c}, {a, p, q}, {b, d, e}} ∪ N.eight := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht; have := N.bases_cases hf hW hWB t ht; tauto
    · rintro ((rfl | rfl | rfl) | h)
      exacts [N.B, hW, N.D, (N.mem_eight.1 h).1]
  rw [h, Finset.card_union_of_disjoint, N.three_card hf hW hWB] at h11
  · omega
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨-, k1, k2, k3⟩ := N.mem_eight.1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    exacts [k1 (by simp), k1 (by simp), k2 (by simp)]

/-- The bases of the eight with a neighbour of the axis `i`. -/
theorem sides_touched (i : Fin 3) : ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj (N.ax i) h} : Finset (Finset V)).card + 3 = (touched 𝔾 (N.ax i)).card := by
  have h : touched 𝔾 (N.ax i) = {t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj (N.ax i) h} ∪ {{a, b, c}, {a, p, q}, {b, d, e}} := by
    ext t
    simp only [touched, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨ht, h⟩; 
      rcases N.bases_cases hf hW hWB t ht with k | k | k | k
      exacts [Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr k)), Or.inl ⟨k, h⟩]
    · rintro (⟨h1, h2⟩ | rfl | rfl | rfl)
      · exact ⟨(N.mem_eight.1 h1).1, h2⟩
      · refine ⟨N.B, ?_⟩
        obtain ⟨j, hj⟩ : ∃ j, i ≠ j := ⟨i + 1, by revert i; decide⟩
        exact ⟨N.ax j, N.mem_B.2 ⟨j, rfl⟩, N.ax_adj i j hj⟩
      · refine ⟨hW, ?_⟩
        by_cases hi : i = 0
        · subst hi; exact ⟨p, by simp, (tri hW).1⟩
        · exact ⟨a, by simp, N.ax_adj i 0 hi⟩
      · refine ⟨N.D, ?_⟩
        by_cases hi : i = 1
        · subst hi; exact ⟨d, by simp, N.bd⟩
        · exact ⟨b, by simp, N.ax_adj i 1 hi⟩
  rw [h, Finset.card_union_of_disjoint, N.three_card hf hW hWB]
  refine Finset.disjoint_left.2 fun t h2 h1 => ?_
  obtain ⟨-, k1, k2, k3⟩ := N.mem_eight.1 (Finset.mem_filter.1 h2).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with rfl | rfl | rfl
  exacts [k1 (by simp), k1 (by simp), k2 (by simp)]

end

/-- **The numbers of side bases**: at most three for each label; `k(a) - 1`, `k(b) - 1`, `C`. -/
theorem sides_count (N : Named x a b c d e y) (S : Covered11 x) :
    (∀ i, ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj (N.ax i) h} : Finset (Finset V)).card ≤ 3) ∧
    ∑ i, ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj (N.ax i) h} : Finset (Finset V)).card + 2 = kk 𝔾 a + kk 𝔾 b + (mm 𝔾 c + qq 𝔾 c) := by
  obtain ⟨p, q, hW, hWB, -⟩ := N.wing S.flat
  have h := fun i => N.sides_touched S.flat hW hWB i
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [touched_flat S.flat S.square, numBases_eq S.flat] at h0 h1 h2
  have e0 : N.ax 0 = a := rfl
  have e1 : N.ax 1 = b := rfl
  have e2 : N.ax 2 = c := rfl
  rw [show IsShared 𝔾 (N.ax 0) = True by simp [e0, N.sa]] at h0
  rw [show IsShared 𝔾 (N.ax 1) = True by simp [e1, N.sb]] at h1
  rw [show IsShared 𝔾 (N.ax 2) = False by simp [e2, N.c_priv]] at h2
  simp only [ite_true, ite_false] at h0 h1 h2
  have k0 := S.rules.centre a N.sa
  have k1 := S.rules.centre b N.sb
  have k2 := S.rules.private_ c N.c_priv
  have z := N.zz_c S.flat
  have k3 : kk 𝔾 c = zz 𝔾 c + mm 𝔾 c + qq 𝔾 c := rfl
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  constructor
  · intro i
    fin_cases i
    · show ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj a h} : Finset (Finset V)).card ≤ 3; omega
    · show ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj b h} : Finset (Finset V)).card ≤ 3; omega
    · show ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj c h} : Finset (Finset V)).card ≤ 3; omega
  · rw [Fin.sum_univ_three, e0, e1, e2]; omega

/-! ### Kinds -/

/-- The eight bases are those that `SixResidual` calls the remaining ones. -/
theorem mem_residual_iff (N : Named x a b c d e y) (h : IsKS x) (t : Finset V) :
    t ∈ SixResidual.residual x (SixResidual.allBases x) N.fr ↔ t ∈ N.eight := by
  have e : SixResidual.allBases x = bases 𝔾 := by unfold SixResidual.allBases bases; congr
  rw [SixResidual.mem_residual, e, N.mem_eight]
  have on : ∀ v i, SixResidual.OnLine x (N.fr i) v ↔ v = N.ax i := fun v i => by
    constructor
    · rintro ⟨r, hr⟩
      by_contra hne
      exact h.not_parallel (N.ax i) v (Ne.symm hne) (r * ‖x (N.ax i)‖⁻¹) (by rw [hr, fr, smul_smul])
    · rintro rfl
      exact ⟨‖x (N.ax i)‖, by rw [fr, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero _)), one_smul]⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k => h2 a k 0 ((on _ _).2 rfl), fun k => h2 b k 1 ((on _ _).2 rfl), fun k => h2 c k 2 ((on _ _).2 rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun v hv i k => ?_⟩
    rw [on] at k; subst k
    exact N.eight_ax (N.mem_eight.2 ⟨h1, h2, h3, h4⟩) i hv

/-- **What the kind of a base says.**  `g 0, g 1, g 2` list the base. -/
structure Kind (N : Named x a b c d e y) (t : Finset V) (g : Fin 3 → V) (w : Fin 4 ⊕ (Fin 3 × Bool)) (el : Fin 4 → V) (nn : V) : Prop where
  mem : ∀ j, g j ∈ t
  kind : HasKind (fun j => N.co (g j)) w
  oct : ∀ q ∈ word w, el q ∈ t ∧ InOct q (N.co (el q))
  side : ∀ i b, w = .inr (i, b) → nn ∈ t ∧ (𝔾).Adj (N.ax i) nn ∧ Pl i (N.co nn)
  eq : t = (word w).image el ∪ if (word w).card = 2 then {nn} else ∅
  /-- the only right angles with the axes -/
  only : ∀ v ∈ t, ∀ i, (𝔾).Adj (N.ax i) v → v = nn ∧ ∃ b, w = .inr (i, b)

theorem kind (N : Named x a b c d e y) (h : IsKS x) {t : Finset V} (ht : t ∈ N.eight) : ∃ g w el nn, Kind N t g w el nn := by
  have hb := (N.mem_eight.1 ht).1
  obtain ⟨g, g1, g2, g3⟩ := SixResidual.exists_enum (mem_bases.1 hb).card_eq
  obtain ⟨w, hw⟩ := SixResidual.residual_kind (SixResidual.ks_system h).1 (N.fr_orth h) ((N.mem_residual_iff h t).2 ht) g1 g2
  have hel : ∃ el : Fin 4 → V, ∀ q ∈ word w, el q ∈ t ∧ InOct q (N.co (el q)) := by
    have : ∀ q, ∃ v, q ∈ word w → v ∈ t ∧ InOct q (N.co v) := fun q => by
      by_cases hq : q ∈ word w
      · rcases w with m | ⟨i, b⟩
        · obtain ⟨j, hj⟩ := hw.2 q (by simpa [word] using hq)
          exact ⟨g j, fun _ => ⟨g2 j, hj⟩⟩
        · obtain ⟨j, hj⟩ := hw.2.2 q (by simpa [word] using hq)
          exact ⟨g j, fun _ => ⟨g2 j, hj⟩⟩
      · exact ⟨a, fun k => absurd k hq⟩
    choose el hel using this
    exact ⟨el, hel⟩
  obtain ⟨el, hel⟩ := hel
  have inj : Set.InjOn el (word w) := fun q hq q' hq' he => oct_unique (hel q hq).2 (he ▸ (hel q' hq').2)
  have adj0 : ∀ v i, (𝔾).Adj (N.ax i) v → N.co v i = 0 := fun v i hv => (N.co_zero h).2 hv.2
  rcases w with m | ⟨i, b'⟩
  · have e : t = (word (.inl m)).image el := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv; exact (hel q hq).1
      · rw [Finset.card_image_of_injOn inj, word_inl, (mem_bases.1 hb).card_eq]
    refine ⟨g, _, el, a, g2, hw, hel, fun i b h => by simp at h, ?_, fun v hv i hi => ?_⟩
    · rw [ite_eq_right (by rw [word_inl]; norm_num), Finset.union_empty]; exact e
    · rw [e] at hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      exact absurd (adj0 _ i hi) ((hel q hq).2.ne i)
  · obtain ⟨ho, ⟨j, hj⟩, -⟩ := id hw
    have hj' : Pl i (N.co (g j)) := hj
    have hn : g j ∉ (word (.inr (i, b'))).image el := fun hv => by
      obtain ⟨q, hq, h'⟩ := Finset.mem_image.1 hv
      exact (hel q hq).2.ne i (by rw [h']; exact hj'.1)
    have e : t = (word (.inr (i, b'))).image el ∪ {g j} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · rcases Finset.mem_union.1 hv with hv | hv
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv; exact (hel q hq).1
        · rw [Finset.mem_singleton.1 hv]; exact g2 j
      · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hn), Finset.card_image_of_injOn inj, (word_inr i b').1,
          Finset.card_singleton, (mem_bases.1 hb).card_eq]
    refine ⟨g, _, el, g j, g2, hw, hel, fun i' b'' h' => ?_, ?_, fun v hv i' hi => ?_⟩
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨g2 j, ⟨fun k => N.eight_ax ht i (k ▸ g2 j), (N.co_zero h).1 hj'.1⟩, hj'⟩
    · rw [ite_eq_left (word_inr i b').1]; exact e
    · rw [e] at hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
        exact absurd (adj0 _ i' hi) ((hel q hq).2.ne i')
      · have hv := Finset.mem_singleton.1 hv
        refine ⟨hv, b', ?_⟩
        subst hv
        have : i' = i := by
          by_contra hne; exact hj'.2 i' hne (adj0 _ i' hi)
        rw [this]

/-- **The octant argument**: with at most one interior base all six kinds of side bases are present. -/
theorem all_kinds (N : Named x a b c d e y) (h : IsKS x) {κ : Fin 8 → Finset V} (hκ : ∀ t ∈ N.eight, ∃ k, κ k = t)
    {g : Fin 8 → Fin 3 → V} {w : Fin 8 → Fin 4 ⊕ (Fin 3 × Bool)} {el : Fin 8 → Fin 4 → V} {nn : Fin 8 → V}
    (hk : ∀ k, Kind N (κ k) (g k) (w k) (el k) (nn k))
    (hone : (Finset.univ.filter fun k => ∃ m, w k = .inl m).card ≤ 1) (i : Fin 3) (b' : Bool) : ∃ k, w k = .inr (i, b') := by
  have hns : ¬SixResidual.Selectable fun k j => N.co (g k j) := by
    refine SixResidual.not_selectable (SixResidual.ks_system h).1 (SixResidual.ks_system h).2 (N.fr_orth h) _ fun t ht hax => ?_
    have h0 := ((SixResidual.ks_system h).1 t ht).2.1
    obtain ⟨k, rfl⟩ := hκ t ((N.mem_residual_iff h t).1 (SixResidual.mem_residual.2
      ⟨ht, fun v hv i h' => hax v hv i (SixResidual.ax_of_onLine (N.fr_orth h) (h0 v hv) h')⟩))
    exact ⟨k, fun j => ⟨g k j, (hk k).mem j, 1, one_ne_zero, (one_smul _ _).symm⟩⟩
  have hb := SixResidual.blockers (fun k => (hk k).kind) hns
  -- an octant of the other sign that is absent in no interior base
  obtain ⟨m, hm⟩ : ∃ m, ∀ k m', w k = .inl m' → m' = m := by
    by_cases k : ∃ k m, w k = .inl m
    · obtain ⟨k, m, hkm⟩ := k
      refine ⟨m, fun k' m' h' => ?_⟩
      have : k' = k := Finset.card_le_one.1 hone k' (by simp [h']) k (by simp [hkm])
      subst this; rw [hkm] at h'; exact (Sum.inl.inj h').symm
    · exact ⟨0, fun k' m' h' => absurd ⟨k', m', h'⟩ k⟩
  obtain ⟨C, hC, hp⟩ : ∃ C, C ≠ m ∧ (!pos C i) = b' := other_octant i b' m
  rcases hb C i with ⟨k, hk'⟩ | ⟨k, hk'⟩
  · exact absurd (hm k C hk') hC
  · exact ⟨k, by rw [hk', hp]⟩

end Named

end LastPattern
