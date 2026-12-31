import TouchingIslands.Touch
import TouchingIslands.Triple

/-! # The local count at a direction, and which completions are islands that meet there -/

open scoped InnerProductSpace Topology
open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {F : Finset V} {P : Set E}

lemma used_finite (T : Finset (Finset V)) : (used T).Finite := by
  have : used T = ↑(T.biUnion id) := by ext v; simp [used]
  rw [this]; exact Finset.finite_toSet _

/-- The ties as a finite set. -/
noncomputable def tieSet (x : V → E) (T : Finset (Finset V)) (p : E) : Finset V :=
  ((used_finite T).subset (fun _ h => h.1 : ties x T p ⊆ used T)).toFinset

lemma mem_tieSet {p : E} {v : V} : v ∈ tieSet x T p ↔ v ∈ ties x T p := Set.Finite.mem_toFinset _

lemma coe_tieSet (p : E) : (↑(tieSet x T p) : Set V) = ties x T p := by ext v; exact mem_tieSet

section
variable (hU : RaySystem x T)
include hU

/-- No tie is orthogonal to a strict selection. -/
lemma sel_tie {p : E} (hp : ‖p‖ = 1) {v w : V} (hv : v ∈ sel x T p) (hw : w ∈ ties x T p) : v ≠ w ∧ ¬(orthGraph x).Adj v w := by
  have h1 := (hU.near hp v).1 hv.2
  refine ⟨by rintro rfl; linarith [hw.2], fun a => ?_⟩
  have := (orth_ties hp (hU.unit v) (hU.unit w) h1.le hw.2.ge (hU.adj a)).1
  linarith

/-- **Formula (1) at a unit vector `p`.** -/
theorem local_count {p : E} (hp : ‖p‖ = 1) :
    IsLeast {k | ∃ I ⊆ tieSet x T p, Indep (orthGraph x) ↑I ∧ k = (failing T (sel x T p ∪ ↑I)).card}
      (leastFailures (orthGraph x) T (sel x T p) (tieSet x T p)) ∧
    1 ≤ leastFailures (orthGraph x) T (sel x T p) (tieSet x T p) := by
  have l := count_least (G := orthGraph x) (T := T) (N := sel x T p) (K := tieSet x T p) (by rw [coe_tieSet]; exact ties_matched hU hp)
    (Islands.cliques hU.uncol) (fun v hv w hw => (sel_tie hU hp hv (mem_tieSet.1 hw)).2)
    (fun v hv hw => (sel_tie hU hp hv (mem_tieSet.1 hw)).1 rfl)
  refine ⟨l, ?_⟩
  obtain ⟨I, hI, hi, e⟩ := l.1
  rw [e]
  obtain ⟨t, ht, k⟩ := hU.sys.uncol (sel x T p ∪ ↑I) (by
    rintro v (hv | hv) w (hw | hw)
    · exact sel_indep p v hv w hw
    · exact (sel_tie hU hp hv (mem_tieSet.1 (hI hw))).2
    · exact fun a => (sel_tie hU hp hw (mem_tieSet.1 (hI hv))).2 a.symm
    · exact hi v hv w hw)
  exact Finset.card_pos.2 ⟨t, mem_failing.2 ⟨ht, k⟩⟩

/-- **The selection of an island at a point of its closure**: the strict selections, all ties without an orthogonal tie, and exactly one member
of every orthogonal pair of ties, one of largest multiplicity.  The number (1) is 1, so at most one pair contributes, and it contributes 1. -/
theorem at_border (h : IsIsland x T P S F) {p : E} (hp : p ∈ border P) :
    leastFailures (orthGraph x) T (sel x T p) (tieSet x T p) = 1 ∧ S = sel x T p ∪ (S ∩ ties x T p) ∧
    (∀ v ∈ ties x T p, (∀ w ∈ ties x T p, ¬(orthGraph x).Adj v w) → v ∈ S) ∧
    (∀ v ∈ ties x T p, ∀ w ∈ ties x T p, (orthGraph x).Adj v w →
      (v ∈ S ∧ w ∉ S ∧ mult T w ≤ mult T v) ∨ (w ∈ S ∧ v ∉ S ∧ mult T v ≤ mult T w)) ∧
    ∀ e ∈ pairs (orthGraph x) (tieSet x T p), cost T e ≤ 1 ∧
      (cost T e = 1 → ∀ f ∈ pairs (orthGraph x) (tieSet x T p), f ≠ e → cost T f = 0) := by
  have hS := (h.spec hU).1
  rw [h.border hU] at hp
  have e : S = sel x T p ∪ (S ∩ ties x T p) := by
    ext v
    constructor
    · intro hv
      rcases (hp.2 v hv).lt_or_eq with k | k
      · exact .inl ⟨hS.sub hv, (hU.near hp.1 v).2 k⟩
      · exact .inr ⟨hv, hS.sub hv, k.symm⟩
    · rintro (hv | hv)
      · by_contra hn
        obtain ⟨w, hw, a⟩ := hS.blocked hU.sys hv.1 hn
        have k := (hU.near hp.1 v).1 hv.2
        have := (orth_ties hp.1 (hU.unit v) (hU.unit w) k.le (hp.2 w hw) (hU.adj a)).1
        linarith
      · exact hv.1
  let I : Finset V := {v ∈ tieSet x T p | v ∈ S}
  have hI : (↑I : Set V) = S ∩ ties x T p := by
    ext v; simp only [I, Finset.coe_filter, mem_tieSet]; exact ⟨fun k => ⟨k.2, k.1⟩, fun k => ⟨k.2, k.1⟩⟩
  have one : (failing T (sel x T p ∪ ↑I)).card = 1 := by rw [hI, ← e, hS.one.fails]; simp
  have hi : Indep (orthGraph x) ↑I := fun v hv w hw => hS.one.indep v (by rw [hI] at hv; exact hv.1) w (by rw [hI] at hw; exact hw.1)
  obtain ⟨l1, l2⟩ := local_count hU (T := T) hp.1
  have l3 := l1.2 ⟨I, Finset.filter_subset _ _, hi, rfl⟩
  rw [one] at l3
  have l4 := le_antisymm l3 l2
  have lc := least_completion (G := orthGraph x) (T := T) (N := sel x T p) (K := tieSet x T p)
    (by rw [coe_tieSet]; exact ties_matched hU hp.1) (Islands.cliques hU.uncol) (fun v hv w hw => (sel_tie hU hp.1 hv (mem_tieSet.1 hw)).2)
    (fun v hv hw => (sel_tie hU hp.1 hv (mem_tieSet.1 hw)).1 rfl) (fun v hv => (mem_tieSet.1 hv).1) (Finset.filter_subset _ _) hi (one.trans l4.symm)
  have mI : ∀ v ∈ ties x T p, (v ∈ I ↔ v ∈ S) := fun v hv => by simp [I, mem_tieSet, hv]
  refine ⟨l4, e, fun v hv k => (mI v hv).1 (lc.1 v (mem_tieSet.2 hv) fun w hw => k w (mem_tieSet.1 hw)), fun v hv w hw a => ?_, fun e he => ?_⟩
  · have := lc.2 v (mem_tieSet.2 hv) w (mem_tieSet.2 hw) a
    rwa [mI v hv, mI w hw] at this
  · unfold leastFailures at l4
    have s1 := Finset.single_le_sum (f := cost T) (fun _ _ => Nat.zero_le _) he
    refine ⟨by omega, fun k f hf fe => ?_⟩
    have s2 := Finset.add_sum_erase _ (cost T) he
    have s3 := Finset.single_le_sum (f := cost T) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨fe, hf⟩)
    omega

/-- **Which completions are islands at `p`?**  A single failure `S` with `p` in its closed caps is the selection of an island with `p` in its
closure iff some tangent vector `h` at `p` points into the caps of all selected ties. -/
theorem incident_iff (hS : SingleFailure (orthGraph x) T S F) {p : E} (hp : p ∈ closedCaps x S) :
    (∃ P, IsIsland x T P S F ∧ p ∈ border P) ↔
      ∃ h : E, ⟪h, p⟫_ℝ = 0 ∧ ∀ v ∈ S ∩ ties x T p, 0 < ⟪h, ray x v⟫_ℝ * ⟪p, ray x v⟫_ℝ := by
  have pp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp.1]; norm_num
  constructor
  · rintro ⟨P, hP, -⟩
    obtain ⟨-, e, q', hq'⟩ := hP.spec hU
    rw [e] at hq'
    by_cases hne : S.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, inner_zero_left _, fun v hv => absurd hv.1 (hne ▸ Set.notMem_empty v)⟩
    obtain ⟨v0, hv0⟩ := hne
    have q0 : q' ≠ 0 := near_ne (hq' v0 hv0)
    have q1 := StarBases.norm_un q0
    have qo : StarBases.un q' ∈ openCaps x S := fun v hv => smul_near (inv_ne_zero (norm_ne_zero_iff.2 q0)) (hq' v hv)
    obtain ⟨s, hs, hs'⟩ := same_signs hU hS.one.indep hp q1 qo
    set q := StarBases.un q'
    refine ⟨s • (q - ⟪q, p⟫_ℝ • p), by rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, pp]; ring, fun v hv => ?_⟩
    have h1 := hs' v hv.1
    have h2 := (hU.near q1 v).1 (qo v hv.1)
    have h3 := hv.2.2
    have h4 : s * ⟪q, p⟫_ℝ ≤ 1 := by
      have := abs_real_inner_le_norm q p
      rw [q1, hp.1, one_mul, abs_le] at this
      rcases hs with rfl | rfl <;> linarith
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h5 : 1 / 2 < s * (⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 h1.le ?_
      rw [show (s * (⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ)) ^ 2 = s ^ 2 * ⟪p, ray x v⟫_ℝ ^ 2 * ⟪q, ray x v⟫_ℝ ^ 2 by ring, s2, h3]
      linarith
    have h6 : s * (⟪q, ray x v⟫_ℝ - ⟪q, p⟫_ℝ * ⟪p, ray x v⟫_ℝ) * ⟪p, ray x v⟫_ℝ =
        s * (⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ) - s * ⟪q, p⟫_ℝ * ⟪p, ray x v⟫_ℝ ^ 2 := by ring
    rw [h6, h3]; linarith
  · rintro ⟨h, hp0, hh⟩
    have near : ∀ v ∈ S, ∀ᶠ ε : ℝ in 𝓝[>] 0, StarBases.Near (p + ε • h) (x v) := by
      intro v hv
      rcases (hp.2 v hv).lt_or_eq with k | k
      · have o : IsOpen {q : E | StarBases.Near q (x v)} := isOpen_lt (by fun_prop) (by fun_prop)
        have c : ContinuousAt (fun ε : ℝ => p + ε • h) 0 := by fun_prop
        have m : {q : E | StarBases.Near q (x v)} ∈ 𝓝 (p + (0:ℝ) • h) := by
          rw [zero_smul, add_zero]; exact o.mem_nhds ((hU.near hp.1 v).2 k)
        exact (c.tendsto.eventually m).filter_mono nhdsWithin_le_nhds
      · have k1 := hh v ⟨hv, hS.sub hv, k.symm⟩
        have b : 0 < 4 * (⟪h, ray x v⟫_ℝ * ⟪p, ray x v⟫_ℝ) / (‖h‖ ^ 2 + 1) := by positivity
        filter_upwards [Ioo_mem_nhdsGT b] with ε hε
        have := StarBases.near_smul (p + ε • h) (x v) (inv_ne_zero (norm_ne_zero_iff.mpr (hU.rays.ne_zero v)))
        rw [← this]
        change ‖p + ε • h‖ ^ 2 * ‖ray x v‖ ^ 2 < 2 * ⟪p + ε • h, ray x v⟫_ℝ ^ 2
        rw [hU.unit, norm_add_sq_real, norm_smul, hp.1, inner_add_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm h p, hp0, mul_pow, Real.norm_eq_abs, sq_abs]
        have k2 := (lt_div_iff₀ (by positivity)).1 hε.2
        have k3 := mul_lt_mul_of_pos_left k2 hε.1
        have k4 : 0 ≤ ε ^ 2 * ⟪h, ray x v⟫_ℝ ^ 2 := by positivity
        have k5 : 0 < ε ^ 2 := pow_pos hε.1 2
        nlinarith
    have all : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ S, StarBases.Near (p + ε • h) (x v) :=
      (Set.Finite.eventually_all ((used_finite T).subset hS.sub)).2 near
    obtain ⟨ε, hε⟩ := all.exists
    have isl := isIsland_of hU hS ⟨_, hε⟩
    exact ⟨_, isl, by rw [isl.border hU]; exact hp⟩

/-- **The three-ray test for selections.** -/
theorem caps_meet_iff {D : Finset V} (h3 : 3 ≤ D.card) :
    (openCaps x ↑D).Nonempty ↔ ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → c ≠ a → TripleTest (ray x a) (ray x b) (ray x c) := by
  rw [← triple_test D (ray x) (fun v _ => hU.unit v) h3]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < D.card)
    have p0 := near_ne (hp v hv)
    exact ⟨StarBases.un p, StarBases.norm_un p0, fun w hw =>
      (hU.near (StarBases.norm_un p0) w).1 (smul_near (inv_ne_zero (norm_ne_zero_iff.2 p0)) (hp w hw))⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, fun v hv => (hU.near hp v).2 (h v hv)⟩

/-- One ray, or two that are not orthogonal: the caps always meet. -/
theorem caps_meet_two {v w : V} (h : ¬(orthGraph x).Adj v w) : (openCaps x {v, w}).Nonempty := by
  have key : ∀ s : ℝ, s ^ 2 = 1 → 0 < s * ⟪ray x v, ray x w⟫_ℝ → (openCaps x {v, w}).Nonempty := by
    intro s hs h0
    have vv : ⟪ray x v, ray x v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hU.unit]; norm_num
    have ww : ⟪ray x w, ray x w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hU.unit]; norm_num
    have n : ‖ray x v + s • ray x w‖ ^ 2 = 2 + 2 * (s * ⟪ray x v, ray x w⟫_ℝ) := by
      rw [norm_add_sq_real, norm_smul, hU.unit, hU.unit, real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs, hs]; ring
    have k : ∀ u : V, 1 / 2 * ‖ray x v + s • ray x w‖ ^ 2 < ⟪ray x v + s • ray x w, ray x u⟫_ℝ ^ 2 →
        StarBases.Near (ray x v + s • ray x w) (x u) := by
      intro u hu
      rw [← StarBases.near_smul _ (x u) (inv_ne_zero (norm_ne_zero_iff.mpr (hU.rays.ne_zero u)))]
      change ‖_‖ ^ 2 * ‖ray x u‖ ^ 2 < 2 * ⟪_, ray x u⟫_ℝ ^ 2
      rw [hU.unit]; linarith
    refine ⟨ray x v + s • ray x w, ?_⟩
    rintro u (rfl | rfl)
    · refine k _ ?_
      rw [n, inner_add_left, real_inner_smul_left, vv, real_inner_comm (ray x u) (ray x w)]
      nlinarith
    · refine k _ ?_
      rw [n, inner_add_left, real_inner_smul_left, ww]
      nlinarith
  rcases lt_trichotomy 0 ⟪ray x v, ray x w⟫_ℝ with c | c | c
  · exact key 1 (by norm_num) (by linarith)
  · by_cases e : v = w
    · subst e; rw [real_inner_self_eq_norm_sq, hU.unit] at c; norm_num at c
    · exact absurd ⟨e, (hU.orth v w).1 c.symm⟩ h
  · exact key (-1) (by norm_num) (by linarith)

end
end TouchingIslands
