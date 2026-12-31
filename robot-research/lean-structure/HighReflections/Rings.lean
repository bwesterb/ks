import HighMultiplicity.Joint
import HighReflections.Price

/-!
# Inequality (2) with only the odd cycles through ordinary rays (048e, section 1)

`ordRings T`: the sets of rays of the odd cycles all whose rays lie in exactly two bases.  An odd cycle of candidates through a high ray needs no
penalty: this ray has two candidate mates, and pays for both (`branching_ord`).  `two_rings`: at most eight ordinary rays carry at most two such sets.
The proofs of `charge_point'` to `joint_total'` follow `HighMultiplicity.Joint`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget HighMultiplicity
open TwoAverages (Cand measurable_cand mates)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex)
open SharedOnce (cands mem_cands Pr Al Bo shF prF mPr mAl mBo ind charge_private nonneg_out up basesOf mean_private sum_covered)

namespace HighReflections

section
variable {V : Type} {T : Finset (Finset V)}

lemma mem_ord {R : Finset V} : R ∈ ordRings T ↔ R ∈ OddCycles.oddRings T ∧ ∀ v ∈ R, mult T v = 2 := by
  unfold ordRings; exact Finset.mem_filter

lemma one_ne {k : ℕ} (h : 1 < k) : (1 : ZMod k) ≠ 0 := fun h' => by
  have := congrArg ZMod.val h'
  rw [ZMod.val_one'' h.ne', ZMod.val_zero] at this; omega

lemma two_ne {k : ℕ} (h : 1 < k) (o : Odd k) : (1 : ZMod k) + 1 ≠ 0 := by
  intro h'
  have h' : ((2 : ℕ) : ZMod k) = 0 := by push_cast; rw [← h']; norm_num
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  obtain ⟨m, hm⟩ := o; omega

lemma cycle_mult {k : ℕ} {B : ZMod k → Finset V} {v : ZMod k → V} (h : OddCycles.IsOddCycle T k B v) (i : ZMod k) : 2 ≤ mult T (v i) := by
  have n : B (i - 1) ≠ B i := h.bases_inj.ne fun e => one_ne h.one_lt (by simpa [sub_eq_self] using e)
  have r : v i ∈ B (i - 1) := by have := h.right (i - 1); rwa [sub_add_cancel] at this
  refine (Finset.card_pair n).symm.le.trans (Finset.card_le_card fun A hA => ?_)
  rcases Finset.mem_insert.1 hA with rfl | hA
  · exact mem_through.2 ⟨h.mem _, r⟩
  · rw [Finset.mem_singleton.1 hA]; exact mem_through.2 ⟨h.mem i, h.left i⟩

/-- **Section 1 of 048e**: only odd cycles of candidates through ordinary rays matter. -/
theorem branching_ord {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V) (hT : ∀ t ∈ T, G.IsClique t)
    (hL : Linear T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2)
    (hodd : ∀ k B v, OddCycles.IsOddCycle T k B v → (∀ i, v i ∈ C) → ∃ i, 3 ≤ mult T (v i)) (unc : GraphUncolourable G T) :
    2 ≤ ∑ v ∈ C with Covered T v, charges G T C v := by
  by_cases h : ∀ k B v, OddCycles.IsOddCycle T k B v → ∃ i, v i ∉ C
  · exact branching G T C hT hL hC h unc
  push Not at h
  obtain ⟨k, B, v, hB, hc⟩ := h
  obtain ⟨i, hi⟩ := hodd k B v hB hc
  have cov : v i ∈ C.filter (Covered T) := Finset.mem_filter.2 ⟨hc i, B i, hB.mem i, hB.left i⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => charges G T C v) (fun _ _ => Nat.zero_le _) cov)
  unfold charges
  rw [ite_eq_left hi]
  have n1 : v (i + 1) ≠ v i := hB.rays_inj.ne fun h => one_ne hB.one_lt (by simpa using h)
  have n2 : v (i - 1) ≠ v i := hB.rays_inj.ne fun h => one_ne hB.one_lt (by simpa [sub_eq_self] using h)
  have n3 : v (i - 1) ≠ v (i + 1) := hB.rays_inj.ne fun h => two_ne hB.one_lt hB.odd (by
    have := congrArg (fun a => a - i + 1) h; ring_nf at this ⊢; exact this.symm)
  have r : v i ∈ B (i - 1) := by have := hB.right (i - 1); rwa [sub_add_cancel] at this
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine (Finset.card_pair n3).symm.le.trans (Finset.card_le_card fun w hw => ?_)
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc _, n2, shared_iff.2 (cycle_mult hB _), B (i - 1), hB.mem _, r, hB.left _⟩
  · rw [Finset.mem_singleton.1 hw]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc _, n1, shared_iff.2 (cycle_mult hB _), B i, hB.mem _, hB.left _, hB.right _⟩

/-- What is used of a ring through ordinary rays. -/
lemma ord_facts {R : Finset V} (hR : R ∈ ordRings T) : Odd R.card ∧ (∀ v ∈ R, mult T v = 2) ∧ ∀ A ∈ T, Even (A ∩ R).card := by
  obtain ⟨hR, m2⟩ := mem_ord.1 hR
  obtain ⟨-, k, B, v, hB, e⟩ := Finset.mem_filter.1 hR
  have : NeZero k := ⟨by have := hB.one_lt; omega⟩
  have eR : R = Finset.univ.image v := by ext u; rw [e]; simp [eq_comm]
  have right' : ∀ i, v i ∈ B (i - 1) := fun i => by have := hB.right (i - 1); rwa [sub_add_cancel] at this
  have Bp : ∀ i, B (i - 1) ≠ B i := fun i => hB.bases_inj.ne fun h => one_ne hB.one_lt (by simpa [sub_eq_self] using h)
  have th : ∀ i, through T (v i) = {B (i - 1), B i} := fun i => (Finset.eq_of_subset_of_card_le (fun A hA => by
      rcases Finset.mem_insert.1 hA with rfl | hA
      · exact mem_through.2 ⟨hB.mem _, right' i⟩
      · rw [Finset.mem_singleton.1 hA]; exact mem_through.2 ⟨hB.mem i, hB.left i⟩)
    (by rw [Finset.card_pair (Bp i)]; exact (m2 _ ((e _).2 ⟨i, rfl⟩)).le)).symm
  refine ⟨?_, m2, fun A hA => ?_⟩
  · rw [eR, Finset.card_image_of_injective _ hB.rays_inj, Finset.card_univ, ZMod.card]; exact hB.odd
  by_cases h : ∃ i, v i ∈ A
  · have : ∃ j, A = B j := by
      obtain ⟨i, hi⟩ := h
      have := mem_through.2 ⟨hA, hi⟩
      rw [th, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> exact ⟨_, h⟩
    obtain ⟨j, rfl⟩ := this
    have n1 : v j ≠ v (j + 1) := hB.rays_inj.ne fun h => one_ne hB.one_lt (by simpa using h.symm)
    have : B j ∩ R = {v j, v (j + 1)} := by
      ext u; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, e]
      constructor
      · rintro ⟨h, i, rfl⟩
        have := mem_through.2 ⟨hB.mem j, h⟩
        rw [th, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · right; rw [hB.bases_inj h, sub_add_cancel]
        · left; rw [hB.bases_inj h]
      · rintro (rfl | rfl)
        · exact ⟨hB.left j, _, rfl⟩
        · exact ⟨hB.right j, _, rfl⟩
    rw [this, Finset.card_pair n1]; exact even_two
  · have : A ∩ R = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
      obtain ⟨i, rfl⟩ := (e u).1 h2
      exact h ⟨i, h1⟩
    rw [this]; exact ⟨0, rfl⟩

lemma card_symm (A B : Finset V) : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  rw [h, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun u h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1)]
  have a := Finset.card_sdiff_add_card_inter A B
  have b := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at b; omega

variable {G : SimpleGraph V} {x : V → E}

/-- **Girth five**: a set of ordinary rays that meets every base in an even number of rays is empty or has at least five. -/
lemma even_five (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {Z : Finset V} (ne : Z.Nonempty) (h2 : ∀ v ∈ Z, mult T v = 2)
    (ev : ∀ A ∈ T, Even (A ∩ Z).card) : 5 ≤ Z.card := by
  have mate : ∀ v ∈ Z, ∀ A ∈ through T v, ∃ w ∈ A, w ≠ v ∧ w ∈ Z := fun v hv A hA => by
    obtain ⟨AT, vA⟩ := mem_through.1 hA
    have m : v ∈ A ∩ Z := Finset.mem_inter.2 ⟨vA, hv⟩
    have p := Finset.card_pos.2 ⟨v, m⟩
    obtain ⟨n, hn⟩ := ev A AT
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < (A ∩ Z).card) v
    exact ⟨w, (Finset.mem_inter.1 hw).1, hwv, (Finset.mem_inter.1 hw).2⟩
  refine OddCycles.five (rays_of hx) (basesOf hx hT) ne fun v hv => ?_
  have e : OddCycles.linked T v = through T v := by
    refine Finset.Subset.antisymm (fun A hA => ?_) fun A hA => ?_
    · exact mem_through.2 ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩
    · obtain ⟨w, wA, wv, wZ⟩ := mate v hv A hA
      obtain ⟨B, hB, BA⟩ := Finset.exists_mem_ne (show 1 < (through T w).card by have := h2 w wZ; unfold mult at this; omega) A
      exact Finset.mem_filter.2 ⟨(mem_through.1 hA).1, (mem_through.1 hA).2, w, wA, wv, B, (mem_through.1 hB).1, BA, (mem_through.1 hB).2⟩
  rw [e]
  exact ⟨h2 v hv, mate v hv⟩

/-- **At most two odd rings** through at most eight ordinary rays. -/
theorem two_rings (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {S : Finset V} (hS : ∀ v, mult T v = 2 → v ∈ S) (h8 : S.card ≤ 8) :
    (ordRings T).card ≤ 2 := by
  by_contra hc
  obtain ⟨R₁, h1, R₂, h2, R₃, h3, n12, n13, n23⟩ := Finset.two_lt_card.1 (not_le.1 hc)
  have far : ∀ {R R' : Finset V}, R ∈ ordRings T → R' ∈ ordRings T → R ≠ R' → 6 ≤ (symmDiff R R').card := by
    intro R R' h h' n
    obtain ⟨o, m, e⟩ := ord_facts h
    obtain ⟨o', m', e'⟩ := ord_facts h'
    have c := card_symm R R'
    have := even_five hx hT (Z := symmDiff R R') (Finset.nonempty_iff_ne_empty.2 fun h => n (symmDiff_eq_bot.1 h))
      (fun v hv => by
        rcases Finset.mem_symmDiff.1 hv with h | h
        exacts [m v h.1, m' v h.1])
      fun A hA => by
        have a := card_symm (A ∩ R) (A ∩ R')
        have q : A ∩ symmDiff R R' = symmDiff (A ∩ R) (A ∩ R') := by
          ext u; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
        rw [q]
        obtain ⟨p, hp⟩ := e A hA
        obtain ⟨p', hp'⟩ := e' A hA
        exact ⟨p + p' - (A ∩ R ∩ (A ∩ R')).card, by omega⟩
    obtain ⟨p, hp⟩ := o
    obtain ⟨p', hp'⟩ := o'
    omega
  have sub : ∀ {R : Finset V}, R ∈ ordRings T → R ⊆ S := fun h v hv => hS v ((ord_facts h).2.1 v hv)
  have cnt : ∀ {R R' : Finset V}, R ⊆ S → R' ⊆ S → (symmDiff R R').card = ∑ v ∈ S, if v ∈ symmDiff R R' then 1 else 0 := by
    intro R R' h h'
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    congr 1; ext v
    rw [Finset.mem_filter]
    refine ⟨fun hv => ⟨?_, hv⟩, fun h => h.2⟩
    rcases Finset.mem_symmDiff.1 hv with g | g
    exacts [h g.1, h' g.1]
  have a := far h1 h2 n12
  have b := far h1 h3 n13
  have c := far h2 h3 n23
  rw [cnt (sub h1) (sub h2)] at a
  rw [cnt (sub h1) (sub h3)] at b
  rw [cnt (sub h2) (sub h3)] at c
  have t : ∑ v ∈ S, ((if v ∈ symmDiff R₁ R₂ then 1 else 0) + ((if v ∈ symmDiff R₁ R₃ then 1 else 0) + (if v ∈ symmDiff R₂ R₃ then 1 else 0))) ≤ S.card • 2 := by
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    simp only [Finset.mem_symmDiff]
    by_cases h1 : v ∈ R₁ <;> by_cases h2 : v ∈ R₂ <;> by_cases h3 : v ∈ R₃ <;> simp [h1, h2, h3]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, smul_eq_mul] at t
  omega

/-- **No odd ring** with at most two bases with more than one shared ray. -/
theorem no_rings (hT : ∀ t ∈ T, G.IsNClique 3 t) (h : bases T 2 + bases T 3 ≤ 2) : (ordRings T).card = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun R hR => ?_)
  obtain ⟨-, k, B, v, hB, -⟩ := Finset.mem_filter.1 (mem_ord.1 hR).1
  have : NeZero k := ⟨by have := hB.one_lt; omega⟩
  have sub : Finset.univ.image B ⊆ big T 2 := fun A hA => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
    have n1 : v i ≠ v (i + 1) := hB.rays_inj.ne fun h => one_ne hB.one_lt (by simpa using h.symm)
    refine Finset.mem_filter.2 ⟨hB.mem i, (Finset.card_pair n1).symm.le.trans (Finset.card_le_card fun u hu => ?_)⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mem_filter.2 ⟨hB.left i, shared_iff.2 (cycle_mult hB i)⟩
    · rw [Finset.mem_singleton.1 hu]; exact Finset.mem_filter.2 ⟨hB.right i, shared_iff.2 (cycle_mult hB _)⟩
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hB.bases_inj, Finset.card_univ, ZMod.card, card_big_two hT] at this
  have := hB.one_lt
  obtain ⟨m, hm⟩ := hB.odd
  omega

end

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

/-- The charges at one direction. -/
lemma charge_point' (unc : GraphUncolourable G T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    0 ≤ ∑ v with Shared T v, shG G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p ∧
    ((∀ R ∈ ordRings T, p ∉ OddCycles.keep x R) →
      2 ≤ ∑ v with Shared T v, shG G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p) := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have hC : ∀ t ∈ T, (t ∩ cands x p).card = 1 ∨ (t ∩ cands x p).card = 2 := by
    intro A hA
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < A.card by rw [(hT A hA).card_eq]; norm_num)
    obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hr hB hA hv
    have s := SharedWinner.norm_sq' fr p
    have hb : b ∈ A := by rw [eA]; simp
    have hc : c ∈ A := by rw [eA]; simp
    have t1 := hp ⟨v, mem hA hv⟩ ⟨b, mem hA hb⟩ ((hB A hA).isClique hv hb bv.symm)
    have le : (A ∩ cands x p).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (hT A hA).card_eq.le
    have ne0 : (A ∩ cands x p).card ≠ 0 := by
      intro h
      have h := Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h)
      have g : ∀ z ∈ A, 3 * ⟪p, nx x z⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 := fun z hz => not_lt.1 fun k => h z (Finset.mem_inter.2 ⟨hz, mem_cands.2 k⟩)
      have h1 := g v hv; have h2 := g b hb; have h3 := g c hc
      exact t1 (by linarith)
    have ne3 : (A ∩ cands x p).card ≠ 3 := by
      intro h
      have e := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : A ∩ cands x p ⊆ A) (by rw [h, (hT A hA).card_eq])
      have g : ∀ z ∈ A, ‖p‖ ^ 2 < 3 * ⟪p, nx x z⟫_ℝ ^ 2 := fun z hz => mem_cands.1 (Finset.mem_inter.1 (e ▸ hz)).2
      have h1 := g v hv; have h2 := g b hb; have h3 := g c hc
      linarith
    omega
  have le : ((∑ v ∈ cands x p with Covered T v, charges G T (cands x p) v : ℕ) : ℝ) ≤
      ∑ v with Shared T v, shG G T x v p + ∑ v with Covered T v ∧ ¬Shared T v, prF G T x v p := by
    have h := sum_covered (T := T) fun v => if v ∈ cands x p then (charges G T (cands x p) v : ℝ) else 0
    rw [← Finset.sum_filter, Finset.filter_filter] at h
    have e : ((∑ v ∈ cands x p with Covered T v, charges G T (cands x p) v : ℕ) : ℝ) =
        ∑ v with Covered T v ∧ v ∈ cands x p, (charges G T (cands x p) v : ℝ) := by
      push_cast
      exact Finset.sum_congr (by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto) fun _ _ => rfl
    rw [e, h]
    refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv => ?_)
    · split_ifs with c
      · exact charges_shared c (Finset.mem_filter.1 hv).2
      · exact shG_out c
    · split_ifs with c
      · exact charges_private c (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2
      · exact (nonneg_out c).2
  refine ⟨(Nat.cast_nonneg _).trans le, fun out => le_trans ?_ le⟩
  have := branching_ord G T (cands x p) (fun t ht => (hT t ht).isClique) (linear_of_embedding hx hT) hC (fun k B v hB hc => by
    by_contra no
    push Not at no
    have : NeZero k := ⟨by have := hB.one_lt; omega⟩
    have s : Finset.univ.image v ∈ OddCycles.oddRings T :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun u hu => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        exact mem (hB.mem i) (hB.left i), k, B, v, hB, fun u => by simp [eq_comm]⟩
    refine out (Finset.univ.image v) (mem_ord.2 ⟨s, fun u hu => ?_⟩) fun u hu => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      have := cycle_mult hB i; have := no i; omega
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact mem_cands.1 (hc i)) unc
  exact_mod_cast this

/-- The mean of the second experiment. -/
theorem second' (unc : GraphUncolourable G T) :
    2 - 2 * 0.014509 * (ordRings T).card ≤
      ∑ v with Shared T v, ∫ p, shG G T x v p ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 := fun v (hv : v ∈ Finset.univ.filter (Shared T)) => (mean_shG hx hT hL (Finset.mem_filter.1 hv).2).1
  have i2 := fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    (mean_private hx hT (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2).1
  rw [← integral_finsetSum _ i1, ← integral_finsetSum _ i2, ← integral_add (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
  have c : ∫ p, (2 - ∑ R ∈ ordRings T, 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p) ∂dir =
      2 - ∑ R ∈ ordRings T, 2 * dir.real (OddCycles.keep x R) := by
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2),
      integral_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun R _ => ?_
      rw [integral_const_mul, integral_indicator_one (OddCycles.measurable_keep R)]
  have low : 2 - 2 * 0.014509 * ((ordRings T).card : ℝ) ≤ 2 - ∑ R ∈ ordRings T, 2 * dir.real (OddCycles.keep x R) := by
    have := Finset.sum_le_card_nsmul (ordRings T) (fun R => 2 * dir.real (OddCycles.keep x R)) (2 * 0.014509) fun R hR => by
      have := OddCycles.keep_le hr hB (mem_ord.1 hR).1; have := OddCycles.share_num.1; linarith
    rw [nsmul_eq_mul] at this
    linarith
  refine low.trans ?_
  rw [← c]
  refine integral_mono_ae ((integrable_const _).sub (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2))
    ((integrable_finsetSum _ i1).add (integrable_finsetSum _ i2)) ?_
  filter_upwards [TwoAverages.no_ties hr] with p hp
  obtain ⟨h1, h2⟩ := charge_point' hx hT unc hp
  have pos : ∀ R ∈ ordRings T, 0 ≤ 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p := fun R _ =>
    mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases h : ∀ R ∈ ordRings T, p ∉ OddCycles.keep x R
  · exact (sub_le_self _ (Finset.sum_nonneg pos)).trans (h2 h)
  · push Not at h
    obtain ⟨R, hR, hp⟩ := h
    have := Finset.single_le_sum pos hR
    rw [Set.indicator_of_mem hp] at this
    simp only [Pi.one_apply] at this
    refine le_trans ?_ h1
    linarith

end

open SinksCandidates (StarS cc payJ star_sub cover_sink baseJ sum_payJ private_sum)
open ReflectedRepairs (mass mass_mono need priv Star pOne surplus)

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (unc : GraphUncolourable G T)
include hx hT unc

/-- `N` is any amount that the shared rays pay for the private ones, `Q` what the private rays pay. -/
theorem joint_core' {C : V → ℝ} {N Q : ℝ} (h1 : ∑ v ∈ priv T, (17 * mass (StarS G T x v) + 8 * cc G T x v) ≤ Q + 17 * N)
    (h2 : ∑ v with Shared T v, mass (StarS G T x v) + N ≤ ∑ v with Shared T v, C v) :
    25 * 10 ^ 7 ≤ Q + ∑ v with Shared T v, (17 * C v + 8 * candCost (mult T v) (zz T v) (ex G T v)) + 25 * 46429 * (ordRings T).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := cover_sink hP hT unc
  have h' : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at h'
  have d := second' hx hT unc
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = priv T := by ext v; simp [priv]
  rw [ep] at d
  have ec : ∑ v ∈ priv T, cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ priv T, ∫ p, prF G T x v p ∂dir := by
    unfold cc; rw [Finset.mul_sum]
  have p4 : 10 ^ 7 / 2 * ∑ v with Shared T v, ∫ p, shG G T x v p ∂dir ≤ ∑ v with Shared T v, candCost (mult T v) (zz T v) (ex G T v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v hv => (mean_shG hx hT hL (Finset.mem_filter.1 hv).2).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 ⊢
  have o0 : (0:ℝ) ≤ (ordRings T).card := Nat.cast_nonneg _
  linarith

/-- With the savings of the private rays; `pt v t` is what the shared ray `v` pays in the base `t`. -/
theorem joint_total' {C : V → ℝ} {pt : V → Finset V → ℝ} (hp : ∀ t ∈ T, need G T x t ≤ ∑ v ∈ t with Shared T v, pt v t)
    (hC : ∀ v, Shared T v → mass (Star G T x v) + ∑ s ∈ through T v, pt v s ≤ C v) :
    25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) + 17 * 71000 * pOne G T ≤ 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (17 * C v + 8 * candCost (mult T v) (zz T v) (ex G T v)) + 25 * 46429 * (ordRings T).card := by
  have hL := linear_of_embedding hx hT
  have h := joint_core' hx hT unc (C := C) (Q := ∑ v ∈ priv T, payJ (ex G T v)) (N := ∑ t ∈ T, need G T x t)
    (by
      rw [ReflectedRepairs.sum_priv, ReflectedRepairs.sum_priv, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t ht => baseJ hx hT ht)
    (by
      have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, pt v s := by
        rw [sum_swap (T := T) (Shared T) pt]
        exact Finset.sum_le_sum hp
      refine (add_le_add le_rfl p3).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have : mass (StarS G T x v) ≤ mass (Star G T x v) := mass_mono (star_sub hT hL v)
      linarith [hC v (Finset.mem_filter.1 hv).2])
  rw [sum_payJ, ← private_sum] at h
  linarith

end

/-- **Inequality (2) with the reflection savings at the high rays and only the ordinary odd rings**, twice. -/
theorem offer_joint (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hA : Active G T) :
    50 * 10 ^ 7 + 127000 * (surplus G T : ℤ) + 34 * 71000 * pOne G T ≤ 50 * 145450 * ∑ v ∈ priv T, (ex G T v : ℤ) +
      ∑ v with Shared T v, (17 * C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v)) +
      50 * 46429 * (ordRings T).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := joint_total' hx hT hG (pt := part G T x) (C := fun v => (C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) / 2)
    (fun t ht => part_sum hT ht) fun v hv => by have := cost_two hP hT hL hA hv; linarith
  have e : ∀ v, (17 * ((C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) / 2) + 8 * candCost (mult T v) (zz T v) (ex G T v)) =
      ((17 * C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v) : ℤ) : ℝ) / 2 := fun v => by
    unfold candCost cand2; split_ifs <;> push_cast <;> ring
  simp only [e] at h
  rw [← Finset.sum_div] at h
  have : (50 * 10 ^ 7 + 127000 * (surplus G T : ℝ) + 34 * 71000 * pOne G T) ≤ 50 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, ((17 * C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v) : ℤ) : ℝ) +
      50 * 46429 * (ordRings T).card := by linarith
  exact_mod_cast this

end HighReflections
