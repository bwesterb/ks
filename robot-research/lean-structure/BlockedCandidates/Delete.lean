import BlockedCandidates.Targets
import BlockedCandidates.Offers

/-!
# A deleted base (section 4)

`delete_cover`: `B` a base of rays in no other base, each with one extra neighbour, its *target*.  For almost every direction a winner of another base is beaten, or the three targets win
at the same time, and a target in a base of centres wins this base.  `deleted`: inequality (5), for any number of bases.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget PatternRule
open TakeOver (share Counts Private)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex cm priv OfType vv mass ex_eq pOne surplus mem_priv)
open Polygon (Frame)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {B : Finset V}

lemma share_nx (hx : ∀ v, x v ≠ 0) (p : E) (v : V) : share p (nx x v) = share p (x v) := by
  have := norm_ne_zero_iff.2 (hx v)
  unfold share nx
  rw [real_inner_smul_right, norm_smul, norm_inv, norm_norm]
  field_simp

/-- The ray `v` wins a base of the list. -/
def Won (T : Finset (Finset V)) (x : V → E) (p : E) (v : V) : Prop := ∃ t ∈ through T v, WinsAt x p t v

/-- The selection: the centres that win a base, and the private winners of bases in which no centre is selected. -/
def Sel (T : Finset (Finset V)) (x : V → E) (p : E) (v : V) : Prop :=
  Won T x p v ∧ (Shared T v ∨ ∀ t ∈ through T v, ∀ u ∈ t, Shared T u → ¬Won T x p u)

section
variable (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hF : Flat T) {p : E} (ties : ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u))
include hT hL hF ties

omit [Fintype V] in
lemma sel_indep (hp : ∀ v, p ∉ Lo G T x v) {v u : V} (hv : Sel T x p v) (hu : Sel T x p u) : ¬G.Adj v u := by
  -- the weaker one is beaten
  have key : ∀ v u, Sel T x p v → Sel T x p u → G.Adj v u → ¬share p (x v) < share p (x u) := by
    rintro v u ⟨⟨t, ht, hw⟩, hv⟩ ⟨⟨s, hs, hw'⟩, hu⟩ a lt
    refine hp v ⟨t, ht, hw, u, ⟨a, fun h => absurd (hw u h a.ne') (not_lt.2 lt.le), fun pr => ?_⟩, lt⟩
    have vs := pr s (mem_through.1 hs).1 (mem_through.1 hs).2
    by_cases su : Shared T u
    · obtain ⟨q, hq, r, hr, n, h1, h2⟩ := su
      exact a.ne (by_contra fun h => n (hL.eq hq hr h (pr q hq h1) h1 (pr r hr h2) h2))
    · have hu := hu.resolve_left su s hs v vs
      have sv : ¬Shared T v := fun h => hu h ⟨t, ht, hw⟩
      have : t = s := by_contra fun n => sv ⟨t, (mem_through.1 ht).1, s, (mem_through.1 hs).1, n, (mem_through.1 ht).2, vs⟩
      subst this
      exact absurd (hw u (mem_through.1 hs).2 a.ne') (not_lt.2 lt.le)
  intro a
  rcases lt_or_gt_of_ne (ties v u a) with h | h
  exacts [key v u hv hu a h, key u v hu hv a.symm h]

omit hL hF in
omit [Fintype V] in
lemma winner {t : Finset V} (ht : t ∈ T) : ∃ v ∈ t, WinsAt x p t v := by
  have hne : t.Nonempty := Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num)
  obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) hne
  exact ⟨v, hv, fun w hw hwv => lt_of_le_of_ne (hm w hw) (ties _ _ ((hT t ht).isClique hw hv hwv))⟩

omit hL hF in
omit [Fintype V] in
lemma sel_hits {t : Finset V} (ht : t ∈ T) : ∃ v ∈ t, Sel T x p v := by
  obtain ⟨v, hv, hw⟩ := winner hT ties ht
  have tv := mem_through.2 ⟨ht, hv⟩
  by_cases h : ∃ u ∈ t, Shared T u ∧ Won T x p u
  · obtain ⟨u, ut, su, wu⟩ := h; exact ⟨u, ut, wu, Or.inl su⟩
  · push Not at h
    refine ⟨v, hv, ⟨t, tv, hw⟩, ?_⟩
    by_cases sv : Shared T v
    · exact Or.inl sv
    · refine Or.inr fun s hs u hu su => ?_
      have : s = t := by_contra fun n => sv ⟨s, (mem_through.1 hs).1, t, ht, n, (mem_through.1 hs).2, hv⟩
      subst this; exact h u hu su

omit [Fintype V] in
/-- A selected ray in a base of centres wins this base. -/
lemma sel_wins (hp : ∀ v, p ∉ Lo G T x v) {t : Finset V} (ht : t ∈ T) (hs : ∀ u ∈ t, Shared T u) {v : V} (hv : Sel T x p v) (vt : v ∈ t) : WinsAt x p t v := by
  obtain ⟨u, hu, hw⟩ := winner hT ties ht
  by_cases e : v = u
  · exact e ▸ hw
  · exact absurd ((hT t ht).isClique vt hu e) (sel_indep hT hL hF ties hp hv ⟨⟨t, mem_through.2 ⟨ht, hu⟩, hw⟩, Or.inl (hs u hu)⟩)
end

/-! ### The list without the base -/

section
variable (hB : B ∈ T) (hl : ∀ v ∈ B, ¬Shared T v)

omit [Fintype V] in
lemma through_erase {v : V} (hv : v ∉ B) : through (T.erase B) v = through T v := by
  ext t; rw [mem_through, mem_through, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => hv (e ▸ h.2), h.1⟩, h.2⟩⟩

omit [Fintype V] in
lemma shared_erase {v : V} (hl : ∀ v ∈ B, ¬Shared T v) : Shared (T.erase B) v ↔ Shared T v := by
  constructor
  · rintro ⟨s, hs, t, ht, h⟩; exact ⟨s, Finset.mem_of_mem_erase hs, t, Finset.mem_of_mem_erase ht, h⟩
  · intro h
    have vB : v ∉ B := fun h' => hl v h' h
    rw [shared_iff, through_erase vB]; exact shared_iff.1 h

omit [Fintype V] in
lemma type_erase (hl : ∀ v ∈ B, ¬Shared T v) {v : V} (hs : Shared T v) {a b : ℕ} (h : OfType T v a b) : OfType (T.erase B) v a b := by
  have vB : v ∉ B := fun h' => hl v h' hs
  have e : ∀ s, cm (T.erase B) s v = cm T s v := fun s => by
    unfold cm; congr 2; ext u; unfold sharedIn; rw [Finset.mem_filter, Finset.mem_filter, shared_erase hl]
  obtain ⟨s, t, st, h, e1, e2⟩ := h
  exact ⟨s, t, st, by rw [through_erase vB, h], by rw [e, e1], by rw [e, e2]⟩

include hB hl in
lemma ext_erase {v : V} (hv : v ∉ B) : ext G (T.erase B) v = (ext G T v).filter (· ∉ B) := by
  ext u; rw [Finset.mem_filter, mem_ext, mem_ext]
  constructor
  · rintro ⟨⟨a, h⟩, c1, c2⟩
    have cu : ∀ {w}, Covered (T.erase B) w → Covered T w := fun ⟨t, ht, h⟩ => ⟨t, Finset.mem_of_mem_erase ht, h⟩
    have uB : u ∉ B := fun h' => by
      obtain ⟨t, ht, ut⟩ := c2
      exact hl u h' ⟨t, Finset.mem_of_mem_erase ht, B, hB, Finset.ne_of_mem_erase ht, ut, h'⟩
    exact ⟨⟨⟨a, fun t ht vt => h t (Finset.mem_erase.2 ⟨fun e => hv (e ▸ vt), ht⟩) vt⟩, cu c1, cu c2⟩, uB⟩
  · rintro ⟨⟨⟨a, h⟩, ⟨t, ht, vt⟩, ⟨s, hs, us⟩⟩, uB⟩
    exact ⟨⟨a, fun t ht vt => h t (Finset.mem_of_mem_erase ht) vt⟩, ⟨t, Finset.mem_erase.2 ⟨fun e => hv (e ▸ vt), ht⟩, vt⟩,
      ⟨s, Finset.mem_erase.2 ⟨fun e => uB (e ▸ us), hs⟩, us⟩⟩
end

/-- **The cover without `B`.**  `y v` is the only extra neighbour of `v ∈ B`. -/
theorem delete_cover (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hF : Flat T) (unc : GraphUncolourable G T)
    (hB : B ∈ T) (hl : ∀ v ∈ B, ¬Shared T v) {y : V → V} (hy : ∀ v ∈ B, ext G T v = {y v}) :
    1 ≤ ∑ v with Covered (T.erase B) v, dir.real (Lo G (T.erase B) x v) +
      dir.real {p | ∀ v ∈ B, Won (T.erase B) x p (y v) ∧ ∀ t ∈ T.erase B, y v ∈ t → (∀ u ∈ t, Shared T u) → WinsAt x p t (y v)} := by
  set T' := T.erase B with hT'
  have sub : ∀ t ∈ T', t ∈ T := fun t ht => Finset.mem_of_mem_erase ht
  have hTe : ∀ t ∈ T', G.IsNClique 3 t := fun t ht => hT t (sub t ht)
  have hLe : Linear T' := fun s hs t ht => hL s (sub s hs) t (sub t ht)
  have hFe : Flat T' := fun v => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hF v)
  have ties : ∀ᵐ p ∂(volume : Measure E), ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := TakeOver.ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  set W := {p | ∀ v ∈ B, Won T' x p (y v) ∧ ∀ t ∈ T', y v ∈ t → (∀ u ∈ t, Shared T u) → WinsAt x p t (y v)} with hW
  have h : ∀ᵐ p ∂dir, p ∈ (⋃ v ∈ Finset.univ.filter (Covered T'), Lo G T' x v) ∪ W := by
    filter_upwards [TakeOver.dir_ac.ae_le ties] with p ti
    by_cases hp : ∃ v, p ∈ Lo G T' x v
    · obtain ⟨v, hv⟩ := hp
      obtain ⟨t, ht, -⟩ := id hv
      exact Or.inl (Set.mem_biUnion (x := v) (by simpa using ⟨t, mem_through.1 ht⟩) hv)
    · push Not at hp
      right
      have covS : ∀ u, Sel T' x p u → Covered T u ∧ u ∉ B := fun u ⟨⟨t, ht, _⟩, _⟩ => by
        obtain ⟨h1, h2⟩ := mem_through.1 ht
        exact ⟨⟨t, sub t h1, h2⟩, fun h => hl u h ⟨t, sub t h1, B, hB, Finset.ne_of_mem_erase h1, h2, h⟩⟩
      have sel : ∀ v ∈ B, Sel T' x p (y v) := fun v hv => by
        by_contra ns
        have nv : ∀ u, Sel T' x p u → ¬G.Adj v u := fun u hu a => by
          obtain ⟨c, uB⟩ := covS u hu
          have : u ∈ ext G T v := mem_ext.2 ⟨⟨a, fun t ht vt ut => by
            by_cases e : t = B
            · exact uB (e ▸ ut)
            · exact hl v hv ⟨t, ht, B, hB, e, vt, hv⟩⟩, ⟨B, hB, hv⟩, c⟩
          rw [hy v hv, Finset.mem_singleton] at this
          exact ns (this ▸ hu)
        obtain ⟨t, ht, hm⟩ := unc {u | u = v ∨ Sel T' x p u} (by
          rintro a (rfl | ha) b (rfl | hb)
          · exact G.irrefl
          · exact nv b hb
          · exact fun h => nv a ha h.symm
          · exact sel_indep hTe hLe hFe ti hp ha hb)
        by_cases e : t = B
        · exact hm v (e ▸ hv) (Or.inl rfl)
        · obtain ⟨u, ut, hu⟩ := sel_hits hTe ti (Finset.mem_erase.2 ⟨e, ht⟩)
          exact hm u ut (Or.inr hu)
      exact fun v hv => ⟨(sel v hv).1, fun t ht vt hs => sel_wins hTe hLe hFe ti hp ht (fun u hu => (shared_erase hl).2 (hs u hu)) (sel v hv) vt⟩
  have h1 : dir.real ((⋃ v ∈ Finset.univ.filter (Covered T'), Lo G T' x v) ∪ W) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans ((measureReal_union_le _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _) le_rfl))

/-- **Inequality (5)**, for any number of bases, with a bound `c + 60000 k` for three winners of which `k` may win one of two bases.
`B` a base of rays in no other base, each with one extra neighbour; the other private rays have at most two. -/
theorem deleted {J : ℕ → ℝ} (hJ : ThreeWinners J) {c : ℕ} (hc : ∀ k ≤ 3, J k ≤ c + 60000 * k) (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
    (unc : GraphUncolourable G T) (hB : B ∈ T) (hl : ∀ v ∈ B, ¬Shared T v) (h1 : ∀ v ∈ B, ex G T v = 1) (h2 : ∀ v ∈ priv T, ex G T v ≤ 2)
    {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) :
    10 ^ 7 + 155524 * 6 ≤ ∑ v with Shared T v, max (price (a v) (b v) (ex G T v))
        (if ex G T v = 0 then 0 else price (a v) (b v) (ex G T v - 1) + 155524 + if a v = 2 then 0 else 60000) + 155524 * ∑ v ∈ priv T, ex G T v + c := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  set T' := T.erase B with hT'
  have sub : ∀ t ∈ T', t ∈ T := fun t ht => Finset.mem_of_mem_erase ht
  have hTe : ∀ t ∈ T', G.IsNClique 3 t := fun t ht => hT t (sub t ht)
  have hLe : Linear T' := fun s hs t ht => hL s (sub s hs) t (sub t ht)
  have hy : ∀ v, ∃ w, v ∈ B → ext G T v = {w} := fun v => by
    by_cases h : v ∈ B
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (h1 v h); exact ⟨w, fun _ => hw⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose y hy using hy
  have cov := delete_cover hP hT hL hF unc hB hl hy
  -- the base
  obtain ⟨r0, hr0⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(hT B hB).card_eq]; norm_num)
  obtain ⟨r1, r2, eB, n10, n20, n12, fr⟩ := TwoAverages.mates (rays_of hx) (SharedOnce.basesOf hx hT) hB hr0
  let r : Fin 3 → V := ![r0, r1, r2]
  have rB : ∀ i, r i ∈ B := fun i => by rw [eB]; fin_cases i <;> simp [r]
  have rs : ∀ v ∈ B, ∃ i, r i = v := fun v hv => by
    rw [eB] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have yx : ∀ v ∈ B, G.Adj v (y v) ∧ y v ∉ B ∧ Covered T (y v) := fun v hv => by
    have : y v ∈ ext G T v := by rw [hy v hv]; simp
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := mem_ext.1 this
    exact ⟨h1, h2 B hB hv, h3⟩
  -- the targets are different
  have yi : ∀ i j, y (r i) = y (r j) → i = j := by
    have key : ∀ {p q s : V}, p ∈ B → q ∈ B → s ∈ B → Frame (nx x p) (nx x q) (nx x s) → y p ≠ y q := fun {p q s} hp hq hs f e => by
      have z1 := nx_zero (hx.orth _ _ (yx p hp).1)
      have z2 := nx_zero (hx.orth _ _ (yx q hq).1)
      rw [← e] at z2
      obtain ⟨e1, e2⟩ := coords_of f (nx_norm hx.ne_zero (y p)) z1
      rw [z2] at e1 e2
      have := TwoAverages.nx_inj (rays_of hx) (u := y p) (v := s) (by
        rcases mul_self_eq_one_iff.1 (by linarith : ⟪nx x s, nx x (y p)⟫_ℝ * ⟪nx x s, nx x (y p)⟫_ℝ = 1) with h | h
        · left; rw [e1, h]; module
        · right; rw [e1, h]; module)
      exact (yx p hp).2.1 (this ▸ hs)
    have k01 := key (rB 0) (rB 1) (rB 2) fr
    have k02 := key (rB 0) (rB 2) (rB 1) (frame_swap fr)
    have k12 := key (rB 1) (rB 2) (rB 0) (frame_swap (frame_rot fr))
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e k01 | exact absurd e k02 | exact absurd e k12 | exact absurd e.symm k01 | exact absurd e.symm k02 | exact absurd e.symm k12
  -- three winners
  let S : Finset (Fin 3) := Finset.univ.filter fun i => Shared T (y (r i)) ∧ ¬∃ t ∈ T, y (r i) ∈ t ∧ ∀ u ∈ t, Shared T u
  have two : ∀ i, ∃ s s', s ∈ T ∧ y (r i) ∈ s ∧ s' ∈ T ∧ y (r i) ∈ s' ∧ ∀ p, (Won T' x p (y (r i)) ∧ ∀ t ∈ T', y (r i) ∈ t → (∀ u ∈ t, Shared T u) → WinsAt x p t (y (r i))) →
      WinsAt x p s (y (r i)) ∨ (i ∈ S ∧ WinsAt x p s' (y (r i))) := fun i => by
    obtain ⟨-, yB, t0, ht0, yt0⟩ := yx _ (rB i)
    by_cases h : ∃ t ∈ T, y (r i) ∈ t ∧ ∀ u ∈ t, Shared T u
    · obtain ⟨t, ht, yt, h⟩ := h
      exact ⟨t, t, ht, yt, ht, yt, fun p hp => Or.inl (hp.2 t (Finset.mem_erase.2 ⟨fun e => yB (e ▸ yt), ht⟩) yt h)⟩
    · by_cases sh : Shared T (y (r i))
      · obtain ⟨s, s', n, e⟩ := Finset.card_eq_two.1 (le_antisymm (hF _) (shared_iff.1 sh))
        have m1 := mem_through.1 (show s ∈ through T (y (r i)) by rw [e]; simp)
        have m2 := mem_through.1 (show s' ∈ through T (y (r i)) by rw [e]; simp)
        refine ⟨s, s', m1.1, m1.2, m2.1, m2.2, fun p hp => ?_⟩
        obtain ⟨⟨t, ht, hw⟩, -⟩ := hp
        rw [through_erase yB, e, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [Or.inl hw, Or.inr ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, sh, h⟩, hw⟩]
      · refine ⟨t0, t0, ht0, yt0, ht0, yt0, fun p hp => ?_⟩
        obtain ⟨⟨t, ht, hw⟩, -⟩ := hp
        obtain ⟨h1, h2⟩ := mem_through.1 ht
        have : t = t0 := by_contra fun n => sh ⟨t, sub t h1, t0, ht0, n, h2, yt0⟩
        exact Or.inl (this ▸ hw)
  choose s s' hs ys hs' ys' hw using two
  choose u u' eu n1 n2 n3 f using fun i => TwoAverages.mates (rays_of hx) (SharedOnce.basesOf hx hT) (hs i) (ys i)
  choose v v' ev m1 m2 m3 f' using fun i => TwoAverages.mates (rays_of hx) (SharedOnce.basesOf hx hT) (hs' i) (ys' i)
  have win3 := three_win hJ (z := fun i => nx x (r i)) (y := fun i => nx x (y (r i))) fr (fun i => nx_norm hx.ne_zero _) (fun i => nx_zero (hx.orth _ _ (yx _ (rB i)).1)) f f' S
  have W : mass {p | ∀ v ∈ B, Won T' x p (y v) ∧ ∀ t ∈ T', y v ∈ t → (∀ u ∈ t, Shared T u) → WinsAt x p t (y v)} ≤ c + 60000 * S.card := by
    refine le_trans ?_ (win3.trans (hc _ (by simpa using Finset.card_le_univ S)))
    unfold mass
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun p hp i => ?_) (by norm_num)
    simp only [share_nx hx.ne_zero]
    refine (hw i p (hp _ (rB i))).imp (fun h => ⟨h _ (by rw [eu]; simp) (n1 i), h _ (by rw [eu]; simp) (n2 i)⟩)
      fun ⟨h1, h⟩ => ⟨h1, h _ (by rw [ev]; simp) (m1 i), h _ (by rw [ev]; simp) (m2 i)⟩
  -- the sums
  let g : V → ℝ := fun w => if ∃ i, y (r i) = w then 1 else 0
  have exg : ∀ w, w ∉ B → (ex G T w : ℝ) = ex G T' w + g w := fun w hw => by
    have e := ext_erase (G := G) hB hl hw
    have c := Finset.card_filter_add_card_filter_not (s := ext G T w) (· ∈ B)
    rw [← e] at c
    have adj : ∀ i, y (r i) = w ↔ r i ∈ ext G T w := fun i => by
      constructor
      · rintro rfl
        obtain ⟨h1, h2⟩ := mem_ext.1 (show y (r i) ∈ ext G T (r i) by rw [hy _ (rB i)]; simp)
        exact mem_ext.2 ⟨⟨h1.1.symm, fun t ht h3 h4 => h1.2 t ht h4 h3⟩, h2.2, h2.1⟩
      · intro h
        obtain ⟨h1, h2⟩ := mem_ext.1 h
        have : w ∈ ext G T (r i) := mem_ext.2 ⟨⟨h1.1.symm, fun t ht h3 h4 => h1.2 t ht h4 h3⟩, h2.2, h2.1⟩
        rw [hy _ (rB i), Finset.mem_singleton] at this; exact this.symm
    have : (((ext G T w).filter (· ∈ B)).card : ℝ) = g w := by
      simp only [g]
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        have : (ext G T w).filter (· ∈ B) = {r i} := by
          ext q; rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨q1, q2⟩
            obtain ⟨j, rfl⟩ := rs q q2
            rw [yi j i (((adj j).2 q1).trans hi.symm)]
          · rintro rfl; exact ⟨(adj i).1 hi, rB i⟩
        rw [this]; simp
      · rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
        intro q hq qB
        obtain ⟨j, rfl⟩ := rs q qB
        exact h ⟨j, (adj j).2 hq⟩
    rw [ex_eq, ex_eq, ← c, ← this]; push_cast; ring
  have shB : ∀ w, Shared T w → w ∉ B := fun w h h' => hl w h' h
  have eS : (Finset.univ.filter (Shared T')) = Finset.univ.filter (Shared T) := Finset.filter_congr fun w _ => shared_erase hl
  have prB : ∀ w ∈ priv T', w ∉ B ∧ w ∈ priv T := fun w hw => by
    have h := mem_priv.1 hw
    have wB : w ∉ B := fun h' => by
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (through T' w).card by omega)
      obtain ⟨h1, h2⟩ := mem_through.1 ht
      exact hl w h' ⟨t, sub t h1, B, hB, Finset.ne_of_mem_erase h1, h2, h'⟩
    exact ⟨wB, mem_priv.2 (by rw [← through_erase wB]; exact h)⟩
  have eP : priv T = B ∪ priv T' := by
    ext w; rw [Finset.mem_union]
    constructor
    · intro h
      by_cases wB : w ∈ B
      · exact Or.inl wB
      · exact Or.inr (mem_priv.2 (by rw [through_erase wB]; exact mem_priv.1 h))
    · rintro (h | h)
      · have c1 := covered_iff.1 (⟨B, hB, h⟩ : Covered T w)
        have c2 : ¬2 ≤ (through T w).card := fun h' => hl w h (shared_iff.2 h')
        exact mem_priv.2 (by omega)
      · exact (prB w h).2
  have dP : Disjoint B (priv T') := Finset.disjoint_left.2 fun w h h' => (prB w h').1 h
  have sP : ∑ w ∈ priv T, (ex G T w : ℝ) = 3 + ∑ w ∈ priv T', (ex G T w : ℝ) := by
    rw [eP, Finset.sum_union dP, Finset.sum_congr rfl fun w hw => by rw [h1 w hw], Finset.sum_const, (hT B hB).card_eq]; norm_num
  have sg : ∑ w ∈ priv T', g w + ∑ w with Shared T w, g w = 3 := by
    rw [← eS, ← ReflectedRepairs.sum_split]
    simp only [g]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((Finset.univ.filter (Covered T')).filter fun w => ∃ i, y (r i) = w) = Finset.univ.image fun i => y (r i) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun h => h.2, ?_⟩
      rintro ⟨i, rfl⟩
      obtain ⟨-, yB, t0, ht0, yt0⟩ := yx _ (rB i)
      exact ⟨⟨t0, Finset.mem_erase.2 ⟨fun e => yB (e ▸ yt0), ht0⟩, yt0⟩, i, rfl⟩
    rw [this, Finset.card_image_of_injective _ fun i j h => yi i j h]; simp
  have sS : (S.card : ℝ) ≤ ∑ w with Shared T w, if a w = 2 then 0 else g w := by
    have : ∑ w with Shared T w, (if a w = 2 then 0 else g w) = ((Finset.univ.filter fun w => Shared T w ∧ a w ≠ 2 ∧ ∃ i, y (r i) = w).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : Shared T w <;> by_cases h2 : a w = 2 <;> simp [h1, h2, g]
    rw [this, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (fun i => y (r i)) (fun i hi => ?_) fun i _ j _ h => yi i j h
    obtain ⟨-, sh, no⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, sh, fun h2 => no ?_, i, rfl⟩)
    obtain ⟨p, q, pq, e, e1, e2⟩ := (hab _ sh).1
    obtain ⟨pT, yp⟩ := mem_through.1 (show p ∈ through T (y (r i)) by rw [e]; simp)
    refine ⟨p, pT, yp, ?_⟩
    rw [h2] at e1
    unfold cm at e1
    rw [Finset.card_erase_of_mem (show y (r i) ∈ sharedIn T p from Finset.mem_filter.2 ⟨yp, sh⟩)] at e1
    have : sharedIn T p = p := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(hT p pT).card_eq]; omega)
    intro w hw
    rw [← this] at hw; exact (Finset.mem_filter.1 hw).2
  have b1 : ∑ w ∈ priv T', mass (Lo G T' x w) ≤ 155524 * ∑ w ∈ priv T', (ex G T w : ℝ) - 155524 * ∑ w ∈ priv T', g w := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨wB, wp⟩ := prB w hw
    have := ReflectedRepairs.lo_private (x := x) (G := G) hP hTe hLe (mem_priv.1 hw)
    have e2 := h2 w wp
    have e3 := exg w wB
    have g0 : 0 ≤ g w := by simp only [g]; split_ifs <;> norm_num
    have e4 : ex G T' w ≤ 2 := by
      have : (ex G T' w : ℝ) ≤ ex G T w := by linarith
      exact (Nat.cast_le.1 this).trans e2
    rw [← ex_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [e3, add_sub_cancel_right]
    unfold vv; rw [min_eq_left e4, Nat.sub_eq_zero_of_le e4]; push_cast; ring
  have b2 : ∑ w with Shared T w, mass (Lo G T' x w) + 155524 * ∑ w with Shared T w, g w + 60000 * ∑ w with Shared T w, (if a w = 2 then 0 else g w) ≤
      ∑ w with Shared T w, ((max (price (a w) (b w) (ex G T w)) (if ex G T w = 0 then 0 else price (a w) (b w) (ex G T w - 1) + 155524 + if a w = 2 then 0 else 60000) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    have sh := (Finset.mem_filter.1 hw).2
    obtain ⟨ty, le⟩ := hab w sh
    have := lo_price (x := x) (G := G) hP hTe hLe (type_erase hl sh ty) le
    have e3 := exg w (shB w sh)
    by_cases h : ∃ i, y (r i) = w
    · have g1 : g w = 1 := by simp only [g]; rw [if_pos h]
      rw [g1] at e3 ⊢
      have e4 : ex G T w = ex G T' w + 1 := by exact_mod_cast e3
      rw [e4, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      refine le_trans ?_ (Nat.cast_le.2 (le_max_right _ _))
      push_cast; split_ifs <;> linarith
    · have g1 : g w = 0 := by simp only [g]; rw [if_neg h]
      rw [g1] at e3 ⊢
      have e4 : ex G T w = ex G T' w := by rw [add_zero] at e3; exact_mod_cast e3
      rw [e4]
      refine le_trans ?_ (Nat.cast_le.2 (le_max_left _ _))
      simp only [ite_self, mul_zero, add_zero]; exact this
  have total : (10:ℝ) ^ 7 ≤ ∑ w ∈ priv T', mass (Lo G T' x w) + ∑ w with Shared T w, mass (Lo G T' x w) + (c + 60000 * S.card) := by
    have h := ReflectedRepairs.sum_split (T := T') fun w => mass (Lo G T' x w)
    rw [eS] at h
    rw [← h]
    refine le_trans ?_ (add_le_add le_rfl W)
    unfold mass; rw [← Finset.mul_sum, ← mul_add]; linarith
  rw [← Nat.cast_sum] at b2
  generalize ∑ v with Shared T v, max (price (a v) (b v) (ex G T v))
        (if ex G T v = 0 then 0 else price (a v) (b v) (ex G T v - 1) + 155524 + if a v = 2 then 0 else 60000) = Z at b2 ⊢
  have : ((10 ^ 7 + 155524 * 6 : ℕ) : ℝ) ≤ ((Z + 155524 * ∑ v ∈ priv T, ex G T v + c : ℕ) : ℝ) := by
    push_cast; rw [sP]; linarith
  exact_mod_cast this

end BlockedCandidates
