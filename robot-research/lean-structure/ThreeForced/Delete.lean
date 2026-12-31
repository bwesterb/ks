import ThreeForced.Restrict
import ThreeForced.Three
import ThreeForced.Centres
import ThreeForced.Statement
import NineRequired.General
import TenRequired.Main

/-!
# 055d, section 1: deleting the private base, and the three forced ones

`exists_deleted`: the family of ten bases that is left, with its three rays that are 1 in every colouring.
`joint_le`: section 2 applied to it.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open EndPrices
open StarBases (un norm_un)
open Polygon (Frame)
open SharedWinner (basesAt Wins)
open EndpointCaps (Sh mem_Sh)
open TakeOver (share)

variable {V : Type} [Fintype V] {x : V → E}

/-- **What is left after the deletion**: ten bases with a colouring, and three different rays `z i` that are 1 in every colouring, each at a right angle
to a member `e i` of one orthonormal base. -/
structure Deleted {W : Type} [Fintype W] (y : W → E) (e : Fin 3 → E) (z : Fin 3 → W) : Prop where
  bounded : Bounded y 10
  frame : Frame (e 0) (e 1) (e 2)
  inj : Function.Injective z
  orth : ∀ i, ⟪y (z i), e i⟫_ℝ = 0
  forced : ForcedSet (orthGraph y) (bases (orthGraph y)) (Set.range z)

theorem un_inner {v w : E} (h : ⟪v, w⟫_ℝ = 0) : ⟪un v, un w⟫_ℝ = 0 := by
  unfold un; rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

/-- The rays outside `t0`. -/
def off (t0 : Finset V) : Set V := {v | v ∉ t0}

/-- **The rest after deleting a private base**, whatever the degrees of its rays: ten bases, the bounds of 031, and every colouring of the rest contains an extra
neighbour of EACH of the three rays (057o, section 1, private case). -/
theorem rest_of_private (S : TwoMoreLines.Covered11 x) {t0 : Finset V} (h0 : t0 ∈ bases (orthGraph x)) (hp : ∀ v ∈ t0, numBases (orthGraph x) v = 1) :
    Bounded (part x (off t0)) 10 ∧ ∀ c : Set {v // v ∈ off t0}, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph (part x (off t0))).Adj v w) →
      (∀ t ∈ bases (orthGraph (part x (off t0))), ∃ v ∈ t, v ∈ c) → ∀ e ∈ t0, ∃ u ∈ c, u.1 ∈ partners (orthGraph x) e := by
  have F11 : ManyMates.Flat11 x := ⟨S.ks, S.flat, S.eleven⟩
  have hx : BowTies.IsRays x := F11.rays
  have sq : NoSquare (orthGraph x) := TurnsHarmonic.noSq hx
  -- a ray of `t0` lies in no other base
  have only : ∀ v ∈ t0, ∀ t ∈ bases (orthGraph x), v ∈ t → t = t0 := by
    intro v hv t ht hvt
    exact Finset.card_le_one.1 (hp v hv).le t (mem_basesAt.2 ⟨ht, hvt⟩) t0 (mem_basesAt.2 ⟨h0, hv⟩)
  have hU : Closed x (off t0) := by
    intro t ht a ha hna b hb hb0
    exact hna (by rw [← only b hb0 t ht hb]; exact ha)
  have hin : ∀ t ∈ bases (orthGraph x), t ≠ t0 → ∀ a ∈ t, a ∈ off t0 := fun t ht hne a ha h => hne (only a h t ht ha)
  set y := part x (off t0) with hy
  have ry : BowTies.IsRays y := isRays_part hx
  have cy : (bases (orthGraph y)).card = 10 := by
    rw [card_part]
    have : {t ∈ bases (orthGraph x) | ∀ a ∈ t, a ∈ off t0} = (bases (orthGraph x)).erase t0 := by
      ext t
      rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rintro rfl
        obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [(mem_bases.1 h1).card_eq]; norm_num : 0 < t.card)
        exact h2 a ha ha
      · exact fun ⟨h1, h2⟩ => ⟨h2, hin t h2 h1⟩
    rw [this, Finset.card_erase_of_mem h0, S.eleven]
  have By : Bounded y 10 := by
    refine ⟨ry, fun v => ?_, cy, fun {v} h => ?_, fun {v} h => ?_, fun {v u} h => ?_⟩
    · rw [numBases_part hU]; exact F11.flat v.1
    · exact (kk_part hU v).trans (F11.kk_centre ((shared_part hU v).1 h))
    · exact (kk_part hU v).trans (F11.kk_private fun k => h ((shared_part hU v).2 k))
    · exact (add_le_add (kk_part hU v) (kk_part hU u)).trans (F11.pair ((partner_part hU).1 h))
  refine ⟨By, ?_⟩
  -- the extension argument
  intro c c1 c2 e he
  have : ∃ u ∈ c, (orthGraph x).Adj e u.1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := S.ks.uncolourable (insert e (Subtype.val '' c)) (by
      rintro a (rfl | ⟨a, ha, rfl⟩) b (rfl | ⟨b, hb, rfl⟩) hne h
      · exact hne rfl
      · exact hcon b hb ⟨hne, h⟩
      · exact hcon a ha ⟨hne.symm, by rw [real_inner_comm]; exact h⟩
      · exact c1 a ha b hb (adj_part.2 ⟨hne, h⟩))
    have ht : ({p, q, r} : Finset V) ∈ bases (orthGraph x) := base_of ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩
    have hno : ∀ a ∈ ({p, q, r} : Finset V), a ∉ insert e (Subtype.val '' c) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [n1, n2, n3]
    by_cases h : ({p, q, r} : Finset V) = t0
    · exact hno e (by rw [h]; exact he) (Or.inl rfl)
    · obtain ⟨s, hs, es⟩ := exists_part (U := off t0) ht (hin _ ht h)
      obtain ⟨a, ha, hac⟩ := c2 s hs
      exact hno a.1 (by rw [← es]; exact mem_map_inc.2 ha) (Or.inr ⟨a, hac, rfl⟩)
  obtain ⟨u, hu, h⟩ := this
  refine ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, partner_iff.2 ⟨h, ?_⟩⟩⟩
  rintro ⟨t, ht, h1, h2⟩
  exact u.2 (only e he t ht h1 ▸ h2)

/-- **055d, section 1.**  `x`: eleven bases, every ray in one of them; `t0`: a base whose rays lie in no other base and have at most one extra neighbour each.
(No bound for the number of rays, no criticality.) -/
theorem exists_deleted (S : TwoMoreLines.Covered11 x) {t0 : Finset V} (h0 : t0 ∈ bases (orthGraph x)) (hp : ∀ v ∈ t0, numBases (orthGraph x) v = 1)
    (hm : ∀ v ∈ t0, mm (orthGraph x) v ≤ 1) :
    Fintype.card {v // v ∈ off t0} + 3 = Fintype.card V ∧ ∃ e z, Deleted (part x (off t0)) e z := by
  obtain ⟨By, ext⟩ := rest_of_private S h0 hp
  have hx : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
  have sq : NoSquare (orthGraph x) := TurnsHarmonic.noSq hx
  set y := part x (off t0) with hy
  have ry : BowTies.IsRays y := By.rays
  have cy := By.card
  -- ten bases have a colouring
  obtain ⟨c0, c1, c2⟩ : ∃ c : Set {v // v ∈ off t0}, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph y).Adj v w) ∧ ∀ t ∈ bases (orthGraph y), ∃ v ∈ t, v ∈ c := by
    have := TenRequired.ten_graph (orthGraph y) y (bases (orthGraph y)) ry.ne_zero (fun v w h => h.2) (fun t ht => mem_bases.1 ht) cy.le
    unfold GraphUncolourable at this
    push Not at this
    exact this
  obtain ⟨f, ft, fi⟩ : ∃ f : Fin 3 → V, (∀ i, f i ∈ t0) ∧ ∀ i j, i ≠ j → f i ≠ f j := by
    obtain ⟨a, b, c, ab, ac, bc, e⟩ := Finset.card_eq_three.1 (mem_bases.1 h0).card_eq
    refine ⟨![a, b, c], fun i => by rw [e]; fin_cases i <;> simp, fun i j h => ?_⟩
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, ab, ac, ab.symm, absurd rfl h, bc, ac.symm, bc.symm, absurd rfl h]
  choose z zc zp using fun i => ext c0 c1 c2 (f i) (ft i)
  have za : ∀ i, (orthGraph x).Adj (f i) (z i).1 := fun i => (partner_iff.1 (Finset.mem_filter.1 (zp i)).2).1
  have o : ∀ i j, i ≠ j → ⟪x (f i), x (f j)⟫_ℝ = 0 := fun i j h => (adj_of h0 (ft i) (ft j) (fi i j h)).2
  refine ⟨?_, fun i => un (x (f i)), z, By, ?_, ?_, ?_, ?_⟩
  · have h3 : t0.card = 3 := (mem_bases.1 h0).card_eq
    have h1 := Finset.card_le_univ t0
    have h2 : Fintype.card {v // v ∈ off t0} = Fintype.card V - t0.card := by
      rw [← Finset.card_compl, Fintype.card_subtype]
      congr 1; ext v; rw [Finset.mem_filter, Finset.mem_compl]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    omega
  · exact ⟨norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), un_inner (o 0 1 (by decide)), un_inner (o 0 2 (by decide)),
      un_inner (o 1 2 (by decide))⟩
  · intro i j hij
    by_contra hne
    refine (z i).2 (mem_of_two sq h0 (ft i) (ft j) (fi i j hne) (za i).symm ?_)
    rw [hij]; exact (za j).symm
  · intro i
    show ⟪x (z i).1, un (x (f i))⟫_ℝ = 0
    unfold un
    rw [real_inner_smul_right, real_inner_comm, (za i).2, mul_zero]
  · rintro c c1 c2 _ ⟨i, rfl⟩
    obtain ⟨u, hu, hau⟩ := ext c c1 c2 (f i) (ft i)
    have := Finset.card_le_one.1 (hm _ (ft i)) _ hau _ (zp i)
    rwa [show u = z i from Subtype.ext this] at hu

/-! ### The neighbours of a forced ray; the number of centres -/

section deleted
variable {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z : Fin 3 → W}

omit [Fintype W] in
theorem cut_rays (h : BowTies.IsRays y) : Cutting.IsRays y := ⟨h.ne_zero, h.not_parallel⟩

theorem cut_bases : Cutting.bases y = bases (orthGraph y) := by
  ext t; rw [Cutting.mem_bases, mem_bases]; rfl

/-- **A forced ray has private neighbours only.** -/
theorem forced_private {N : ℕ} (B : Bounded y N) (hN : N ≤ 10) {Z : Set W} (hZ : ForcedSet (orthGraph y) (bases (orthGraph y)) Z) {v u : W} (hv : v ∈ Z)
    (huv : (orthGraph y).Adj v u) : ¬IsShared (orthGraph y) u := by
  intro hu
  have h1 : ((bases (orthGraph y)).filter fun t => u ∉ t).card ≤ 8 := by
    have h2 := Finset.card_filter_add_card_filter_not (s := bases (orthGraph y)) fun t => u ∈ t
    have h3 : 2 ≤ ((bases (orthGraph y)).filter fun t => u ∈ t).card := hu
    rw [B.card] at h2
    omega
  obtain ⟨c, c1, c2, c3⟩ := NineRequired.exists_choice_through (cut_rays B.rays) u (fun t ht => mem_bases.1 ht) h1
  have := hZ c (fun a ha b hb h => c1 a ha b hb h.1 h.2) c3 hv
  exact c1 v this u c2 huv.1 huv.2

theorem forced_zz {N : ℕ} (B : Bounded y N) (hN : N ≤ 10) {Z : Set W} (hZ : ForcedSet (orthGraph y) (bases (orthGraph y)) Z) {v : W} (hv : v ∈ Z) :
    zz (orthGraph y) v = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu => ?_)
  exact forced_private B hN hZ hv (Finset.mem_filter.1 hu).2.1

/-- 037b: at least 23 rays. -/
theorem Deleted.many (D : Deleted y e z) (h23 : TypeCosts.ForcedOneNeeds 23) : 23 ≤ Fintype.card W :=
  h23 W y (bases (orthGraph y)) (z 0) (cut_rays D.bounded.rays) (fun _ => mem_bases) fun c hc => D.forced c hc.indep hc.meets ⟨0, rfl⟩

theorem Deleted.centres (D : Deleted y e z) : Fintype.card W + (Sh (orthGraph y)).card = 30 := by
  have := counts D.bounded.flat
  rw [D.bounded.card] at this
  have h : numShared (orthGraph y) = (Sh (orthGraph y)).card := rfl
  omega

/-- 057d, 057e: the overlaps. -/
theorem Deleted.overlap (D : Deleted y e z) {N : ℕ} (hF : PentagonCut.ForcedPair N) (hN : Fintype.card W ≤ N) {i j : Fin 3} (hij : i ≠ j) :
    1 / 3 < |⟪un (y (z i)), un (y (z j))⟫_ℝ| := by
  have conv : ∀ {s}, PentagonCut.ColoursList y (Cutting.bases y) s → (∀ v ∈ s, ∀ w ∈ s, ¬(orthGraph y).Adj v w) ∧ ∀ t ∈ bases (orthGraph y), ∃ v ∈ t, v ∈ s := by
    intro s hs
    rw [cut_bases] at hs
    exact ⟨fun v hv w hw h => hs.1 v hv w hw h.1 h.2, hs.2⟩
  have fo : ∀ i, PentagonCut.ForcedAt y (Cutting.bases y) (z i) := fun i s hs => D.forced s (conv hs).1 (conv hs).2 ⟨i, rfl⟩
  have ry := D.bounded.rays
  have := hF W y (z i) (z j) (cut_rays ry) hN (by rw [cut_bases, D.bounded.card]) (by
    have := TenRequired.ten_graph (orthGraph y) y (bases (orthGraph y)) ry.ne_zero (fun v w h => h.2) (fun t ht => mem_bases.1 ht) D.bounded.card.le
    unfold GraphUncolourable at this
    push Not at this
    obtain ⟨c, c1, c2⟩ := this
    exact ⟨c, fun a ha b hb hne h => c1 a ha b hb ⟨hne, h⟩, by rw [cut_bases]; exact c2⟩) (fun h => hij (D.inj h)) (fo i) (fo j)
  refine this.trans_eq ?_
  unfold TwoTerminals.absCos ThreeSquares.cosSq un
  rw [real_inner_smul_left, real_inner_smul_right, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [mul_pow, mul_pow, inv_pow, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-! ### Section 2 applied -/

/-- The event "`v` wins a base". -/
theorem winSet (hy : BowTies.IsRays y) (v : W) (hv : ∃ t ∈ bases (orthGraph y), v ∈ t) :
    WinSet (un (y v)) (¬IsShared (orthGraph y) v) {p | ∃ t ∈ bases (orthGraph y), Wins y p t v} := by
  -- a base through `v` as a frame
  have fr : ∀ {t : Finset W} {v : W}, t ∈ bases (orthGraph y) → v ∈ t → ∃ a b, a ∈ t ∧ b ∈ t ∧ a ≠ v ∧ b ≠ v ∧ Frame (un (y v)) (un (y a)) (un (y b)) := by
    intro t v ht hv
    obtain ⟨a, b, h1, h2, h3, rfl⟩ := tri_mem (mem_bases.1 ht) hv
    exact ⟨a, b, by simp, by simp, h1.1.symm, h2.1.symm, norm_un (hy.ne_zero _), norm_un (hy.ne_zero _), norm_un (hy.ne_zero _), un_inner h1.2, un_inner h2.2,
      un_inner h3.2⟩
  have sh := fun (p : E) (w : W) => SharedWinner.share_un p (hy.ne_zero w)
  refine ⟨?_, ?_, fun hP => ?_⟩
  · rintro p ⟨t, ht, hv, hw⟩ h
    obtain ⟨a, b, ha, -, hav, -, -⟩ := fr ht hv
    have := hw a ha hav
    rw [sh, sh, h] at this
    nlinarith [sq_nonneg ⟪p, un (y a)⟫_ℝ]
  · rintro p ⟨t, ht, hv, hw⟩
    obtain ⟨a, b, ha, hb, hav, hbv, F⟩ := fr ht hv
    have h1 := hw a ha hav
    have h2 := hw b hb hbv
    rw [sh, sh] at h1 h2
    rw [F.norm_sq p]; linarith
  · obtain ⟨t, ht, hv⟩ := hv
    obtain ⟨a, b, ha, hb, hav, hbv, F⟩ := fr ht hv
    refine ⟨_, _, F, ?_⟩
    rintro p ⟨s, hs, hvs, hw⟩
    have e : s = t := by
      by_contra hne
      exact hP (Finset.one_lt_card.2 ⟨s, mem_basesAt.2 ⟨hs, hvs⟩, t, mem_basesAt.2 ⟨ht, hv⟩, hne⟩)
    subst e
    have h1 := hw a ha hav
    have h2 := hw b hb hbv
    rw [sh, sh] at h1 h2
    exact ⟨h1.le, h2.le⟩

/-- **(2) of 055d for the ten bases.** -/
theorem Deleted.joint_le (D : Deleted y e z) (ho : ∀ i j, i ≠ j → 1 / 3 < |⟪un (y (z i)), un (y (z j))⟫_ℝ|) :
    10 ^ 7 * PatternRule.dir.real (AllWin (bases (orthGraph y)) y (Set.range z)) ≤
      540000 + 80000 * ({v ∈ Sh (orthGraph y) | v ∈ Set.range z}.card : ℝ) := by
  have ry := D.bounded.rays
  have n := fun i => norm_un (ry.ne_zero (z i))
  have co : ∀ v, ∃ t ∈ bases (orthGraph y), v ∈ t := fun v => by
    have h : 0 < numBases (orthGraph y) v := by rcases D.bounded.flat v with h | h <;> omega
    obtain ⟨t, ht⟩ := Finset.card_pos.1 h
    exact ⟨t, mem_basesAt.1 ht⟩
  have o : ∀ i, ⟪un (y (z i)), e i⟫_ℝ = 0 := fun i => by unfold un; rw [real_inner_smul_left, D.orth i, mul_zero]
  have T := three_winners D.frame (n 0) (n 1) (n 2) (o 0) (o 1) (o 2) (ho 0 1 (by decide)) (ho 0 2 (by decide)) (ho 1 2 (by decide))
    (winSet ry (z 0) (co _)) (winSet ry (z 1) (co _)) (winSet ry (z 2) (co _))
  have hsub : AllWin (bases (orthGraph y)) y (Set.range z) ⊆ {p | ∃ t ∈ bases (orthGraph y), Wins y p t (z 0)} ∩ {p | ∃ t ∈ bases (orthGraph y), Wins y p t (z 1)} ∩
      {p | ∃ t ∈ bases (orthGraph y), Wins y p t (z 2)} := fun p hp => ⟨⟨hp _ ⟨0, rfl⟩, hp _ ⟨1, rfl⟩⟩, hp _ ⟨2, rfl⟩⟩
  have m := measureReal_mono (μ := PatternRule.dir) hsub (measure_ne_top _ _)
  have pr : ∀ i, price (¬IsShared (orthGraph y) (z i)) = 180000 + 80000 * (if IsShared (orthGraph y) (z i) then 1 else 0) := by
    intro i; unfold price; split_ifs <;> norm_num
  have cnt : ({v ∈ Sh (orthGraph y) | v ∈ Set.range z}.card : ℝ) = ∑ i, if IsShared (orthGraph y) (z i) then (1 : ℝ) else 0 := by
    have : {v ∈ Sh (orthGraph y) | v ∈ Set.range z} = (Finset.univ.filter fun i => IsShared (orthGraph y) (z i)).map ⟨z, D.inj⟩ := by
      ext v
      simp only [Finset.mem_filter, mem_Sh, Set.mem_range, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩
    rw [this, Finset.card_map, Finset.card_filter]; push_cast; rfl
  rw [cnt, Fin.sum_univ_three]
  rw [pr, pr, pr] at T
  linarith

end deleted

end ThreeForced
