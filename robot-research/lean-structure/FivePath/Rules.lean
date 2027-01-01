import FivePath.Frame
import FivePath.Data
import OrdinaryMatching.Main

/-!
# From rays to the rules (087, sections 1 to 3)

READ THIS.  `rules_of`: an uncolourable family on `Fin 29` with exactly the bases of `list33` gives a graph with frame data that satisfies `Rules`.  Used without proof in Lean: `OrdinaryMatching.Earlier`,
`PairSearch`, `LinkSearch` (for 066i).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open SixResidual hiding mult
open SevenApart30
open TwelveInterior hiding pos
open TwoHighStars (sharedMates needB)
open EndPrices (IsShared)
open OrdinaryMatching (mem_adj Covered PairSearch LinkSearch)

namespace FivePath

open Place

/-! ### 1. Counting in the twelve bases -/

section
variable {G : SimpleGraph (Fin 29)} (hb : bases G = list33.toFinset)
include hb

theorem mem_list {t : Finset (Fin 29)} : t ∈ bases G ↔ t ∈ list33 := by rw [hb, List.mem_toFinset]

theorem mul_num (v : Fin 29) : mul G v = num v := by
  unfold mul SixResidual.times num
  rw [hb, ← List.toFinset_card_of_nodup (list_nodup.filter _)]
  congr 1; ext t; simp

theorem card_twelve : (bases G).card = 12 := by rw [hb, List.toFinset_card_of_nodup list_nodup, list_length]

theorem baseF : ({0, 1, 2} : Finset (Fin 29)) ∈ bases G := (mem_list hb).2 (by simp [list33])
theorem baseU : ({0, 3, 4} : Finset (Fin 29)) ∈ bases G := (mem_list hb).2 (by simp [list33])
theorem baseV : ({1, 5, 6} : Finset (Fin 29)) ∈ bases G := (mem_list hb).2 (by simp [list33])
theorem baseA : ({3, 7, 8} : Finset (Fin 29)) ∈ bases G := (mem_list hb).2 (by simp [list33])
theorem baseB : ({5, 9, 10} : Finset (Fin 29)) ∈ bases G := (mem_list hb).2 (by simp [list33])

theorem two_mates {a b c : Fin 29} {s t : Finset (Fin 29)} (hs : s ∈ bases G) (ht : t ∈ bases G) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (ct : c ∈ t) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hb2 : num b = 2) (hc2 : num c = 2) : 2 ≤ sharedMates G a := by
  rw [← Finset.card_pair bc]
  unfold sharedMates
  refine Finset.card_le_card fun w hw => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  · exact ⟨mem_adj hs as bs ab, ⟨s, hs, as, bs⟩, by rw [mul_num hb, hb2]⟩
  · exact ⟨mem_adj ht at' ct ac, ⟨t, ht, at', ct⟩, by rw [mul_num hb, hc2]⟩

/-- **`x` and `y` have two ordinary mates each.** -/
theorem mates_xy : 2 ≤ sharedMates G 0 ∧ 2 ≤ sharedMates G 1 :=
  ⟨two_mates hb (b := 1) (c := 3) (baseF hb) (baseU hb) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
   two_mates hb (b := 0) (c := 5) (baseF hb) (baseV hb) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

variable {place : Fin 29 → Place} {l : Fin 3 → Fin 29 → ℝ} (P : Placed G place axes l)
include P

/-- **Nine bases contain no axis** (section 1). -/
theorem rest_nine : (rest G axes).card = 9 := by
  have h := P.rest_card
  rw [card_twelve hb, Fin.sum_univ_three, mul_num hb, mul_num hb, mul_num hb] at h
  have : num (axes 0) = 2 ∧ num (axes 1) = 2 ∧ num (axes 2) = 1 := by decide +kernel
  omega

/-- **`9 - sᵢ` bases are untouched at the axis `i`** (section 1). -/
theorem untouched_nine (i : Fin 3) : (sides G place axes i).card + (free G (axes i)).card = 9 := by rw [free_card P i, rest_nine hb P]

/-- A ray joined to an axis, and no axis itself, is in its plane. -/
theorem in_plane {i : Fin 3} {v : Fin 29} (a : G.Adj (axes i) v) (n : ∀ j, v ≠ axes j) : ∃ s, place v = plane i s :=
  ((P.axis_adj i v).1 a).resolve_left fun ⟨j, _, h⟩ => n j h

theorem place3 : ∃ s, place 3 = plane 0 s := in_plane hb P (i := 0) (mem_adj (baseU hb) (by simp [axes]) (by simp) (by decide)) (by decide)
theorem place5 : ∃ s, place 5 = plane 1 s := in_plane hb P (i := 1) (mem_adj (baseV hb) (by simp [axes]) (by simp) (by decide)) (by decide)

omit hb P in
theorem offA : ∀ j, axes j ∉ ({3, 7, 8} : Finset (Fin 29)) := by decide
omit hb P in
theorem offB : ∀ j, axes j ∉ ({5, 9, 10} : Finset (Fin 29)) := by decide

/-- **The word of a side**: the two octants with the sign of its normal. -/
theorem word_side {t : Finset (Fin 29)} (ht : t ∈ bases G) (off : ∀ j, axes j ∉ t) {h : Fin 29} {i : Fin 3} {s : Bool} (hh : h ∈ t) (ph : place h = plane i s) : word place t = Finset.univ.filter fun q => pos q i = s := by
  ext q
  simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, pv⟩
    have vh : v ≠ h := by rintro rfl; rw [ph] at pv; cases pv
    obtain ⟨q', p', e⟩ := side_inner P ht off hh ph hv vh
    rw [pv] at p'; injection p' with p'; rw [p']; exact e
  · intro hq
    obtain ⟨a, b, ab, e⟩ : ∃ a b, a ≠ b ∧ t.erase h = {a, b} := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hh, (mem_bases.1 ht).2])
    obtain ⟨ah, ha⟩ := Finset.mem_erase.1 (e ▸ (by simp : a ∈ ({a, b} : Finset (Fin 29))))
    obtain ⟨bh, hb'⟩ := Finset.mem_erase.1 (e ▸ (by simp : b ∈ ({a, b} : Finset (Fin 29))))
    obtain ⟨qa, pa, sa⟩ := side_inner P ht off hh ph ha ah
    obtain ⟨qb, pb, sb⟩ := side_inner P ht off hh ph hb' bh
    have ne := P.inner_adj a b qa qb (mem_adj ht ha hb' ab) pa pb
    rcases two_octants i q qa qb ne (sa.trans hq.symm) (sb.trans hq.symm) with rfl | rfl
    exacts [⟨a, ha, pa⟩, ⟨b, hb', pb⟩]

omit hb P in
theorem common_octant : ∀ s s' : Bool, ∃ r : Fin 4, pos r 0 = s ∧ pos r 1 = s' := by decide

/-- **The words of `A` and `B` have a common octant** (section 2). -/
theorem meet : ∃ r, r ∈ word place {3, 7, 8} ∧ r ∈ word place {5, 9, 10} := by
  obtain ⟨s, hs⟩ := place3 hb P; obtain ⟨s', hs'⟩ := place5 hb P
  obtain ⟨r, h1, h2⟩ := common_octant s s'
  refine ⟨r, ?_, ?_⟩
  · rw [word_side hb P (baseA hb) offA (by simp) hs]; simp [h1]
  · rw [word_side hb P (baseB hb) offB (by simp) hs']; simp [h2]

/-- If this octant is 0, the words are 01 and 02. -/
theorem words_01_02 (h1 : (0 : Fin 4) ∈ word place {3, 7, 8}) (h2 : (0 : Fin 4) ∈ word place {5, 9, 10}) : word place {3, 7, 8} = {0, 1} ∧ word place {5, 9, 10} = {0, 2} := by
  obtain ⟨s, hs⟩ := place3 hb P; obtain ⟨s', hs'⟩ := place5 hb P
  rw [word_side hb P (baseA hb) offA (by simp) hs] at h1 ⊢
  rw [word_side hb P (baseB hb) offB (by simp) hs'] at h2 ⊢
  have p0 : ∀ i, pos 0 i = true := by decide
  rw [Finset.mem_filter, p0] at h1 h2
  rw [← h1.2, ← h2.2]
  constructor <;> ext q <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] <;> revert q <;> decide

/-- **`s₁, s₂ ≥ 1`**: `A` and `B` are sides. -/
theorem side_A : ({3, 7, 8} : Finset (Fin 29)) ∈ sides G place axes 0 :=
  mem_sides.2 ⟨baseA hb, offA, 3, by simp, place3 hb P⟩
theorem side_B : ({5, 9, 10} : Finset (Fin 29)) ∈ sides G place axes 1 :=
  mem_sides.2 ⟨baseB hb, offB, 5, by simp, place5 hb P⟩

omit hb P in
theorem axF : ∀ j, axes j ∈ ({0, 1, 2} : Finset (Fin 29)) := by decide

/-- **`s₃ ≥ 1`**: the extra neighbour of the private ray `z` is on a side in its plane. -/
theorem side_z (h : 1 ≤ extraDeg G 2) : 1 ≤ (sides G place axes 2).card := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 h
  obtain ⟨-, a, n⟩ := Finset.mem_filter.1 hw
  have wj : ∀ j, w ≠ axes j := fun j e => n ⟨_, baseF hb, by simp, by rw [e]; exact axF j⟩
  obtain ⟨s, hs⟩ := in_plane hb P (i := 2) a wj
  obtain ⟨t, ht, wt⟩ := covered w
  have ht := (mem_list hb).2 ht
  refine Finset.card_pos.2 ⟨t, mem_sides.2 ⟨ht, fun j hj => ?_, w, wt, s, hs⟩⟩
  have b := mem_adj ht hj wt (wj j).symm
  obtain ⟨s', hs'⟩ := in_plane hb P b wj
  rw [hs] at hs'; injection hs' with e
  subst e; exact n ⟨t, ht, hj, wt⟩

/-- A free normal in the plane of `x` or `y` is an extra neighbour. -/
theorem extra_normal {v : Fin 29} {i : Fin 3} {s : Bool} (i2 : i ≠ 2) (pv : place v = plane i s) (n : v ∉ old) : Extra G (axes i) v := by
  refine ⟨(P.axis_adj i v).2 (Or.inr ⟨s, pv⟩), ?_⟩
  rintro ⟨t, ht, h1, h2⟩
  have vj : ∀ j, v ≠ axes j := fun j e => by rw [(P.axis_iff j v).2 e] at pv; cases pv
  rcases near i v (List.any_eq_true.2 ⟨t, (mem_list hb).1 ht, by simp [h1, h2]⟩) with h | ⟨j, h⟩
  exacts [n h, vj j h]

/-- **No other perpendicular pair lies in a coordinate plane** (section 1): a free normal has no partner in its plane, that of `z` included. -/
theorem free_unpaired {v : Fin 29} {i : Fin 3} {s : Bool} (pv : place v = plane i s) (n : v ∉ old) : Unpaired G place i v := by
  refine ⟨⟨s, pv⟩, fun w s' a pw => ?_⟩
  have ht := triangle ((P.axis_adj i v).2 (Or.inr ⟨s, pv⟩)) ((P.axis_adj i w).2 (Or.inr ⟨s', pw⟩)) a
  rcases near i v (List.any_eq_true.2 ⟨_, (mem_list hb).1 ht, by simp⟩) with h | ⟨j, h⟩
  · exact n h
  · rw [(P.axis_iff j v).2 h] at pv; cases pv

end

/-- **The group of a free normal**: at most `5 - sᵢ` (section 3). -/
theorem Rules.free_group {G : SimpleGraph (Fin 29)} {place : Fin 29 → Place} {l : Fin 3 → Fin 29 → ℝ} (R : Rules G place l) {v : Fin 29} {i : Fin 3} {s : Bool} (pv : place v = plane i s) (n : v ∉ old) :
    (Finset.filter (fun t => ∃ w ∈ t, G.Adj v w) (free G (axes i))).card + (sides G place axes i).card ≤ 5 := by
  have h : (Finset.filter (fun t => ∃ w ∈ t, G.Adj v w) (free G (axes i))).card + 4 ≤ (free G (axes i)).card := by convert (R.groups i).unpaired v (free_unpaired R.pattern R.placed pv n)
  have := untouched_nine R.pattern R.placed i
  omega

/-! ### 2. The rules -/

section
variable {y : Fin 29 → E} (K : IsKS y) (hb : bases (orthGraph y) = list33.toFinset)
include K hb

theorem cov : Covered y := ⟨K, by simp, card_twelve hb, fun v => by obtain ⟨t, ht, h⟩ := covered v; exact ⟨t, (mem_list hb).2 ht, h⟩⟩

/-- **The hand part of 087**: the middle base of the path is a frame that satisfies the rules. -/
theorem rules_of (A : OrdinaryMatching.Earlier) (H : PairSearch) (L : LinkSearch) : ∃ (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ), Rules (orthGraph y) place l := by
  have S := cov K hb
  have F := OrdinaryMatching.flat12 A S
  have M := OrdinaryMatching.ordinaryMatching A H L y S
  have hN := OrdinaryMatching.needed A.twelve S
  have h12 := card_twelve hb
  have h30 : Fintype.card (Fin 29) ≤ 30 := by simp
  -- the frame
  have adjF := (mem_bases.1 (baseF hb)).1
  have o01 := (adjF 0 (by simp) 1 (by simp) (by decide)).2; have o02 := (adjF 0 (by simp) 2 (by simp) (by decide)).2; have o12 := (adjF 1 (by simp) 2 (by simp) (by decide)).2
  have h0 : ∀ i, y (axes i) ≠ 0 := fun i => K.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪y (axes i), y (axes j)⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o01
      | exact o02
      | exact o12
      | (rw [real_inner_comm]; first | exact o01 | exact o02 | exact o12)
  have hx := ks_rays K
  obtain ⟨e, he, hp, w1, w2⟩ : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine y (e i) (axes i)) ∧ (0 : Fin 4) ∈ word (placeOf y e) {3, 7, 8} ∧ (0 : Fin 4) ∈ word (placeOf y e) {5, 9, 10} := by
    have he := unit_orthonormal h0 ho
    have hp : ∀ i, OnLine y (unit (fun i => y (axes i)) i) (axes i) := fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩
    obtain ⟨r, h1, h2⟩ := meet hb (placed_of hx he hp)
    obtain ⟨e', he', hp', k⟩ := reframe K.ne_zero he hp r
    simp only [word, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨a, ha, pa⟩ := h1; obtain ⟨b, hb', pb⟩ := h2
    exact ⟨e', he', hp', by simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨a, ha, k a pa⟩, by simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, hb', k b pb⟩⟩
  have P := placed_of hx he hp
  obtain ⟨wA, wB⟩ := words_01_02 hb P w1 w2
  have L6 : ∀ v, load (orthGraph y) v + mul (orthGraph y) v ≤ 6 := fun v => by have := A.six y K h30 v; rw [h12] at this; omega
  have f6 : ∀ v, 6 ≤ (free (orthGraph y) v).card := fun v => by
    have := SixUntouched.free_card_eq ⟨K.ne_zero, K.not_parallel⟩ v; have := L6 v; omega
  have pe : ∀ v, mul (orthGraph y) v = 1 → 1 ≤ extraDeg (orthGraph y) v := fun v hv => by
    obtain ⟨w, hw⟩ := private_extra hN K hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  have shared : ∀ v, mul (orthGraph y) v = 2 → IsShared (orthGraph y) v := fun v hv => OrdinaryMatching.shared_iff.2 hv.ge
  refine ⟨placeOf y e, logOf y e, ⟨P, hb, fun i => ⟨?_, ?_⟩, fun v i s i2 pv n => ?_, fun q i => ?_, wA, wB, fun i => groups_of hx he hp K i ((Nat.le_succ 5).trans (f6 _)),
    fun i a b s s' ha hb hab q q' => ThreeWings.spread K he hp i ha hb hab q q', ThreeWings.axes_bound K he hp, fun t ht => ?_, pe,
    fun v hv hz => TwoHighStars.ordinary_extra K hN (by omega) hz, fun v hv hz => ?_, L6, fun v w a => ?_, fun t ht => ?_, fun v w a hv hw => ?_⟩⟩
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact Finset.card_pos.2 ⟨_, side_A hb P⟩
    · exact Finset.card_pos.2 ⟨_, side_B hb P⟩
    · exact side_z hb P (pe 2 (by rw [mul_num hb]; decide +kernel))
  · have := untouched_nine hb P i; have := f6 (axes i); omega
  · -- a free normal in two bases would be an extra ordinary neighbour of `x` or `y`
    by_contra h1
    have h2 : mul (orthGraph y) v = 2 := by have := num_range v; rw [mul_num hb] at h1 ⊢; omega
    have xi : mul (orthGraph y) (axes i) = 2 ∧ 2 ≤ sharedMates (orthGraph y) (axes i) := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨by rw [mul_num hb]; decide +kernel, (mates_xy hb).1⟩
      · exact ⟨by rw [mul_num hb]; decide +kernel, (mates_xy hb).2⟩
    have s := (M.2 (axes i) v (shared _ xi.1) (shared _ h2) (OrdinaryMatching.partner_extra.2 (extra_normal hb P i2 pv n))).1
    have z := xi.2; rw [← OrdinaryMatching.zz_eq] at z
    rcases s with s | s <;> omega
  · obtain ⟨t, h1, h2, h3, h4⟩ := repair P (TwoThreefold.unc K) q i
    refine ⟨t, h1, h2, h3, ?_⟩
    simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨v, hv, pv⟩; exact h4 v hv pv
  · have := TwoHighStars.degree_bound A.interiors K h30 ht; simp only [Fintype.card_fin] at this; omega
  · rw [← OrdinaryMatching.mm_eq]; exact OrdinaryMatching.two_extra F A S.order (shared v hv) (by rw [OrdinaryMatching.zz_eq]; exact hz)
  · have := pair_load_bound K a.1 a.2; rw [h12] at this; omega
  · have := TwoHighStars.rule_B K ht; rw [h12] at this; omega
  · obtain ⟨s1, s2⟩ := M.2 v w (shared v hv) (shared w hw) (OrdinaryMatching.partner_extra.2 a)
    rw [OrdinaryMatching.load_kk F, OrdinaryMatching.load_kk F]
    unfold OrdinaryMatching.SmallEnd at s1 s2; unfold EndPrices.kk; omega

end

end FivePath
