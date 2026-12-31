import LastPattern.Nine
import ManyMates.Main
import TwoMoreLines.High

/-!
# The numbers of line 4, and a base with at most one interior base (056j, sections 1 to 3)

`Named.one_only`: `y` is at a right angle to at most one of `a, b, c, d, e`.  `Named.loss`: the inequality of 040d with the costs of
the four centres.  `exists_frame`: for one of the two directions of the path, `y` is at a right angle to one of `a, b, c`,
`m(y) ≥ 2`, and `k(a) + k(b) + m(c) + q(c) ≥ 9`, so at most one base is interior for the frame `{a, b, c}`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open ThreeLoose (numExtra)
open EndpointCaps (Sh mem_Sh)
open TwoMoreLines
open ManyMates (rr Tri Flat11)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {a b c d e y : V}

local notation "𝔾" => orthGraph x

namespace Named

/-- **At most one of the five rays of the two bases is at a right angle to `y`.** -/
theorem one_only (N : Named x a b c d e y) (hN : NoSquare 𝔾) {u v : V} (hu : u ∈ ({a, b, c, d, e} : Finset V))
    (hv : v ∈ ({a, b, c, d, e} : Finset V)) (huv : u ≠ v) (yu : (𝔾).Adj y u) (yv : (𝔾).Adj y v) : False := by
  have nB : y ∉ ({a, b, c} : Finset V) := fun h => (N.iso _ N.B h).1 (by simp)
  have nD : y ∉ ({b, d, e} : Finset V) := fun h => (N.iso _ N.D h).2.2 (by simp)
  by_cases h1 : u ∈ ({a, b, c} : Finset V) ∧ v ∈ ({a, b, c} : Finset V)
  · exact nB (mem_of_two hN N.B h1.1 h1.2 huv yu yv)
  by_cases h2 : u ∈ ({b, d, e} : Finset V) ∧ v ∈ ({b, d, e} : Finset V)
  · exact nD (mem_of_two hN N.D h2.1 h2.2 huv yu yv)
  have hb : ∀ w ∈ ({a, b, c, d, e} : Finset V), w ≠ b → (𝔾).Adj b w := by
    intro w hw hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [N.ab.symm, absurd rfl hwb, N.bc, N.bd, N.be]
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 hu hv
  refine hN y b u v N.hyb huv yu yv (hb u (by simpa using hu) ?_) (hb v (by simpa using hv) ?_) <;> rintro rfl <;> tauto

/-- `y` is in no base with one of the five. -/
theorem y_apart (N : Named x a b c d e y) (hf : Flat 𝔾) {u : V} (hu : u ∈ ({a, b, c, d, e} : Finset V)) {t : Finset V} (ht : t ∈ bases 𝔾)
    (yt : y ∈ t) : u ∉ t := by
  intro ut
  have h := N.iso t ht yt
  have g := N.gone hf (N.nine_y ht yt)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> tauto

theorem y_partner (N : Named x a b c d e y) (hf : Flat 𝔾) {u : V} (hu : u ∈ ({a, b, c, d, e} : Finset V)) (h : (𝔾).Adj y u) :
    Partner 𝔾 y u := partner_iff.2 ⟨h, fun ⟨_, ht, yt, ut⟩ => N.y_apart hf hu ht yt ut⟩

/-- **The only centre that can be an extra neighbour of one of the five is `y`.** -/
theorem partner_centre (N : Named x a b c d e y) {u w : V} (hu : u ∈ ({a, b, c, d, e} : Finset V)) (hw : IsShared 𝔾 w)
    (h : Partner 𝔾 u w) : w = y := by
  have hB : ∀ s ∈ bases 𝔾, u ∈ s → w ∉ s := fun s hs us ws => (partner_iff.1 h).2 ⟨s, hs, us, ws⟩
  have h1 := hB _ N.B
  have h2 := hB _ N.D
  by_contra hy
  have hw' : w = a ∨ w = b ∨ w = d := by have := (N.shared w).1 hw; tauto
  have wb : w ≠ b := by
    rintro rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu h1 h2; tauto
  -- `b` is at a right angle to both
  have ub : u ≠ b := by
    rintro rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; tauto
  refine h.2 ⟨b, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    exacts [N.ab, absurd rfl ub, N.bc.symm, N.bd.symm, N.be.symm]
  · rcases hw' with rfl | rfl | rfl
    exacts [N.ab, absurd rfl wb, N.bd.symm]

theorem qq_five (N : Named x a b c d e y) (hf : Flat 𝔾) {u : V} (hu : u ∈ ({a, b, c, d, e} : Finset V)) :
    qq 𝔾 u = if (𝔾).Adj y u then 1 else 0 := by
  unfold qq
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨y, ?_⟩
    ext w
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact N.partner_centre hu h2 h1
    · rintro rfl; exact ⟨partner_symm (N.y_partner hf hu h), N.sy⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hs
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have := N.partner_centre hu hs hw
    subst this; exact h hw.1.symm

theorem qq_y (N : Named x a b c d e y) (hf : Flat 𝔾) (hN : NoSquare 𝔾) :
    qq 𝔾 y = if (𝔾).Adj y a ∨ (𝔾).Adj y b ∨ (𝔾).Adj y d then 1 else 0 := by
  have hw : ∀ w, IsShared 𝔾 w → Partner 𝔾 y w → w = a ∨ w = b ∨ w = d := fun w hs h => by
    have := (N.shared w).1 hs
    rcases this with h' | h' | h' | rfl
    exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr h'), absurd rfl h.1.ne]
  unfold qq
  split_ifs with h
  · obtain ⟨u, hu, su, h5⟩ : ∃ u, (𝔾).Adj y u ∧ IsShared 𝔾 u ∧ u ∈ ({a, b, c, d, e} : Finset V) := by
      rcases h with h | h | h
      exacts [⟨a, h, N.sa, by simp⟩, ⟨b, h, N.sb, by simp⟩, ⟨d, h, N.sd, by simp⟩]
    rw [Finset.card_eq_one]
    refine ⟨u, ?_⟩
    ext w
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      refine N.one_only hN ?_ h5 hne h1.1 hu
      rcases hw w h2 h1 with rfl | rfl | rfl <;> simp
    · rintro rfl; exact ⟨N.y_partner hf h5 hu, su⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw' hs
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    rcases hw w hs hw' with rfl | rfl | rfl
    exacts [h (Or.inl hw'.1), h (Or.inr (Or.inl hw'.1)), h (Or.inr (Or.inr hw'.1))]

theorem mate_base {u w : V} (h : w ∈ mates 𝔾 u) : u ≠ w ∧ ∃ t ∈ bases 𝔾, u ∈ t ∧ w ∈ t := by
  refine ⟨(mates_adj h).ne, ?_⟩
  rcases adj_cases (mates_adj h) with p | h'
  · simp only [mates, Finset.mem_filter] at h; exact absurd p h.2.2
  · exact h'

theorem zz_a (N : Named x a b c d e y) : zz 𝔾 a = 1 := by
  unfold zz; rw [Finset.card_eq_one]; refine ⟨b, ?_⟩
  ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ne, t, ht, at', wt⟩ := mate_base h1
    rcases (N.shared w).1 h2 with rfl | rfl | rfl | rfl
    exacts [absurd rfl ne, rfl, absurd wt (N.ad t ht at'), absurd at' (N.iso t ht wt).1]
  · rintro rfl; exact ⟨mem_mates N.B (by simp) (by simp) N.ab.ne, N.sb⟩

theorem zz_b (N : Named x a b c d e y) : zz 𝔾 b = 2 := by
  unfold zz; rw [Finset.card_eq_two]; refine ⟨a, d, N.hda, ?_⟩
  ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ne, t, ht, at', wt⟩ := mate_base h1
    rcases (N.shared w).1 h2 with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, absurd rfl ne, Or.inr rfl, absurd at' (N.iso t ht wt).2.1]
  · rintro (rfl | rfl)
    exacts [⟨mem_mates N.B (by simp) (by simp) N.ab.ne', N.sa⟩, ⟨mem_mates N.D (by simp) (by simp) N.bd.ne, N.sd⟩]

theorem mates_c (N : Named x a b c d e y) (hf : Flat 𝔾) {w : V} (h : w ∈ mates 𝔾 c) : w = a ∨ w = b := by
  obtain ⟨ne, t, ht, ct, wt⟩ := mate_base h
  rw [base_eq' hf N.c_priv ht N.B ct (by simp)] at wt
  simp only [Finset.mem_insert, Finset.mem_singleton] at wt
  rcases wt with h | h | h
  exacts [Or.inl h, Or.inr h, absurd h.symm ne]

theorem zz_c (N : Named x a b c d e y) (hf : Flat 𝔾) : zz 𝔾 c = 2 := by
  unfold zz; rw [Finset.card_eq_two]; refine ⟨a, b, N.ab.ne, ?_⟩
  ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, -⟩; exact N.mates_c hf h1
  · rintro (rfl | rfl)
    exacts [⟨mem_mates N.B (by simp) (by simp) N.ac.ne', N.sa⟩, ⟨mem_mates N.B (by simp) (by simp) N.bc.ne', N.sb⟩]

theorem zz_y (N : Named x a b c d e y) : zz 𝔾 y = 0 := by
  unfold zz; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w h1 h2
  obtain ⟨ne, t, ht, at', wt⟩ := mate_base h1
  have := N.iso t ht at'
  rcases (N.shared w).1 h2 with rfl | rfl | rfl | rfl
  exacts [this.1 wt, this.2.1 wt, this.2.2 wt, ne rfl]

/-- **Inequality (1)**, with `C = m(c) + q(c)`, `H = m(e) + q(e)`. -/
theorem ineq_one (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) :
    numExtra 𝔾 + mm 𝔾 y ≤ 31 + (mm 𝔾 b + qq 𝔾 b) + (mm 𝔾 c + qq 𝔾 c) + (mm 𝔾 e + qq 𝔾 e) := by
  have h := N.count S H
  have h2 : ({v ∈ partners 𝔾 y | v ∈ ({b, c, e} : Finset V)} : Finset V).card ≤ qq 𝔾 b + qq 𝔾 c + qq 𝔾 e := by
    rw [N.qq_five S.flat (by simp), N.qq_five S.flat (by simp), N.qq_five S.flat (by simp)]
    have hs : ({v ∈ partners 𝔾 y | v ∈ ({b, c, e} : Finset V)} : Finset V) ⊆
        (if (𝔾).Adj y b then {b} else ∅) ∪ ((if (𝔾).Adj y c then {c} else ∅) ∪ if (𝔾).Adj y e then {e} else ∅) := by
      intro v hv
      simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hv
      have := hv.1.1
      rcases hv.2 with rfl | rfl | rfl <;> simp [this]
    refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := Finset.card_union_le (if (𝔾).Adj y c then ({c} : Finset V) else ∅) (if (𝔾).Adj y e then ({e} : Finset V) else ∅)
    have k : ∀ v, (if (𝔾).Adj y v then ({v} : Finset V) else ∅).card = if (𝔾).Adj y v then 1 else 0 := fun v => by
      split_ifs <;> simp
    rw [k, k] at h1
    rw [k]; omega
  omega

/-! ### The inequality of 040d -/

theorem no_tri (N : Named x a b c d e y) (v : V) : ¬Tri x v := by
  rintro ⟨t, ht, -, hall⟩
  have hc := (mem_bases.1 ht).card_eq
  by_cases yt : y ∈ t
  · have : t ⊆ {y} := fun u hu => by
      have h := N.iso t ht yt
      rcases (N.shared u).1 (hall u hu) with rfl | rfl | rfl | rfl
      exacts [absurd hu h.1, absurd hu h.2.1, absurd hu h.2.2, by simp]
    have := Finset.card_le_card this; rw [Finset.card_singleton] at this; omega
  · have h3 : t ⊆ {a, b, d} := fun u hu => by
      rcases (N.shared u).1 (hall u hu) with rfl | rfl | rfl | rfl
      exacts [by simp, by simp, by simp, absurd hu yt]
    have h4 : t = {a, b, d} := Finset.eq_of_subset_of_card_le h3 (by rw [hc]; exact Finset.card_le_three)
    exact N.ad t ht (h4 ▸ by simp) (h4 ▸ by simp)

theorem flat11 (S : Covered11 x) : Flat11 x := ⟨S.ks, S.flat, S.eleven⟩

theorem Sh_eq (N : Named x a b c d e y) : Sh 𝔾 = {a, b, d, y} := by
  ext u; rw [mem_Sh, N.shared]; simp

theorem sum_Sh (N : Named x a b c d e y) {M : Type} [AddCommMonoid M] (g : V → M) : ∑ u ∈ Sh 𝔾, g u = g a + (g b + (g d + g y)) := by
  rw [N.Sh_eq, Finset.sum_insert (by simp [N.ab.ne, N.hda, N.hya.symm]), Finset.sum_insert (by simp [N.bd.ne, N.hyb.symm]),
    Finset.sum_pair N.hyd.symm]

/-- **Inequality (2)**, before the baselines: `rr` is the cost of a centre with the addition 8580 for `k ≤ 2`. -/
theorem loss (N : Named x a b c d e y) (S : Covered11 x) :
    (10 : ℝ) ^ 7 ≤ 5843775 + 73990 * numExtra 𝔾 + (rr x a + rr x b + rr x d + rr x y) - 88940 * (TurnsHarmonic.lack 𝔾 : ℝ) := by
  have hz : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 3 := fun v hv => by
    rcases (N.shared v).1 hv with rfl | rfl | rfl | rfl
    · rw [N.zz_a]; norm_num
    · rw [N.zz_b]; norm_num
    · rw [N.symm.zz_a]; norm_num
    · rw [N.zz_y]; norm_num
  have h4 : (Sh 𝔾).card = 4 := by
    have := N.sum_Sh (M := ℕ) fun _ => 1
    simpa using this
  have hr : numPrivate 𝔾 = 25 := by
    have h := (counts S.flat).2
    have e : numShared 𝔾 = (Sh 𝔾).card := rfl
    rw [S.eleven, e, h4] at h; omega
  have h := ManyMates.count_main (flat11 S) (ManyMates.localBounds' TwoMoreLines.privateRest) hz hr h4 le_rfl
  rw [N.sum_Sh, N.sum_Sh, N.zz_a, N.zz_b, N.symm.zz_a, N.zz_y] at h
  push_cast at h
  linarith

theorem extra_ge (N : Named x a b c d e y) (S : Covered11 x) : 34 ≤ numExtra 𝔾 := by
  by_contra hlt
  have h := N.loss S
  have h1 : (numExtra 𝔾 : ℝ) ≤ 33 := by exact_mod_cast (by omega : numExtra 𝔾 ≤ 33)
  have F := flat11 S
  have rb := (ManyMates.rr_two F N.sb N.zz_b (N.no_tri b)).1
  have ra := ManyMates.rr_one F N.sa N.zz_a
  have rd := ManyMates.rr_one F N.sd N.symm.zz_a
  have ry := (ManyMates.rr_zero F N.sy N.zz_y).1
  have hl : (0 : ℝ) ≤ TurnsHarmonic.lack 𝔾 := Nat.cast_nonneg _
  have qa := N.qq_five S.flat (u := a) (by simp)
  have qd := N.qq_five S.flat (u := d) (by simp)
  by_cases k : (𝔾).Adj y a
  · have : ¬(𝔾).Adj y d := fun k' => N.one_only S.square (by simp) (by simp) N.hda k k'
    rw [ite_eq_right this] at qd
    linarith [ra.1, rd.2 qd]
  · rw [ite_eq_right k] at qa
    linarith [ra.2 qa, rd.1]

/-! ### Costs with few extra neighbours -/

theorem rr_end (hv : zz 𝔾 a = 1) (ht : ¬Tri x a) (hq : qq 𝔾 a = 0) : (kk 𝔾 a ≤ 2 → rr x a ≤ 322210) ∧ (kk 𝔾 a ≤ 1 → rr x a ≤ 205729) := by
  unfold rr ManyMates.rv ManyMates.capV
  rw [ite_eq_right ht, ite_eq_right (by omega), hv, hq]
  unfold kk; rw [hv, hq]
  generalize mm 𝔾 a = m
  constructor <;> intro h
  · have : m ≤ 1 := by omega
    interval_cases m <;> norm_num [ManyMates.capC, MarkedComparisons.capC, MarkedComparisons.pay]
  · have : m = 0 := by omega
    subst this; norm_num [ManyMates.capC, MarkedComparisons.capC, MarkedComparisons.pay]

theorem rr_iso (hv : zz 𝔾 y = 0) (ht : ¬Tri x y) (hq : qq 𝔾 y ≤ mm 𝔾 y) : (mm 𝔾 y ≤ 1 → rr x y ≤ 186885) ∧
    (mm 𝔾 y = 2 → qq 𝔾 y = 0 → rr x y ≤ 324840) ∧ (mm 𝔾 y = 2 → qq 𝔾 y = 1 → rr x y ≤ 319935) := by
  unfold rr ManyMates.rv ManyMates.capV
  rw [ite_eq_right ht, ite_eq_right (by omega), hv]
  unfold kk; rw [hv]
  generalize mm 𝔾 y = m at *
  generalize qq 𝔾 y = q at *
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have : q ≤ 1 := by omega
    interval_cases m <;> interval_cases q <;> first
      | omega
      | norm_num [ManyMates.capC, MarkedComparisons.capC, MarkedComparisons.pay]
  · rintro rfl rfl; norm_num [ManyMates.capC, MarkedComparisons.capC, MarkedComparisons.pay]
  · rintro rfl rfl; norm_num [ManyMates.capC, MarkedComparisons.capC, MarkedComparisons.pay]

/-! ### Section 3 -/

/-- If `y` is at a right angle neither to `a` nor to `b`, the private ray `c` has at most two extra neighbours. -/
theorem mm_c_le (N : Named x a b c d e y) (S : Covered11 x) (h1 : ¬(𝔾).Adj y a) (h2 : ¬(𝔾).Adj y b) : mm 𝔾 c ≤ 2 := by
  by_contra h
  have hz := N.zz_c S.flat
  obtain ⟨u, hu, hy⟩ := centre_near_mate S N.c_priv (by omega) (by omega) N.sy
  rcases N.mates_c S.flat hu with rfl | rfl
  exacts [h1 hy, h2 hy]

/-- If `y` is at a right angle to none of the five, then `k(b) ≤ 3`: Rule V at equality would give a private mate `h` of `y` with the only
extra neighbour `b`, and `target_count` forbids that `b` has the mate `a` in two bases. -/
theorem kk_b_le (N : Named x a b c d e y) (S : Covered11 x) (h0 : ∀ u ∈ ({a, b, c, d, e} : Finset V), ¬(𝔾).Adj y u) : kk 𝔾 b ≤ 3 := by
  have R := S.rules
  have h4 := R.centre b N.sb
  by_contra hlt
  rcases R.ruleV b y N.sy N.hyb.symm (by rw [ite_eq_left N.sb]; omega) with h | ⟨h, hh, bh⟩ | ⟨h, hh, yh⟩
  · exact h0 b (by simp) h.symm
  · obtain ⟨-, t, ht, yt, h't⟩ := mate_base hh
    have h5 : h ∉ ({a, b, c, d, e} : Finset V) := fun k => N.y_apart S.flat k ht yt h't
    have hs : ¬IsShared 𝔾 h := fun k => by
      rcases (N.shared h).1 k with rfl | rfl | rfl | rfl
      exacts [h5 (by simp), h5 (by simp), h5 (by simp), (mates_adj hh).ne rfl]
    have p : Partner 𝔾 b h := partner_iff.2 ⟨bh, fun ⟨s, hs', bs, hs''⟩ => by
      rcases third S.flat N.B N.D hs' (u := b) (by simp) (by simp) bs N.BD with rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'' h5 <;> tauto⟩
    have h2 := R.pair b h p
    have z1 : 1 ≤ zz 𝔾 h := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨mates_symm hh, N.sy⟩⟩
    have q1 : 1 ≤ qq 𝔾 h := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨by simpa [partners] using partner_symm p, N.sb⟩⟩
    have m1 : 1 ≤ mm 𝔾 h := Finset.card_pos.2 ⟨b, by simpa [partners] using partner_symm p⟩
    have hm1 : mm 𝔾 h = 1 := by unfold kk at *; omega
    have := target_count S.ks (c := a) (by rw [numBases_eq S.flat, ite_eq_right hs]) hm1 (partner_symm p) N.ab.symm (fun e => hs (e ▸ N.sa))
    rw [numBases_eq S.flat, ite_eq_left N.sa, S.eleven] at this
    omega
  · obtain ⟨-, t, ht, bt, h't⟩ := mate_base hh
    refine h0 h ?_ yh
    rcases third S.flat N.B N.D ht (u := b) (by simp) (by simp) bt N.BD with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h't ⊢ <;> tauto

/-- **`y` is at a right angle to one of the five.** -/
theorem exists_near (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) :
    ∃ u ∈ ({a, b, c, d, e} : Finset V), (𝔾).Adj y u := by
  by_contra hn
  push Not at hn
  have na := hn a (by simp); have nb := hn b (by simp); have nc := hn c (by simp); have nd := hn d (by simp); have ne := hn e (by simp)
  have q : ∀ u ∈ ({a, b, c, d, e} : Finset V), qq 𝔾 u = 0 := fun u hu => by rw [N.qq_five S.flat hu, ite_eq_right (hn u hu)]
  have qa := q a (by simp); have qb := q b (by simp); have qc := q c (by simp); have qd := q d (by simp); have qe := q e (by simp)
  have qy : qq 𝔾 y = 0 := by rw [N.qq_y S.flat S.square, ite_eq_right (by tauto)]
  have h1 := N.ineq_one S H
  have hc := N.mm_c_le S na nb
  have he := N.symm.mm_c_le S nd nb
  have hb := N.kk_b_le S hn
  have zb := N.zz_b
  have h34 := N.extra_ge S
  have hL := N.loss S
  have F := flat11 S
  have rb := (ManyMates.rr_two F N.sb N.zz_b (N.no_tri b)).2 qb
  have ra := (ManyMates.rr_one F N.sa N.zz_a).2 qa
  have rd := (ManyMates.rr_one F N.sd N.symm.zz_a).2 qd
  have ry := rr_iso N.zz_y (N.no_tri y) (by omega)
  have hl : (0 : ℝ) ≤ TurnsHarmonic.lack 𝔾 := Nat.cast_nonneg _
  unfold kk at hb
  by_cases hm : mm 𝔾 y ≤ 1
  · have : (numExtra 𝔾 : ℝ) ≤ 36 := by exact_mod_cast (by omega : numExtra 𝔾 ≤ 36)
    linarith [ry.1 hm]
  · have : (numExtra 𝔾 : ℝ) ≤ 34 := by exact_mod_cast (by omega : numExtra 𝔾 ≤ 34)
    linarith [ry.2.1 (by omega) qy]

/-- **`m(y) ≥ 2`**: otherwise a colouring by 027c with one shared ray `s` of `{a,b,c}` at 1, then `y` at 1. -/
theorem two_le_mm (N : Named x a b c d e y) (S : Covered11 x) {u s : V} (hu : u ∈ ({a, b, c} : Finset V)) (yu : (𝔾).Adj y u)
    (hs : s = a ∨ s = b) (hsu : (𝔾).Adj s u) : 2 ≤ mm 𝔾 y := by
  by_contra hlt
  have u5 : u ∈ ({a, b, c, d, e} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have only : ∀ w, Partner 𝔾 y w → w = u := fun w hw =>
    Finset.card_le_one.1 (show (partners 𝔾 y).card ≤ 1 from by unfold mm at hlt; omega) w (by simpa [partners] using hw) u
      (by simpa [partners] using N.y_partner S.flat u5 yu)
  have ss : IsShared 𝔾 s := by rcases hs with rfl | rfl; exacts [N.sa, N.sb]
  have s5 : s ∈ ({a, b, c, d, e} : Finset V) := by rcases hs with rfl | rfl <;> simp
  -- the bases without `s` and without `y`
  let T := (bases 𝔾).filter fun t => s ∉ t ∧ y ∉ t
  have hT : T.card ≤ 8 := by
    have h2 : (bases 𝔾).filter (fun t => ¬(s ∉ t ∧ y ∉ t)) = SharedWinner.basesAt (bases 𝔾) s ∪ SharedWinner.basesAt (bases 𝔾) y := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union, mem_basesAt]; tauto
    have h3 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => s ∉ t ∧ y ∉ t)
    have b1 := numBases_eq S.flat (v := s); rw [ite_eq_left ss] at b1
    have b2 := numBases_eq S.flat (v := y); rw [ite_eq_left N.sy] at b2
    rw [h2, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun t k1 k2 =>
      N.y_apart S.flat s5 (mem_basesAt.1 k1).1 (mem_basesAt.1 k2).2 (mem_basesAt.1 k1).2), S.eleven] at h3
    unfold numBases at b1 b2
    show (Finset.filter _ _).card ≤ 8
    omega
  obtain ⟨C, c1, c2, c3⟩ := NineRequired.exists_choice (F := T) (isRays S.ks) (v := s)
    (fun t ht => ⟨isBase_of (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2.1⟩) hT
  have uC : u ∉ C := fun k => c1 s c2 u k hsu.1 hsu.2
  -- take away the mates of `y`, add `y`
  let C' : Set V := {v | v = y ∨ (v ∈ C ∧ v ∉ mates 𝔾 y)}
  have key : ∀ v ∈ C, v ∉ mates 𝔾 y → y ≠ v → ⟪x y, x v⟫_ℝ ≠ 0 := fun v hv hm hne ho => by
    rcases adj_cases (G := 𝔾) (a := y) (b := v) ⟨hne, ho⟩ with q | ⟨t, ht, yt, vt⟩
    · exact uC (only v q ▸ hv)
    · exact hm (mem_mates ht yt vt hne)
  obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := S.ks.uncolourable C' (by
    rintro v (rfl | ⟨h1, h1'⟩) w (rfl | ⟨h2, h2'⟩) hvw
    · exact absurd rfl hvw
    · exact key w h2 h2' hvw
    · exact fun ho => key v h1 h1' hvw.symm (by rwa [real_inner_comm] at ho)
    · exact c1 v h1 w h2 hvw)
  have ht : ({p, q, r} : Finset V) ∈ bases 𝔾 := base_of ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩
  have hmiss : ∀ b ∈ ({p, q, r} : Finset V), b ∉ C' := by simp [n1, n2, n3]
  by_cases k2 : y ∈ ({p, q, r} : Finset V)
  · exact hmiss y k2 (Or.inl rfl)
  -- a mate of `y` lies in no other base
  have priv : ∀ v ∈ ({p, q, r} : Finset V), v ∉ mates 𝔾 y := fun v hv hm => by
    obtain ⟨ne, t, t1, yt, vt⟩ := mate_base hm
    have hv' : ¬IsShared 𝔾 v := fun k => by
      have := N.iso t t1 yt
      rcases (N.shared v).1 k with rfl | rfl | rfl | rfl
      exacts [this.1 vt, this.2.1 vt, this.2.2 vt, ne rfl]
    exact k2 (base_eq' S.flat hv' t1 ht vt hv ▸ yt)
  by_cases k1 : s ∈ ({p, q, r} : Finset V)
  · exact hmiss s k1 (Or.inr ⟨c2, priv s k1⟩)
  · obtain ⟨v, b1, b2⟩ := c3 _ (Finset.mem_filter.2 ⟨ht, k1, k2⟩)
    exact hmiss v b1 (Or.inr ⟨b2, priv v b1⟩)

/-- One of the first three. -/
theorem two_le_mm' (N : Named x a b c d e y) (S : Covered11 x) (h : (𝔾).Adj y a ∨ (𝔾).Adj y b ∨ (𝔾).Adj y c) : 2 ≤ mm 𝔾 y := by
  rcases h with h | h | h
  exacts [N.two_le_mm S (by simp) h (Or.inr rfl) N.ab.symm, N.two_le_mm S (by simp) h (Or.inl rfl) N.ab,
    N.two_le_mm S (by simp) h (Or.inl rfl) N.ac]

/-- `y` is at a right angle to `a`: at most one interior base. -/
theorem frame_a (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) (h : (𝔾).Adj y a) :
    9 ≤ kk 𝔾 a + kk 𝔾 b + (mm 𝔾 c + qq 𝔾 c) := by
  have no : ∀ u ∈ ({b, c, d, e} : Finset V), u ≠ a → ¬(𝔾).Adj y u := fun u hu hne k =>
    N.one_only S.square (u := u) (v := a) (Finset.mem_insert_of_mem hu) (by simp) hne k h
  have nb := no b (by simp) N.ab.ne'; have nc := no c (by simp) N.ac.ne'; have nd := no d (by simp) N.hda.symm
  have ne := no e (by simp) N.hae.symm
  have qa : qq 𝔾 a = 1 := by rw [N.qq_five S.flat (by simp), ite_eq_left h]
  have qb : qq 𝔾 b = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nb]
  have qc : qq 𝔾 c = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nc]
  have qd : qq 𝔾 d = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nd]
  have qe : qq 𝔾 e = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right ne]
  have qy : qq 𝔾 y = 1 := by rw [N.qq_y S.flat S.square, ite_eq_left (by tauto)]
  have ma : 1 ≤ mm 𝔾 a := Finset.card_pos.2 ⟨y, by simpa [partners] using partner_symm (N.y_partner S.flat (by simp) h)⟩
  have h1 := N.ineq_one S H
  have he := N.symm.mm_c_le S nd nb
  have my := N.two_le_mm' S (Or.inl h)
  have za := N.zz_a; have zb := N.zz_b
  have h34 := N.extra_ge S
  have hL := N.loss S
  have F := flat11 S
  have rb := (ManyMates.rr_two F N.sb N.zz_b (N.no_tri b)).2 qb
  have ra := (ManyMates.rr_one F N.sa N.zz_a).1
  have rd := (ManyMates.rr_one F N.sd N.symm.zz_a).2 qd
  have ry := (rr_iso N.zz_y (N.no_tri y) (by omega)).2.2
  have hl : (0 : ℝ) ≤ TurnsHarmonic.lack 𝔾 := Nat.cast_nonneg _
  unfold kk
  by_contra hlt
  have : (numExtra 𝔾 : ℝ) ≤ 34 := by exact_mod_cast (by omega : numExtra 𝔾 ≤ 34)
  linarith [ry (by omega) qy]

/-- `y` is at a right angle to `c`: the same. -/
theorem frame_c (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) (h : (𝔾).Adj y c) :
    9 ≤ kk 𝔾 a + kk 𝔾 b + (mm 𝔾 c + qq 𝔾 c) := by
  have no : ∀ u ∈ ({a, b, d, e} : Finset V), u ≠ c → ¬(𝔾).Adj y u := fun u hu hne k => by
    refine N.one_only S.square (u := u) (v := c) ?_ (by simp) hne k h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have na := no a (by simp) N.ac.ne; have nb := no b (by simp) N.bc.ne; have nd := no d (by simp) N.hdc
  have ne := no e (by simp) (N.hce S.flat).symm
  have qa : qq 𝔾 a = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right na]
  have qb : qq 𝔾 b = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nb]
  have qc : qq 𝔾 c = 1 := by rw [N.qq_five S.flat (by simp), ite_eq_left h]
  have qd : qq 𝔾 d = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nd]
  have qe : qq 𝔾 e = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right ne]
  have qy : qq 𝔾 y = 0 := by rw [N.qq_y S.flat S.square, ite_eq_right (by tauto)]
  have pc := partner_symm (N.y_partner S.flat (by simp) h)
  have mc : 1 ≤ mm 𝔾 c := Finset.card_pos.2 ⟨y, by simpa [partners] using pc⟩
  have h7 := S.rules.pair c y pc
  have hbk := S.rules.centre b N.sb
  have h1 := N.ineq_one S H
  have he := N.symm.mm_c_le S nd nb
  have my := N.two_le_mm' S (Or.inr (Or.inr h))
  have za := N.zz_a; have zb := N.zz_b; have zc := N.zz_c S.flat; have zy := N.zz_y
  have h34 := N.extra_ge S
  have hL := N.loss S
  have F := flat11 S
  have rb := (ManyMates.rr_two F N.sb N.zz_b (N.no_tri b)).2 qb
  have ra := (ManyMates.rr_one F N.sa N.zz_a).2 qa
  have ra' := rr_end N.zz_a (N.no_tri a) qa
  have rd := (ManyMates.rr_one F N.sd N.symm.zz_a).2 qd
  have ry := (rr_iso N.zz_y (N.no_tri y) (by omega)).2.1
  have ry' := (ManyMates.rr_zero F N.sy N.zz_y).1
  have hl : (0 : ℝ) ≤ TurnsHarmonic.lack 𝔾 := Nat.cast_nonneg _
  by_contra hlt
  have cast : ∀ n : ℕ, numExtra 𝔾 ≤ n → (numExtra 𝔾 : ℝ) ≤ n := fun n h => by exact_mod_cast h
  unfold kk at *
  by_cases h3 : 3 ≤ mm 𝔾 y
  · have hc : mm 𝔾 c ≤ 1 := by omega
    have l1 : (1 : ℝ) ≤ TurnsHarmonic.lack 𝔾 := by exact_mod_cast TurnsHarmonic.lack_one N.c_priv hc
    have := cast 34 (by omega)
    push_cast at this
    linarith
  have ry := ry (by omega) qy
  have a36 : numExtra 𝔾 ≤ 36 := by omega
  by_cases e34 : numExtra 𝔾 ≤ 34
  · have := cast 34 e34; push_cast at this; linarith
  by_cases e35 : numExtra 𝔾 ≤ 35
  · have := cast 35 e35; push_cast at this; linarith [ra'.1 (by omega)]
  · have := cast 36 a36; push_cast at this; linarith [ra'.2 (by omega)]

/-- `y` is at a right angle to `b`: for one of the two directions of the path. -/
theorem frame_b (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) (h : (𝔾).Adj y b) :
    9 ≤ kk 𝔾 a + kk 𝔾 b + (mm 𝔾 c + qq 𝔾 c) ∨ 9 ≤ kk 𝔾 d + kk 𝔾 b + (mm 𝔾 e + qq 𝔾 e) := by
  have no : ∀ u ∈ ({a, c, d, e} : Finset V), u ≠ b → ¬(𝔾).Adj y u := fun u hu hne k => by
    refine N.one_only S.square (u := u) (v := b) ?_ (by simp) hne k h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have na := no a (by simp) N.ab.ne; have nc := no c (by simp) N.bc.ne'; have nd := no d (by simp) N.bd.ne'
  have ne := no e (by simp) N.be.ne'
  have qa : qq 𝔾 a = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right na]
  have qb : qq 𝔾 b = 1 := by rw [N.qq_five S.flat (by simp), ite_eq_left h]
  have qc : qq 𝔾 c = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nc]
  have qd : qq 𝔾 d = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right nd]
  have qe : qq 𝔾 e = 0 := by rw [N.qq_five S.flat (by simp), ite_eq_right ne]
  have qy : qq 𝔾 y = 1 := by rw [N.qq_y S.flat S.square, ite_eq_left (by tauto)]
  have pb := partner_symm (N.y_partner S.flat (by simp) h)
  have mb : 1 ≤ mm 𝔾 b := Finset.card_pos.2 ⟨y, by simpa [partners] using pb⟩
  have h7 := S.rules.pair b y pb
  have hbk := S.rules.centre b N.sb
  have hck := S.rules.private_ c N.c_priv
  have hek := S.rules.private_ e N.e_priv
  have h1 := N.ineq_one S H
  have my := N.two_le_mm' S (Or.inr (Or.inl h))
  have za := N.zz_a; have zb := N.zz_b; have zc := N.zz_c S.flat; have zy := N.zz_y; have zd := N.symm.zz_a; have ze := N.symm.zz_c S.flat
  have h34 := N.extra_ge S
  have hL := N.loss S
  have F := flat11 S
  have rb := (ManyMates.rr_two F N.sb N.zz_b (N.no_tri b)).1
  have ra := (ManyMates.rr_one F N.sa N.zz_a).2 qa
  have ra' := rr_end N.zz_a (N.no_tri a) qa
  have rd := (ManyMates.rr_one F N.sd N.symm.zz_a).2 qd
  have rd' := rr_end N.symm.zz_a (N.no_tri d) qd
  have ry := (rr_iso N.zz_y (N.no_tri y) (by omega)).2.2
  have hl : (0 : ℝ) ≤ TurnsHarmonic.lack 𝔾 := Nat.cast_nonneg _
  by_contra hlt
  push Not at hlt
  have cast : ∀ n : ℕ, numExtra 𝔾 ≤ n → (numExtra 𝔾 : ℝ) ≤ n := fun n h => by exact_mod_cast h
  unfold kk at *
  have ry := ry (by omega) qy
  have a37 : numExtra 𝔾 ≤ 37 := by omega
  by_cases e34 : numExtra 𝔾 ≤ 34
  · have := cast 34 e34; push_cast at this; linarith
  by_cases e35 : numExtra 𝔾 ≤ 35
  · have := cast 35 e35; push_cast at this
    by_cases k : mm 𝔾 a ≤ 1
    · linarith [ra'.1 (by omega)]
    · linarith [rd'.1 (by omega)]
  · have := cast 37 a37; push_cast at this
    by_cases k : mm 𝔾 a = 0
    · linarith [ra'.2 (by omega)]
    · linarith [rd'.2 (by omega)]

/-- **Section 3**: a frame `{a, b, c}` with at most one interior base (`k(a) + k(b) + C ≥ 9`), at a right angle to `y`. -/
theorem exists_frame (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) : ∃ a c d e, Named x a b c d e y ∧
    ((𝔾).Adj y a ∨ (𝔾).Adj y b ∨ (𝔾).Adj y c) ∧ 2 ≤ mm 𝔾 y ∧ 9 ≤ kk 𝔾 a + kk 𝔾 b + (mm 𝔾 c + qq 𝔾 c) := by
  obtain ⟨u, hu, yu⟩ := N.exists_near S H
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, N, Or.inl yu, N.two_le_mm' S (Or.inl yu), N.frame_a S H yu⟩
  · have hy := N.two_le_mm' S (Or.inr (Or.inl yu))
    rcases N.frame_b S H yu with h | h
    exacts [⟨_, _, _, _, N, Or.inr (Or.inl yu), hy, h⟩, ⟨_, _, _, _, N.symm, Or.inr (Or.inl yu), hy, h⟩]
  · exact ⟨_, _, _, _, N, Or.inr (Or.inr yu), N.two_le_mm' S (Or.inr (Or.inr yu)), N.frame_c S H yu⟩
  · exact ⟨_, _, _, _, N.symm, Or.inl yu, N.symm.two_le_mm' S (Or.inl yu), N.symm.frame_a S H yu⟩
  · exact ⟨_, _, _, _, N.symm, Or.inr (Or.inr yu), N.symm.two_le_mm' S (Or.inr (Or.inr yu)), N.symm.frame_c S H yu⟩

end Named

end LastPattern
