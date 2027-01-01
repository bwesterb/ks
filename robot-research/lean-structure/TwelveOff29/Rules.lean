import TwelveOff29.Statement
import OrdinaryMatching.Main
import OrdinaryInteriors.Patterns
import RootedFrames.Main

/-!
# From rays to forms (087, sections 1 to 3; 087d, section 2)

`no_pair`, `small_pair`: what 066j and 066i say; `may_of_placed`, `repair_of_placed`: the repair test; `fifteen_of_placed`: 047f in the frame, from the degrees; `sides_one_three`; `rules_of`: **a base with two
ordinary rays and a private one gives a form**; `star_rules`: **so does a base of three ordinary rays**.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30
open TwoThreefold
open CommonMate hiding excess
open TwoHighStars (Interiors sharedMates needB)
open ThreeWings (axes_bound sides_add_free sum_mul)
open OrdinaryMatching (Covered)

namespace TwelveOff29

open Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-! ### 1. The earlier results in the form of the rules -/

theorem flat_mul (A : OrdinaryMatching.Earlier) (S : Covered x) (v : V) : 1 ≤ mul 𝔾 v ∧ mul 𝔾 v ≤ 2 := OrdinaryMatching.mul_two (OrdinaryMatching.flat12 A S) v

theorem shared (v : V) (h : mul 𝔾 v = 2) : EndPrices.IsShared 𝔾 v := OrdinaryMatching.shared_iff.2 h.ge

/-- 066i: small ends have `k = 3`. -/
theorem small_pair (A : Earlier) (S : Covered x) : SmallPair 𝔾 := fun v w a hv hw => by
  have F := OrdinaryMatching.flat12 A.basic S
  obtain ⟨h1, h2⟩ := (A.small_ends x S).2 v w (shared v hv) (shared w hw) (OrdinaryMatching.partner_extra.2 a)
  rw [OrdinaryMatching.load_kk F, OrdinaryMatching.load_kk F]
  unfold OrdinaryMatching.SmallEnd at h1 h2
  unfold EndPrices.kk
  omega

theorem two_extra (A : Earlier) (S : Covered x) (v : V) (h2 : mul 𝔾 v = 2) (h0 : sharedMates 𝔾 v = 0) : 2 ≤ extraDeg 𝔾 v := by
  rw [← OrdinaryMatching.mm_eq]
  exact OrdinaryMatching.two_extra (OrdinaryMatching.flat12 A.basic S) A.basic S.order (shared v h2) (by rw [OrdinaryMatching.zz_eq]; exact h0)

/-! ### 2. Consequences of `Placed` -/

section
variable {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ}

theorem may_of_placed (P : Placed G place p l) (v w : V) (a : G.Adj v w) : RootedFrames.May (place v) (place w) = true := by
  have key : ∀ v w, G.Adj v w → ∀ i, place v = axis i → (∃ j, i ≠ j ∧ place w = axis j) ∨ ∃ s, place w = plane i s := fun v w a i hv => by
    rw [(P.axis_iff i v).1 hv] at a
    rcases (P.axis_adj i w).1 a with ⟨j, n, rfl⟩ | h
    exacts [Or.inl ⟨j, n.symm, (P.axis_iff j _).2 rfl⟩, Or.inr h]
  rcases hv : place v with i | ⟨i, s⟩ | q <;> rcases hw : place w with j | ⟨j, r⟩ | q'
  · rcases key v w a i hv with ⟨k, n, e⟩ | ⟨s, e⟩
    · rw [hw] at e; cases e; simpa [RootedFrames.May] using n
    · rw [hw] at e; cases e
  · rcases key v w a i hv with ⟨k, n, e⟩ | ⟨s, e⟩
    · rw [hw] at e; cases e
    · rw [hw] at e; cases e; simp [RootedFrames.May]
  · rcases key v w a i hv with ⟨k, n, e⟩ | ⟨s, e⟩ <;> · rw [hw] at e; cases e
  · rcases key w v a.symm j hw with ⟨k, n, e⟩ | ⟨s, e⟩
    · rw [hv] at e; cases e
    · rw [hv] at e; cases e; simp [RootedFrames.May]
  · obtain ⟨e, n⟩ := P.plane_adj v w i j s r a hv hw; simp [RootedFrames.May, e, n]
  · have := P.normal_adj v w i s q' a hv hw; simp [RootedFrames.May, this]
  · rcases key w v a.symm j hw with ⟨k, n, e⟩ | ⟨s, e⟩ <;> · rw [hv] at e; cases e
  · have := P.normal_adj w v j r q a.symm hw hv; simp [RootedFrames.May, this]
  · have := P.inner_adj v w q q' a hv hw; simp [RootedFrames.May, this]

/-- **The repair test** (087, section 2), from `RootedFrames`. -/
theorem repair_of_placed (P : Placed G place p l) (hU : GraphUncolourable G (bases G)) : Repair G place := fun q i => by
  obtain ⟨t, ht, h1, h2, h3⟩ := RootedFrames.repair (may_of_placed P) (fun t ht => SixUntouched.mem_clique.1 ht) hU q i
  exact ⟨t, ht, h1, h3, h2⟩

theorem p_inj (P : Placed G place p l) : Function.Injective p := fun i j e => by
  have h1 := (P.axis_iff i _).2 rfl
  have h2 := (P.axis_iff j _).2 rfl
  rw [e, h2] at h1; cases h1; rfl

/-- **At least fifteen interior rays**, from the degrees of the frame: every ray that is not interior is at a right angle to a ray of the frame. -/
theorem fifteen_of_placed (P : Placed G place p l) (hn : Fintype.card V = 29) (h : ∑ v ∈ Finset.univ.image p, G.degree v + 12 ≤ 29) : Fifteen place := by
  have inj := p_inj P
  rw [Finset.sum_image fun i _ j _ e => inj e] at h
  have key : ∀ v, 1 + (if v ∈ Finset.univ.image p then 1 else 0) ≤ (if ∃ q, place v = inner q then 1 else 0) + ∑ i, if G.Adj (p i) v then 1 else 0 := fun v => by
    rcases hv : place v with i | ⟨i, s⟩ | q
    · have e := (P.axis_iff i v).1 hv
      have a1 : G.Adj (p (i + 1)) v := (P.axis_adj _ _).2 (Or.inl ⟨i, (by decide : ∀ i : Fin 3, i ≠ i + 1) i, e⟩)
      have a2 : G.Adj (p (i + 2)) v := (P.axis_adj _ _).2 (Or.inl ⟨i, (by decide : ∀ i : Fin 3, i ≠ i + 2) i, e⟩)
      have : 2 ≤ ∑ i, if G.Adj (p i) v then 1 else 0 := by
        rw [← Finset.card_filter, ← Finset.card_pair (show i + 1 ≠ i + 2 from (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) i)]
        refine Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact a1
        · rw [Finset.mem_singleton.1 hj]; exact a2
      split_ifs <;> omega
    · have a : G.Adj (p i) v := (P.axis_adj _ _).2 (Or.inr ⟨s, hv⟩)
      have n : v ∉ Finset.univ.image p := fun hm => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hm
        rw [(P.axis_iff j _).2 rfl] at hv; cases hv
      have : 1 ≤ ∑ i, if G.Adj (p i) v then 1 else 0 := by
        rw [← Finset.card_filter]; exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩⟩
      rw [if_neg n]; omega
    · have n : v ∉ Finset.univ.image p := fun hm => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hm
        rw [(P.axis_iff j _).2 rfl] at hv; cases hv
      rw [if_neg n, if_pos ⟨q, rfl⟩]; omega
  have s := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => key v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset V)), ← Finset.card_filter, ← Finset.card_filter, Finset.sum_const, Finset.card_univ, hn] at s
  have c : (Finset.univ.filter fun v => v ∈ Finset.univ.image p).card = 3 := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have d : ∀ i, (∑ v, if G.Adj (p i) v then 1 else 0) = G.degree (p i) := fun i => by
    rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext v; simp
  rw [c, Finset.sum_congr rfl fun i _ => d i] at s
  unfold Fifteen; simp only [smul_eq_mul] at s; omega

/-- A ray at a right angle to the axis `i`, itself no axis, is in no base with another axis. -/
theorem not_with_axis (P : Placed G place p l) {i j : Fin 3} {h : V} (a : G.Adj (p i) h) (n : ∀ k, h ≠ p k) (ij : j ≠ i) {t : Finset V} (ht : t ∈ bases G) (ht' : h ∈ t) : p j ∉ t := fun hj => by
  have b : G.Adj (p j) h := (mem_bases.1 ht).1 _ hj _ ht' (n j).symm
  rcases (P.axis_adj i h).1 a with ⟨k, -, e⟩ | ⟨s, e⟩
  · exact n k e
  · rcases (P.axis_adj j h).1 b with ⟨k, -, e'⟩ | ⟨s', e'⟩
    · exact n k e'
    · rw [e] at e'; cases e'; exact ij rfl

/-- **Every axis has a side** (087, section 1; 087b, section 1; 087e, section 1): from an extra neighbour, or from a second ordinary mate. -/
theorem side_exists (P : Placed G place p l) (sq : NoSquare G) (cov : ∀ v, 1 ≤ mul G v) (i : Fin 3)
    (h : 1 ≤ extraDeg G (p i) ∨ ∃ w, G.Adj (p i) w ∧ Together G (p i) w ∧ (∀ k, w ≠ p k) ∧ mul G w = 2) : 1 ≤ (sides G place p i).card := by
  have fb := P.frame_base
  have mB : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨w, a, n, t, ht, wt, it⟩ : ∃ w, G.Adj (p i) w ∧ (∀ k, w ≠ p k) ∧ ∃ t ∈ bases G, w ∈ t ∧ p i ∉ t := by
    rcases h with h | ⟨w, a, ⟨u, hu, iu, wu⟩, n, w2⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.1 h
      obtain ⟨-, a, nt⟩ := Finset.mem_filter.1 hw
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (cov w)
      obtain ⟨tb, wt⟩ := Finset.mem_filter.1 ht
      refine ⟨w, a, fun k e => nt ⟨_, fb, mB i, e ▸ mB k⟩, t, tb, wt, fun it => nt ⟨t, tb, it, wt⟩⟩
    · obtain ⟨t, ht, wt, tu⟩ := OrdinaryMatching.other_base w2 u
      exact ⟨w, a, n, t, ht, wt, fun it => tu (base_eq sq ht hu a.ne it wt iu wu)⟩
  refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, fun j => ?_, w, wt, ?_⟩⟩
  · by_cases e : j = i
    · rw [e]; exact it
    · exact not_with_axis P a n e ht wt
  · rcases (P.axis_adj i w).1 a with ⟨k, -, e⟩ | h
    exacts [absurd e (n k), h]

end

/-! ### 3. The forms -/

/-- A base with a given order of its rays as an orthonormal frame. -/
theorem frame_ordered (h : IsKS x) {a b c : V} (ab : (𝔾).Adj a b) (ac : (𝔾).Adj a c) (bc : (𝔾).Adj b c) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ ∀ i, OnLine x (e i) (![a, b, c] i) := by
  have h0 : ∀ i, x ((![a, b, c] : Fin 3 → V) i) ≠ 0 := fun i => h.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪x ((![a, b, c] : Fin 3 → V) i), x ((![a, b, c] : Fin 3 → V) j)⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ab.2
      | exact ac.2
      | exact bc.2
      | exact ab.symm.2
      | exact ac.symm.2
      | exact bc.symm.2
  exact ⟨_, unit_orthonormal h0 ho, fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩⟩

theorem image_three (a b c : V) : Finset.univ.image ![a, b, c] = {a, b, c} := by
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton]
  simp [eq_comm]

/-- **087, sections 1 to 3, hand part**: a base of two ordinary rays `a`, `b` and a private ray `c` gives a form with the axes in this order. -/
theorem rules_at (A : Earlier) (S : Covered x) {a b c : V} (ht : ({a, b, c} : Finset V) ∈ bases 𝔾) (ha : mul 𝔾 a = 2) (hb : mul 𝔾 b = 2) (hc : mul 𝔾 c = 1) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (hp : ∀ i, OnLine x (e i) ((![a, b, c] : Fin 3 → V) i)) : Rules 𝔾 (placeOf x e) ![a, b, c] (logOf x e) ∧ Fifteen (placeOf x e) := by
  have hx := ks_rays S.ks
  have P := placed_of hx he hp
  have T := S.twelve
  have crit := OrdinaryMatching.needed A.basic.twelve S
  have h30 : Fintype.card V ≤ 30 := by rw [S.order]; norm_num
  have two := flat_mul A.basic S
  have L := fun v => A.basic.six x S.ks h30 v
  rw [T] at L
  have f6 : ∀ v, 6 ≤ (free 𝔾 v).card := fun v => by
    have := SixUntouched.free_card_eq ⟨S.ks.ne_zero, S.ks.not_parallel⟩ v
    have := L v
    omega
  have deg : ∀ t ∈ bases 𝔾, ∑ v ∈ t, (𝔾).degree v + 12 ≤ 29 := fun t ht => by
    have := TwoHighStars.degree_bound A.basic.interiors S.ks h30 ht; rw [S.order] at this; omega
  have pe : ∀ v, mul 𝔾 v = 1 → 1 ≤ extraDeg 𝔾 v := fun v hv => by
    obtain ⟨w, h1, h2⟩ := private_extra crit S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  have oe : ∀ v, mul 𝔾 v = 2 → sharedMates 𝔾 v ≤ 1 → 1 ≤ extraDeg 𝔾 v := fun v hv hz => TwoHighStars.ordinary_extra S.ks crit (two v).1 hz
  have rc := P.rest_card
  rw [Fin.sum_univ_three, T] at rc
  change _ + (mul 𝔾 a + mul 𝔾 b + mul 𝔾 c) = _ at rc
  rw [ha, hb, hc] at rc
  have low : ∀ i, 1 ≤ (sides 𝔾 (placeOf x e) ![a, b, c] i).card := by
    -- an axis in two bases: if there are two ordinary mates, one of them is no axis
    have ord : ∀ i k : Fin 3, (∀ j, j ≠ i → j ≠ k → mul 𝔾 ((![a, b, c] : Fin 3 → V) j) = 1) → mul 𝔾 ((![a, b, c] : Fin 3 → V) i) = 2 →
        1 ≤ (sides 𝔾 (placeOf x e) ![a, b, c] i).card := fun i k hj hi => by
      refine side_exists P (noSquare S.ks) (fun v => (two v).1) i ?_
      by_cases z : sharedMates 𝔾 ((![a, b, c] : Fin 3 → V) i) ≤ 1
      · exact Or.inl (oe _ hi z)
      · right
        obtain ⟨w, hw, wk⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ.filter fun w => (𝔾).Adj ((![a, b, c] : Fin 3 → V) i) w ∧ Together 𝔾 ((![a, b, c] : Fin 3 → V) i) w ∧ 2 ≤ mul 𝔾 w).card from not_le.1 z) ((![a, b, c] : Fin 3 → V) k)
        obtain ⟨-, aw, tw, w2⟩ := Finset.mem_filter.1 hw
        refine ⟨w, aw, tw, fun j e => ?_, le_antisymm (two w).2 w2⟩
        by_cases ji : j = i
        · exact aw.ne (by rw [e, ji])
        · by_cases jk : j = k
          · exact wk (by rw [e, jk])
          · have := hj j ji jk; rw [← e] at this; omega
    intro i
    fin_cases i
    · exact ord 0 1 (fun j h1 h2 => by obtain rfl : j = 2 := by omega
                                       exact hc) ha
    · exact ord 1 0 (fun j h1 h2 => by obtain rfl : j = 2 := by omega
                                       exact hc) hb
    · exact side_exists P (noSquare S.ks) (fun v => (two v).1) 2 (Or.inl (pe c hc))
  refine ⟨⟨P, S.order, T, ⟨ha, hb, hc⟩, two, fun i => ⟨low i, ?_⟩, repair_of_placed P (unc S.ks), deg, f6,
    fun i => groups_of hx he hp S.ks i ((Nat.le_succ 5).trans (f6 _)), fun i a b s s' ha hb hab q q' => ThreeWings.spread S.ks he hp i ha hb hab q q', axes_bound S.ks he hp, pe, oe, two_extra A S, small_pair A S,
    fun v => by have := L v; omega, fun v w a => ?_, fun t ht => ?_⟩, ?_⟩
  · have s := sides_add_free P i
    have := f6 ((![a, b, c] : Fin 3 → V) i)
    omega
  · have := pair_load_bound S.ks a.1 a.2
    rw [T] at this; omega
  · have := TwoHighStars.rule_B S.ks ht
    rw [T] at this; omega
  · exact fifteen_of_placed P S.order (by rw [image_three]; exact deg _ ht)

/-- The same without a given frame. -/
theorem rules_of (A : Earlier) (S : Covered x) {a b c : V} (ht : ({a, b, c} : Finset V) ∈ bases 𝔾) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : mul 𝔾 a = 2) (hb : mul 𝔾 b = 2) (hc : mul 𝔾 c = 1) :
    ∃ (place : V → Place) (l : Fin 3 → V → ℝ), Rules 𝔾 place ![a, b, c] l ∧ Fifteen place := by
  have adj := (mem_bases.1 ht).1
  obtain ⟨e, he, hp⟩ := frame_ordered S.ks (adj a (by simp) b (by simp) ab) (adj a (by simp) c (by simp) ac) (adj b (by simp) c (by simp) bc)
  exact ⟨_, _, rules_at A S ht ha hb hc he hp⟩

/-- **087d, section 2, hand part**: a base of three ordinary rays gives a form; `k` is the number of ordinary rays nonorthogonal to all three. -/
theorem star_rules (A : Earlier) (S : Covered x) {t : Finset V} (ht : t ∈ bases 𝔾) (two : ∀ v ∈ t, mul 𝔾 v = 2) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), StarRules 𝔾 place p l (OrdinaryInteriors.outside 𝔾 t).card := by
  obtain ⟨place, p, l, F⟩ := OrdinaryInteriors.form_of A.basic.interiors A.basic.six (OrdinaryMatching.twelve A.basic.twelve S) (fun v => (flat_mul A.basic S v).2) ht two
  have R := F.rules
  rw [S.order] at R
  exact ⟨place, p, l, ⟨R, repair_of_placed R.placed F.uncolourable, fifteen_of_placed R.placed S.order (R.degrees _ R.placed.frame_base), two_extra A S, small_pair A S⟩⟩

/-- **The count of 087d, section 1**: at most four ordinary rays are nonorthogonal to all three, since the base uses three of the seven. -/
theorem outside_le (A : Earlier) (S : Covered x) {t : Finset V} (ht : t ∈ bases 𝔾) (two : ∀ v ∈ t, mul 𝔾 v = 2) : (OrdinaryInteriors.outside 𝔾 t).card ≤ 4 := by
  have h7 := OrdinaryMatching.ordinary_seven (flat_mul A.basic S) S.twelve S.order
  have d : Disjoint t (OrdinaryInteriors.outside 𝔾 t) := Finset.disjoint_left.2 fun v hv hm => by
    obtain ⟨w, hw, n, -⟩ := third ht v v
    exact (OrdinaryInteriors.mem_outside.1 hm).2 w hw ((mem_bases.1 ht).1 w hw v hv n)
  have := Finset.card_le_card (show t ∪ OrdinaryInteriors.outside 𝔾 t ⊆ Finset.univ.filter fun v => mul 𝔾 v = 2 from fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rcases Finset.mem_union.1 hv with h | h; exacts [two v h, (OrdinaryInteriors.mem_outside.1 h).1]⟩)
  rw [Finset.card_union_of_disjoint d, h7, (mem_bases.1 ht).2] at this
  omega

/-- The identity of 087d, section 1, for `k` ordinary interiors: `29 = 9 + a + 24 - s - k`, that is `s - a = 4 - k`. -/
theorem star_count {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ} {k : ℕ} (R : StarRules G place p l k) :
    ∑ i, (sides G place p i).card + k = 4 + numUnpaired G place := by
  have := R.toRules.numbers.2.2.2.2.2.2.1
  omega

end TwelveOff29
