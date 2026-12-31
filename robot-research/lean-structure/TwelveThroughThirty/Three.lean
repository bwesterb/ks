import TwelveThroughThirty.Family

/-!
# Three separate bow-ties (056m)

* `missed_le`: `U ≤ 8`, `U ≤ 7` with an extra pair of centres, `U ≤ 6` with two;
* `Wings`, `choice`, `average`: one wing of each bow-tie and the five loose bases; `∑ g ≤ (8 U - 32) / 3` over the wings;
* `good_wing`: a wing with `g = 0`, or with `g = 1` and another centre that is interior;
* `form`: such a wing is the frame of a form of the search.
-/

open scoped InnerProductSpace
open Classical TriangleRules

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11 ContactBound)
open ThreeLoose (numExtra)
open TwoThreefold (Place placeOf logOf placed_of sides triples Unpaired)
open TwoThreefold.Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **The names of 056m**: three centres, no two in a common base. -/
structure Separate (x : V → E) (a b d : V) : Prop where
  C : Centres x a b d
  ab : ¬Joined x a b
  ad : ¬Joined x a d
  bd : ¬Joined x b d

namespace Separate
variable {a b d : V} (N : Separate x a b d)
include N

theorem perm₁ : Separate x b a d := ⟨N.C.perm₁, fun h => N.ab h.symm, N.bd, N.ad⟩
theorem perm₂ : Separate x a d b := ⟨N.C.perm₂, N.ad, N.ab, fun h => N.bd h.symm⟩

theorem mates_private {v : V} (hv : IsShared 𝔾 v) : ∀ u ∈ mates 𝔾 v, ¬IsShared 𝔾 u := by
  intro u hu hs
  obtain ⟨h1, h2⟩ := mate_iff.1 hu
  have h3 := h2.symm
  rcases (N.C.shared u).1 hs with rfl | rfl | rfl <;> rcases (N.C.shared v).1 hv with rfl | rfl | rfl
  exacts [h1 rfl, N.ab h3, N.ad h3, N.ab h2, h1 rfl, N.bd h3, N.ad h2, N.bd h2, h1 rfl]

theorem zero {v : V} (hv : IsShared 𝔾 v) : zz 𝔾 v = 0 := by
  unfold zz
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u hu => N.mates_private hv u hu

theorem two {v : V} (hv : IsShared 𝔾 v) : 2 ≤ mm 𝔾 v := centre_two N.C.covered hv (N.mates_private hv)

theorem no_triangle : ¬((𝔾).Adj a b ∧ (𝔾).Adj a d ∧ (𝔾).Adj b d) := fun ⟨h1, h2, h3⟩ =>
  N.ab ⟨_, base_of h1 h2 h3, by simp, by simp⟩

theorem partner_ab : Partner 𝔾 a b ↔ (𝔾).Adj a b := by
  rw [partner_iff]; exact ⟨fun h => h.1, fun h => ⟨h, N.ab⟩⟩

theorem qa : qq 𝔾 a = (if (𝔾).Adj a b then 1 else 0) + if (𝔾).Adj a d then 1 else 0 := by
  have h : qq 𝔾 a = _ := N.C.count_shared (partners 𝔾 a)
  rw [h]
  simp only [mem_partners, N.partner_ab, N.perm₂.partner_ab]
  rw [ite_eq_right (fun h : Partner 𝔾 a a => h.1.ne rfl), zero_add]

/-- The bound of one centre: the prices with `5720` for `k ≤ 2`, minus `73990 m + 36995 q`. -/
theorem centre_le {v : V} (hv : IsShared 𝔾 v) : price (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v) + 5720 * (if kk 𝔾 v ≤ 2 then 1 else 0) ≤
    73990 * mm 𝔾 v + 36995 * qq 𝔾 v + (if qq 𝔾 v = 0 then 174000 else if qq 𝔾 v = 1 then 134960 else 108140) := by
  have h1 := kk_le_four N.C.covered hv
  have h2 := N.two hv
  have h3 := N.zero hv
  have h4 := EndPrices.qq_le (G := 𝔾) v
  unfold kk at *
  rw [h3] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 2 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | norm_num [price]

/-- **Section 1**, doubled: `U ≤ 8`, `U ≤ 7` for `e ≥ 1`, `U ≤ 6` for `e = 2`. -/
theorem missed_le {ab ad bd : ℕ} (e1 : ab = if (𝔾).Adj a b then 1 else 0) (e2 : ad = if (𝔾).Adj a d then 1 else 0)
    (e3 : bd = if (𝔾).Adj b d then 1 else 0) :
    ab + ad + bd ≤ 2 ∧ ∑ t ∈ bases 𝔾, (missed 𝔾 t).card + 2 * (ab + ad + bd) ≤ 16 := by
  have B := N.C.budget (fun h => N.ab h.1) (by rw [N.zero N.C.sa]; omega) (by rw [N.zero N.C.sb]; omega) (by rw [N.zero N.C.sd]; omega)
  have T := N.C.total_missed
  have ca := N.centre_le N.C.sa
  have cb := N.centre_le N.C.sb
  have cd := N.centre_le N.C.sd
  have qa := N.qa
  have qb := N.perm₁.qa
  have qd := N.perm₂.perm₁.qa
  have nt := N.no_triangle
  rw [(𝔾).adj_comm b a] at qb
  rw [(𝔾).adj_comm d a, (𝔾).adj_comm d b] at qd
  rw [N.C.weak_card] at B
  have h0 : (0 : ℤ) ≤ ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hw : ∀ u v w : ℕ, u ≤ 1 → v ≤ 1 → w ≤ 1 → (u + (v + w)).choose 2 ≤ u + (v + w) := by
    intro u v w h1 h2 h3
    interval_cases u <;> interval_cases v <;> interval_cases w <;> decide
  have hw' := hw _ _ _ (show (if kk 𝔾 a ≤ 2 then 1 else 0) ≤ 1 by split_ifs <;> omega) (show (if kk 𝔾 b ≤ 2 then 1 else 0) ≤ 1 by split_ifs <;> omega)
    (show (if kk 𝔾 d ≤ 2 then 1 else 0) ≤ 1 by split_ifs <;> omega)
  rw [N.zero N.C.sa, N.zero N.C.sb, N.zero N.C.sd] at *
  generalize ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℤ) = L at *
  generalize hu : (if kk 𝔾 a ≤ 2 then 1 else 0 : ℕ) = u at *
  generalize hv : (if kk 𝔾 b ≤ 2 then 1 else 0 : ℕ) = v at *
  generalize hz : (if kk 𝔾 d ≤ 2 then 1 else 0 : ℕ) = w at *
  have hu' : (if kk 𝔾 a ≤ 2 then 1 else 0 : ℤ) = u := by rw [← hu]; push_cast; rfl
  have hv' : (if kk 𝔾 b ≤ 2 then 1 else 0 : ℤ) = v := by rw [← hv]; push_cast; rfl
  have hz' : (if kk 𝔾 d ≤ 2 then 1 else 0 : ℤ) = w := by rw [← hz]; push_cast; rfl
  rw [hu'] at ca
  rw [hv'] at cb
  rw [hz'] at cd
  generalize (u + (v + w)).choose 2 = ch at *
  by_cases k1 : (𝔾).Adj a b <;> by_cases k2 : (𝔾).Adj a d <;> by_cases k3 : (𝔾).Adj b d <;>
    simp only [k1, k2, k3, ite_true, ite_false, and_self, not_true_eq_false] at qa qb qd e1 e2 e3 nt <;>
    rw [qa] at ca T B <;> rw [qb] at cb T B <;> rw [qd] at cd T B <;> norm_num at ca cb cd T B <;> omega

end Separate

/-! ### Wings -/

/-- `1` for a pair of bases without a contact. -/
noncomputable def ms (x : V → E) (s t : Finset V) : ℕ := if Miss (orthGraph x) s t then 1 else 0

theorem ms_symm (s t : Finset V) : ms x s t = ms x t s := by
  unfold ms
  by_cases h : Miss 𝔾 s t
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem ms_common {s t : Finset V} {v : V} (hs : v ∈ s) (ht : v ∈ t) : ms x s t = 0 :=
  ite_eq_right fun h => Finset.disjoint_left.1 h.1 hs ht

theorem missed_sum_ms (t : Finset V) : (missed 𝔾 t).card = ∑ s ∈ bases 𝔾, ms x t s := Finset.card_filter _ _

/-- The two bases of each centre. -/
structure Wings (x : V → E) (a b d : V) (A A' B B' D D' : Finset V) : Prop where
  N : Separate x a b d
  a_iff : ∀ t, t ∈ bases (orthGraph x) ∧ a ∈ t ↔ t = A ∨ t = A'
  b_iff : ∀ t, t ∈ bases (orthGraph x) ∧ b ∈ t ↔ t = B ∨ t = B'
  d_iff : ∀ t, t ∈ bases (orthGraph x) ∧ d ∈ t ↔ t = D ∨ t = D'
  a_ne : A ≠ A'
  b_ne : B ≠ B'
  d_ne : D ≠ D'

theorem two_bases (S : Covered11 x) {v : V} (hv : IsShared 𝔾 v) : ∃ A A', A ≠ A' ∧ ∀ t, t ∈ bases 𝔾 ∧ v ∈ t ↔ t = A ∨ t = A' := by
  have h : (SharedWinner.basesAt (bases 𝔾) v).card = 2 := by
    have := nb S v; rw [ite_eq_left hv] at this; exact this
  obtain ⟨A, A', h1, h2⟩ := Finset.card_eq_two.1 h
  refine ⟨A, A', h1, fun t => ?_⟩
  rw [← SharedWinner.mem_basesAt, h2]; simp

theorem Separate.wings {a b d : V} (N : Separate x a b d) : ∃ A A' B B' D D', Wings x a b d A A' B B' D D' := by
  obtain ⟨A, A', h1, h2⟩ := two_bases N.C.covered N.C.sa
  obtain ⟨B, B', h3, h4⟩ := two_bases N.C.covered N.C.sb
  obtain ⟨D, D', h5, h6⟩ := two_bases N.C.covered N.C.sd
  exact ⟨A, A', B, B', D, D', N, h2, h4, h6, h1, h3, h5⟩

namespace Wings
variable {a b d : V} {A A' B B' D D' : Finset V} (W : Wings x a b d A A' B B' D D')
include W

theorem swapA : Wings x a b d A' A B B' D D' := ⟨W.N, fun t => (W.a_iff t).trans or_comm, W.b_iff, W.d_iff, W.a_ne.symm, W.b_ne, W.d_ne⟩
theorem swapB : Wings x a b d A A' B' B D D' := ⟨W.N, W.a_iff, fun t => (W.b_iff t).trans or_comm, W.d_iff, W.a_ne, W.b_ne.symm, W.d_ne⟩
theorem swapD : Wings x a b d A A' B B' D' D := ⟨W.N, W.a_iff, W.b_iff, fun t => (W.d_iff t).trans or_comm, W.a_ne, W.b_ne, W.d_ne.symm⟩
theorem perm₁ : Wings x b a d B B' A A' D D' := ⟨W.N.perm₁, W.b_iff, W.a_iff, W.d_iff, W.b_ne, W.a_ne, W.d_ne⟩
theorem perm₂ : Wings x a d b A A' D D' B B' := ⟨W.N.perm₂, W.a_iff, W.d_iff, W.b_iff, W.a_ne, W.d_ne, W.b_ne⟩

theorem hA : A ∈ bases 𝔾 ∧ a ∈ A := (W.a_iff A).2 (Or.inl rfl)
theorem hB : B ∈ bases 𝔾 ∧ b ∈ B := (W.b_iff B).2 (Or.inl rfl)
theorem hD : D ∈ bases 𝔾 ∧ d ∈ D := (W.d_iff D).2 (Or.inl rfl)

omit W in
/-- The loose bases. -/
theorem split_at (T : Finset (Finset V)) (v : V) {A A' : Finset V} (h : ∀ t, t ∈ T ∧ v ∈ t ↔ t = A ∨ t = A') (hn : A ≠ A') (f : Finset V → ℕ) :
    ∑ t ∈ T, f t = f A + f A' + ∑ t ∈ T with v ∉ t, f t := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => v ∈ t)]
  congr 1
  rw [show T.filter (fun t => v ∈ t) = {A, A'} by ext t; rw [Finset.mem_filter, h]; simp, Finset.sum_pair hn]

theorem split (f : Finset V → ℕ) : ∑ t ∈ bases 𝔾, f t = f A + f A' + (f B + f B' + (f D + f D' +
    ∑ t ∈ bases 𝔾 with (a ∉ t ∧ b ∉ t) ∧ d ∉ t, f t)) := by
  have nj : ∀ {u v : V}, ¬Joined x u v → ∀ t ∈ bases 𝔾, u ∈ t → v ∉ t := fun h t ht h1 h2 => h ⟨t, ht, h1, h2⟩
  have h1 : ∀ t, t ∈ (bases 𝔾).filter (fun t => a ∉ t) ∧ b ∈ t ↔ t = B ∨ t = B' := fun t => by
    rw [← W.b_iff, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => nj W.N.ab t h.1 k h.2⟩, h.2⟩⟩
  have h2 : ∀ t, t ∈ ((bases 𝔾).filter (fun t => a ∉ t)).filter (fun t => b ∉ t) ∧ d ∈ t ↔ t = D ∨ t = D' := fun t => by
    rw [← W.d_iff, Finset.filter_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => nj W.N.ad t h.1 k h.2, fun k => nj W.N.bd t h.1 k h.2⟩, h.2⟩⟩
  rw [split_at (bases 𝔾) a W.a_iff W.a_ne, split_at _ b h1 W.b_ne, split_at _ d h2 W.d_ne, Finset.filter_filter, Finset.filter_filter]
  simp only [and_assoc]

/-- One wing of every bow-tie and the loose bases. -/
theorem family : Family x (bases 𝔾 |>.filter fun t => (a ∈ t → t = A) ∧ (b ∈ t → t = B) ∧ (d ∈ t → t = D)) := by
  have S := W.N.C.covered
  have priv : ∀ v, v ≠ a → v ≠ b → v ≠ d → ¬IsShared 𝔾 v := fun v h1 h2 h3 h => by
    rcases (W.N.C.shared v).1 h with h | h | h
    exacts [h1 h, h2 h, h3 h]
  refine ⟨Finset.filter_subset _ _, fun s hs t ht hst => Finset.disjoint_left.2 fun v vs vt => ?_, fun r hr hrR => ?_⟩
  · obtain ⟨s0, s1, s2, s3⟩ := Finset.mem_filter.1 hs
    obtain ⟨t0, t1, t2, t3⟩ := Finset.mem_filter.1 ht
    have : IsShared 𝔾 v := Finset.one_lt_card.2 ⟨s, SharedWinner.mem_basesAt.2 ⟨s0, vs⟩, t, SharedWinner.mem_basesAt.2 ⟨t0, vt⟩, hst⟩
    rcases (W.N.C.shared v).1 this with rfl | rfl | rfl
    exacts [hst ((s1 vs).trans (t1 vt).symm), hst ((s2 vs).trans (t2 vt).symm), hst ((s3 vs).trans (t3 vt).symm)]
  · -- some centre `u` is in `r`; another ray of `r` is private
    obtain ⟨u, hu, hus⟩ : ∃ u ∈ r, IsShared 𝔾 u := by
      by_contra hno
      push Not at hno
      exact hrR (Finset.mem_filter.2 ⟨hr, fun h => absurd W.N.C.sa (hno _ h), fun h => absurd W.N.C.sb (hno _ h), fun h => absurd W.N.C.sd (hno _ h)⟩)
    obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (s := r) (by rw [(mem_bases.1 hr).card_eq]; omega) u
    have hvp := W.N.mates_private hus v (mate_iff.2 ⟨hvu, r, hr, hu, hv⟩)
    refine ⟨v, hv, fun s hs hvs => hrR ?_⟩
    rwa [← private_base S hvp (Finset.mem_filter.1 hs).1 hr hvs hv]

theorem family_sum (f : Finset V → ℕ) : ∑ t ∈ bases 𝔾 with (a ∈ t → t = A) ∧ (b ∈ t → t = B) ∧ (d ∈ t → t = D), f t =
    f A + (f B + (f D + ∑ t ∈ bases 𝔾 with (a ∉ t ∧ b ∉ t) ∧ d ∉ t, f t)) := by
  have nj : ∀ {u v : V}, ¬Joined x u v → ∀ t ∈ bases 𝔾, u ∈ t → v ∉ t := fun h t ht h1 h2 => h ⟨t, ht, h1, h2⟩
  have A' := W.swapA.hA
  have B' := W.swapB.hB
  have D' := W.swapD.hD
  rw [Finset.sum_filter, W.split]
  have e : ∀ {t}, ((a ∈ t → t = A) ∧ (b ∈ t → t = B) ∧ (d ∈ t → t = D)) → (if (a ∈ t → t = A) ∧ (b ∈ t → t = B) ∧ (d ∈ t → t = D) then f t else 0) = f t :=
    fun h => ite_eq_left h
  rw [e ⟨fun _ => rfl, fun h => absurd h (nj W.N.ab A W.hA.1 W.hA.2), fun h => absurd h (nj W.N.ad A W.hA.1 W.hA.2)⟩,
    e ⟨fun h => absurd W.hB.2 (nj W.N.ab B W.hB.1 h), fun _ => rfl, fun h => absurd h (nj W.N.bd B W.hB.1 W.hB.2)⟩,
    e ⟨fun h => absurd W.hD.2 (nj W.N.ad D W.hD.1 h), fun h => absurd W.hD.2 (nj W.N.bd D W.hD.1 h), fun _ => rfl⟩,
    ite_eq_right fun h => W.a_ne.symm (h.1 A'.2), ite_eq_right fun h => W.b_ne.symm (h.2.1 B'.2), ite_eq_right fun h => W.d_ne.symm (h.2.2 D'.2)]
  rw [Finset.sum_congr rfl fun t ht => e ?_]
  · omega
  · obtain ⟨-, ⟨h1, h2⟩, h3⟩ := Finset.mem_filter.1 ht
    exact ⟨fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h3⟩

/-- **057k**: four contacts are missing among eight, twice that for ordered pairs. -/
theorem choice (H : LastPattern.EightBound) {L : Finset (Finset V)} (hL : L = {t ∈ bases 𝔾 | (a ∉ t ∧ b ∉ t) ∧ d ∉ t}) :
    8 ≤ ∑ s ∈ L, ∑ t ∈ L, ms x s t + 2 * (∑ t ∈ L, ms x A t + ∑ t ∈ L, ms x B t + ∑ t ∈ L, ms x D t) + 2 * (ms x A B + ms x A D + ms x B D) := by
  have cL := W.split fun _ => 1
  have cR := W.family_sum fun _ => 1
  rw [← Finset.card_eq_sum_ones, W.N.C.covered.eleven] at cL
  have h := W.family.eight_missed H W.N.C.covered.ks W.N.C.covered.eleven.le.step (by rw [Finset.card_eq_sum_ones]; omega)
  simp only [Finset.card_filter (Miss 𝔾 _)] at h
  rw [W.family_sum] at h
  simp only [W.family_sum] at h
  rw [← hL] at h
  change 8 ≤ (ms x A A + (ms x A B + (ms x A D + ∑ t ∈ L, ms x A t))) + ((ms x B A + (ms x B B + (ms x B D + ∑ t ∈ L, ms x B t))) +
    ((ms x D A + (ms x D B + (ms x D D + ∑ t ∈ L, ms x D t))) + ∑ s ∈ L, (ms x s A + (ms x s B + (ms x s D + ∑ t ∈ L, ms x s t))))) at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ms_common W.hA.2 W.hA.2, ms_common W.hB.2 W.hB.2, ms_common W.hD.2 W.hD.2,
    ms_symm B A, ms_symm D A, ms_symm D B, Finset.sum_congr rfl fun s _ => ms_symm s A, Finset.sum_congr rfl fun s _ => ms_symm s B,
    Finset.sum_congr rfl fun s _ => ms_symm s D] at h
  omega

/-- **Section 2**: `3 ∑ g ≤ 8 U - 32` over the six wings (`U` is half of the sum on the right). -/
theorem average (H : LastPattern.EightBound) : 3 * ((missed 𝔾 A).card + (missed 𝔾 A').card + (missed 𝔾 B).card + (missed 𝔾 B').card + (missed 𝔾 D).card +
    (missed 𝔾 D').card) + 32 ≤ 4 * ∑ t ∈ bases 𝔾, (missed 𝔾 t).card := by
  obtain ⟨L, hL⟩ : ∃ L, L = {t ∈ bases 𝔾 | (a ∉ t ∧ b ∉ t) ∧ d ∉ t} := ⟨_, rfl⟩
  have h1 := W.choice H hL
  have h2 := W.swapA.choice H hL
  have h3 := W.swapB.choice H hL
  have h4 := W.swapD.choice H hL
  have h5 := W.swapA.swapB.choice H hL
  have h6 := W.swapA.swapD.choice H hL
  have h7 := W.swapB.swapD.choice H hL
  have h8 := W.swapA.swapB.swapD.choice H hL
  have g : ∀ s, (missed 𝔾 s).card = _ := fun s => (missed_sum_ms s).trans (W.split (ms x s))
  rw [W.split]
  simp only [g, ← hL]
  have a0 := ms_common (x := x) W.hA.2 W.hA.2
  have a1 := ms_common (x := x) W.hA.2 W.swapA.hA.2
  have a2 := ms_common (x := x) W.swapA.hA.2 W.hA.2
  have a3 := ms_common (x := x) W.swapA.hA.2 W.swapA.hA.2
  have b0 := ms_common (x := x) W.hB.2 W.hB.2
  have b1 := ms_common (x := x) W.hB.2 W.swapB.hB.2
  have b2 := ms_common (x := x) W.swapB.hB.2 W.hB.2
  have b3 := ms_common (x := x) W.swapB.hB.2 W.swapB.hB.2
  have d0 := ms_common (x := x) W.hD.2 W.hD.2
  have d1 := ms_common (x := x) W.hD.2 W.swapD.hD.2
  have d2 := ms_common (x := x) W.swapD.hD.2 W.hD.2
  have d3 := ms_common (x := x) W.swapD.hD.2 W.swapD.hD.2
  simp only [Finset.sum_add_distrib, Finset.sum_congr rfl fun s _ => ms_symm s A, Finset.sum_congr rfl fun s _ => ms_symm s A',
    Finset.sum_congr rfl fun s _ => ms_symm s B, Finset.sum_congr rfl fun s _ => ms_symm s B', Finset.sum_congr rfl fun s _ => ms_symm s D,
    Finset.sum_congr rfl fun s _ => ms_symm s D']
  rw [ms_symm B A, ms_symm B A', ms_symm B' A, ms_symm B' A', ms_symm D A, ms_symm D A', ms_symm D' A, ms_symm D' A', ms_symm D B, ms_symm D B',
    ms_symm D' B, ms_symm D' B']
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, a0, a1, a2, a3, b0, b1, b2, b3, d0, d1, d2, d3,
    Nat.zero_le (∑ t ∈ L, ms x A t), Nat.zero_le (∑ t ∈ L, ms x A' t), Nat.zero_le (∑ t ∈ L, ms x B t), Nat.zero_le (∑ t ∈ L, ms x B' t),
    Nat.zero_le (∑ t ∈ L, ms x D t), Nat.zero_le (∑ t ∈ L, ms x D' t)]

end Wings

/-! ### Incidences -/

/-- An incidence: the centre `v` is at a right angle to a ray of `X`. -/
def Near (x : V → E) (X : Finset V) (v : V) : Prop := ∃ u ∈ X, (orthGraph x).Adj u v

namespace Wings
variable {a b d : V} {A A' B B' D D' : Finset V} (W : Wings x a b d A A' B B' D D')
include W

/-- The private common neighbour behind an incidence of a wing of `a` with `b`. -/
theorem near_ray (h : ¬(𝔾).Adj a b) (hn : Near x A b) : ∃ u ∈ A, ¬IsShared 𝔾 u ∧ (𝔾).Adj u a ∧ (𝔾).Adj u b := by
  obtain ⟨u, hu, hb⟩ := hn
  have hua : u ≠ a := fun e => h (e ▸ hb)
  exact ⟨u, hu, W.N.mates_private W.N.C.sa u (mate_iff.2 ⟨hua, A, W.hA.1, W.hA.2, hu⟩), adj_of W.hA.1 hu W.hA.2 hua, hb⟩

theorem common_one {u v : V} (h1 : (𝔾).Adj u a) (h2 : (𝔾).Adj u b) (h3 : (𝔾).Adj v a) (h4 : (𝔾).Adj v b) : u = v :=
  TypeCosts.common_unique (SevenApart.noSquare (TwoMoreLines.isRays W.N.C.covered.ks)) W.N.C.ab h1.symm h2.symm h3.symm h4.symm

/-- **At most `4 e + (3 - e)` incidences**, for one pair of centres. -/
theorem near_le : (if Near x A b then 1 else 0) + (if Near x A' b then 1 else 0) + (if Near x B a then 1 else 0) + (if Near x B' a then 1 else 0) ≤
    1 + 3 * (if (𝔾).Adj a b then 1 else 0) := by
  by_cases h : (𝔾).Adj a b
  · rw [ite_eq_left h]; split_ifs <;> omega
  · have h' : ¬(𝔾).Adj b a := fun k => h k.symm
    have S := W.N.C.covered
    -- the base of the private common neighbour
    have key : ∀ {X Y u v}, X ∈ bases 𝔾 → Y ∈ bases 𝔾 → u ∈ X → v ∈ Y → ¬IsShared 𝔾 u → (𝔾).Adj u a → (𝔾).Adj u b → (𝔾).Adj v a → (𝔾).Adj v b → X = Y :=
      fun hX hY hu hv hs h1 h2 h3 h4 => private_base S hs hX hY hu (W.common_one h1 h2 h3 h4 ▸ hv)
    have AB : A ≠ B := fun e => W.N.ab ⟨A, W.hA.1, W.hA.2, e ▸ W.hB.2⟩
    have AB' : A ≠ B' := fun e => W.N.ab ⟨A, W.hA.1, W.hA.2, e ▸ W.swapB.hB.2⟩
    have A'B : A' ≠ B := fun e => W.N.ab ⟨A', W.swapA.hA.1, W.swapA.hA.2, e ▸ W.hB.2⟩
    have A'B' : A' ≠ B' := fun e => W.N.ab ⟨A', W.swapA.hA.1, W.swapA.hA.2, e ▸ W.swapB.hB.2⟩
    have n1 := fun k => W.near_ray h k
    have n2 := fun k => W.swapA.near_ray h k
    have n3 := fun k => W.perm₁.near_ray h' k
    have n4 := fun k => W.perm₁.swapA.near_ray h' k
    have x1 : Near x A b → ¬Near x A' b := fun k k' => by
      obtain ⟨u, u1, u2, u3, u4⟩ := n1 k; obtain ⟨v, v1, v2, v3, v4⟩ := n2 k'
      exact W.a_ne (key W.hA.1 W.swapA.hA.1 u1 v1 u2 u3 u4 v3 v4)
    have x2 : Near x A b → ¬Near x B a := fun k k' => by
      obtain ⟨u, u1, u2, u3, u4⟩ := n1 k; obtain ⟨v, v1, v2, v3, v4⟩ := n3 k'
      exact AB (key W.hA.1 W.hB.1 u1 v1 u2 u3 u4 v4 v3)
    have x3 : Near x A b → ¬Near x B' a := fun k k' => by
      obtain ⟨u, u1, u2, u3, u4⟩ := n1 k; obtain ⟨v, v1, v2, v3, v4⟩ := n4 k'
      exact AB' (key W.hA.1 W.swapB.hB.1 u1 v1 u2 u3 u4 v4 v3)
    have x4 : Near x A' b → ¬Near x B a := fun k k' => by
      obtain ⟨u, u1, u2, u3, u4⟩ := n2 k; obtain ⟨v, v1, v2, v3, v4⟩ := n3 k'
      exact A'B (key W.swapA.hA.1 W.hB.1 u1 v1 u2 u3 u4 v4 v3)
    have x5 : Near x A' b → ¬Near x B' a := fun k k' => by
      obtain ⟨u, u1, u2, u3, u4⟩ := n2 k; obtain ⟨v, v1, v2, v3, v4⟩ := n4 k'
      exact A'B' (key W.swapA.hA.1 W.swapB.hB.1 u1 v1 u2 u3 u4 v4 v3)
    have x6 : Near x B a → ¬Near x B' a := fun k k' => by
      obtain ⟨u, u1, u2, u3, u4⟩ := n3 k; obtain ⟨v, v1, v2, v3, v4⟩ := n4 k'
      exact W.b_ne (key W.hB.1 W.swapB.hB.1 u1 v1 u2 u4 u3 v4 v3)
    rw [ite_eq_right h]
    by_cases k1 : Near x A b <;> by_cases k2 : Near x A' b <;> by_cases k3 : Near x B a <;> by_cases k4 : Near x B' a <;> simp_all

end Wings

/-- The wing `X` of `a` is good: `g = 0`, or `g = 1` and another centre is interior. -/
def GoodWing (x : V → E) (b d : V) (X : Finset V) : Prop :=
  (missed (orthGraph x) X).card ≤ 1 ∧ ((missed (orthGraph x) X).card = 1 → ¬Near x X b ∨ ¬Near x X d)

/-- **The choice of the wing.** -/
theorem Separate.good_wing {a b d : V} (N : Separate x a b d) (H : LastPattern.EightBound) :
    ∃ a b d X, Separate x a b d ∧ X ∈ bases 𝔾 ∧ a ∈ X ∧ GoodWing x b d X := by
  obtain ⟨A, A', B, B', D, D', W⟩ := N.wings
  by_contra hno
  push Not at hno
  have bad : ∀ {a b d A A' B B' D D'}, Wings x a b d A A' B B' D D' → 1 ≤ (missed 𝔾 A).card ∧
      (4 ≤ 2 * (missed 𝔾 A).card ∨ 2 ≤ (if Near x A b then 1 else 0) + if Near x A d then 1 else 0) ∧
      ((if Near x A b then 1 else 0) ≤ 1 ∧ (if Near x A d then 1 else 0) ≤ 1) := by
    intro a b d A A' B B' D D' W
    have h := hno a b d A W.N W.hA.1 W.hA.2
    unfold GoodWing at h
    push Not at h
    refine ⟨?_, ?_, by split_ifs <;> omega, by split_ifs <;> omega⟩
    · by_contra h0; have := (h (by omega)).1; omega
    · by_cases h1 : (missed 𝔾 A).card ≤ 1
      · obtain ⟨-, k1, k2⟩ := h h1; right; rw [ite_eq_left k1, ite_eq_left k2]
      · left; omega
  have av := W.average H
  obtain ⟨e2, eU⟩ := N.missed_le rfl rfl rfl
  have n1 := W.near_le
  have n2 := W.perm₂.near_le
  have n3 := W.perm₁.perm₂.near_le
  obtain ⟨p1, q1, r1, t1⟩ := bad W
  obtain ⟨p2, q2, r2, t2⟩ := bad W.swapA
  obtain ⟨p3, q3, r3, t3⟩ := bad W.perm₁
  obtain ⟨p4, q4, r4, t4⟩ := bad W.perm₁.swapA
  obtain ⟨p5, q5, r5, t5⟩ := bad W.perm₂.perm₁
  obtain ⟨p6, q6, r6, t6⟩ := bad W.perm₂.perm₁.swapA
  omega

/-! ### The form -/

theorem frame_names {X : Finset V} (hX : X ∈ bases 𝔾) {a : V} (ha : a ∈ X) : ∃ p : Fin 3 → V, p 0 = a ∧ Finset.univ.image p = X ∧
    ∀ i j, i ≠ j → (𝔾).Adj (p i) (p j) := by
  obtain ⟨b, c, ab, ac, bc, rfl⟩ := tri_mem (mem_bases.1 hX) ha
  refine ⟨![a, b, c], rfl, by ext z; simp [Fin.exists_fin_succ, eq_comm], fun i j hij => ?_⟩
  have k1 := ab
  have k2 := ac
  have k3 := bc
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact k1
    | exact k1.symm
    | exact k2
    | exact k2.symm
    | exact k3
    | exact k3.symm

/-- **Sections 2 and 3**: a good wing is the frame of a form. -/
theorem Separate.form {a b d : V} (N : Separate x a b d) {X : Finset V} (hX : X ∈ bases 𝔾) (ha : a ∈ X) (hg : GoodWing x b d X) :
    ∃ (p : Fin 3 → V) (e : Fin 3 → E), ThreeForm 𝔾 (placeOf x e) p (logOf x e) b d := by
  have S := N.C.covered
  obtain ⟨p, rfl, im, adj⟩ := frame_names hX ha
  obtain ⟨e, he, hp⟩ := frame_of (x := x) S.ks.ne_zero adj
  have P := placed_of (SixResidual.ks_rays S.ks) he hp
  have tr : (triples 𝔾 (placeOf x e)).card = (missed 𝔾 X).card := by rw [triples_eq S he hp, im]
  have jp : ∀ i j, Joined x (p i) (p j) := fun i j => ⟨X, hX, im ▸ Finset.mem_image_of_mem p (Finset.mem_univ i), im ▸ Finset.mem_image_of_mem p (Finset.mem_univ j)⟩
  have priv : ∀ i, i ≠ 0 → ¬IsShared 𝔾 (p i) := fun i hi =>
    N.mates_private N.C.sa (p i) (mate_iff.2 ⟨(adj i 0 hi).ne, jp 0 i⟩)
  have n0 : numBases 𝔾 (p 0) = 2 := by rw [nb S, ite_eq_left N.C.sa]
  have n1 : numBases 𝔾 (p 1) = 1 := by rw [nb S, ite_eq_right (priv 1 (by decide))]
  have n2 : numBases 𝔾 (p 2) = 1 := by rw [nb S, ite_eq_right (priv 2 (by decide))]
  have sc := fun i => sides_card S he hp i
  simp only [Fin.sum_univ_three, n0, n1, n2] at sc
  have s0 := sc 0
  have s1 := sc 1
  have s2 := sc 2
  rw [n0] at s0; rw [n1] at s1; rw [n2] at s2
  have k0 := kk_le_four S N.C.sa
  have k1 := kk_le_five S (priv 1 (by decide))
  have k2 := kk_le_five S (priv 2 (by decide))
  have hU := TwoThreefold.unc S.ks
  have ls := least_le P hU
  rw [tr] at ls
  have g1 := hg.1
  have low : ∀ i, 2 ≤ (sides 𝔾 (placeOf x e) p i).card := by
    unfold least at ls
    split_ifs at ls with c1 c2 c3 <;> first
      | omega
      | (rintro i
         rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;> omega)
  -- the extra neighbours of an unpaired normal
  have cs : ∀ i h, Unpaired 𝔾 (placeOf x e) i h → ¬Further 𝔾 (placeOf x e) h →
      ¬IsShared 𝔾 h ∧ mm 𝔾 h = 1 ∧ Partner 𝔾 h (p i) := by
    intro i h hu hf
    obtain ⟨⟨s, hs⟩, -⟩ := hu
    have m1 : ¬2 ≤ mm 𝔾 h := fun k => hf (further_of_two S he hp hs k)
    have hpr : ¬IsShared 𝔾 h := fun k => m1 (N.two k)
    have m2 := extra_private S hpr
    obtain ⟨w, hw⟩ := Finset.card_pos.1 m2
    have hw := mem_partners.1 hw
    have : w = p i := by by_contra k; exact hf (further_of S he hp hs hw k)
    exact ⟨hpr, by omega, this ▸ hw⟩
  refine ⟨p, e, ⟨⟨P, hU, N.C.rays, S.eleven, S.flat, fun i => ?_, fun v h => extra_private S h, fun v h => kk_le_five S h,
    fun v h => kk_le_four S h, fun v w h => kk_pair S h⟩, N.C.shared, ⟨N.C.ab, N.C.ad, N.C.bd⟩, ?_, fun v h => N.two h, by rw [tr]; exact g1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact TwoThreefold.groups_of (SixResidual.ks_rays S.ks) he hp S.ks i (TwoThreefold.five_free S.ks N.C.rays.le (p i))
  · intro t ht u hu v hv su sv
    by_contra hne
    exact N.mates_private su v (mate_iff.2 ⟨Ne.symm hne, t, ht, hu, hv⟩) sv
  · intro h
    rw [tr] at h
    -- a centre without a neighbour in `X` is interior
    have key : ∀ v, IsShared 𝔾 v → v ≠ p 0 → ¬Near x X v → ∃ q, placeOf x e v = inner q := by
      intro v hv hne hn
      have mem : ∀ i, p i ∈ X := fun i => im ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)
      rcases hpl : placeOf x e v with i | ⟨i, s⟩ | q
      · obtain rfl := (P.axis_iff i v).1 hpl
        by_cases hi : i = 0
        · exact absurd (hi ▸ rfl) hne
        · exact absurd hv (priv i hi)
      · exact absurd ⟨p i, mem i, (P.of_plane hpl).symm.symm⟩ hn
      · exact ⟨q, rfl⟩
    rcases hg.2 h with k | k
    · obtain ⟨q, hq⟩ := key b N.C.sb N.C.ab.symm k; exact ⟨q, Or.inl hq⟩
    · obtain ⟨q, hq⟩ := key d N.C.sd N.C.ad.symm k; exact ⟨q, Or.inr hq⟩
  · intro i
    refine ⟨low i, ?_⟩
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;> omega
  · intro i h hi hu
    by_contra hf
    obtain ⟨c1, c2, c3⟩ := cs i h hu hf
    exact source_private S c1 c2 c3 (adj i 0 hi) N.C.sa
  · intro h h' hne hu hu'
    by_contra hf
    push Not at hf
    obtain ⟨c1, c2, c3⟩ := cs 0 h hu hf.1
    obtain ⟨d1, d2, d3⟩ := cs 0 h' hu' hf.2
    exact hne (source_unique S c1 d1 c2 d2 c3 d3)
  · intro h hu hf
    obtain ⟨c1, c2, c3⟩ := cs 0 h hu hf
    exact ⟨c1, fun w hw => source_private S c1 c2 c3 hw.1⟩

/-- **The theorem of 056m**, from 057k and the search. -/
theorem noThree (H : LastPattern.EightBound) (Q : ThreeSearch) : NoThree := by
  intro V _ x a b d C h1 h2 h3
  obtain ⟨a, b, d, X, N, hX, ha, hg⟩ := (Separate.mk C h1 h2 h3).good_wing H
  obtain ⟨p, e, F⟩ := N.form hX ha hg
  exact Q _ _ _ _ _ _ F

end TwelveThroughThirty
