import ForcedTwentyEight.Count

/-!
# 28 rays: no pair (057e, sections 4 to 6)
-/

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
open Classical TriangleRules

namespace ForcedTwentyEight

open EndPrices
open ManyMates hiding capV capV_eq contacts_at untouched_eq
open EndpointCaps (Sh mem_Sh)
open ThreeForced (cmates card_cmates cmates_adj cmates_symm capV load)
open PentagonCut (ForcedAt ColoursList)
open HighMultiplicity (mult zz)
open FlatBudget (mem_through)
open NoFourfold (through)
open ReflectedRepairs (ex)
open VirtualContact
open VirtualContact.Pair (use ch te h use_shared ch_symm)

variable {V : Type} [Fintype V] {x : V → E} {a b : V}

local notation "𝔾" => orthGraph x

section
variable (P : Pair x (bases (orthGraph x)) a b)
include P

lemma nb (v : V) : numBases 𝔾 v = mult (bases 𝔾) v := by
  unfold numBases HighMultiplicity.mult NoFourfold.through SharedWinner.basesAt; congr

lemma sh_iff (v : V) : IsShared 𝔾 v ↔ NoFourfold.Shared (bases 𝔾) v := by
  rw [NoFourfold.shared_iff]
  have := nb P v
  unfold HighMultiplicity.mult numBases at this
  unfold IsShared SharedWinner.Shared
  rw [this]

lemma sh_mult (v : V) : NoFourfold.Shared (bases 𝔾) v ↔ 2 ≤ mult (bases 𝔾) v := NoFourfold.shared_iff

lemma flat (h2 : ∀ v, mult (bases 𝔾) v ≤ 2) : Flat 𝔾 := fun v => by have := P.one_le v; have := h2 v; rw [nb P]; omega

lemma br : BowTies.IsRays x := ⟨P.rays.ne_zero, P.rays.not_parallel⟩

/-- A neighbour of a terminal is private. -/
lemma nbr {v u : V} (hv : v = a ∨ v = b) (h : (𝔾).Adj v u) : ¬IsShared 𝔾 u := fun hs => by
  have := P.priv u (by rcases hv with rfl | rfl; exacts [Or.inl h, Or.inr h])
  have := (sh_mult P u).1 ((sh_iff P u).1 hs); omega

lemma term_a (h2 : ∀ v, mult (bases 𝔾) v ≤ 2) (hs : IsShared 𝔾 a) :
    2 * ch x (bases 𝔾) a b a ≤ ((1121400 + 52480 * use x (bases 𝔾) a : ℤ) : ℝ) ∧
      (3 ≤ ex 𝔾 (bases 𝔾) a → 2 * ch x (bases 𝔾) a b a ≤ ((1073060 + 52480 * use x (bases 𝔾) a : ℤ) : ℝ)) := by
  have hs' := (sh_iff P a).1 hs
  have m2 : mult (bases 𝔾) a = 2 := le_antisymm (h2 a) ((sh_mult P a).1 hs')
  have hu : use x (bases 𝔾) a = 2 + 3 * ex 𝔾 (bases 𝔾) a := by unfold use; rw [ite_eq_left hs', m2, P.no_mates]; push_cast; ring
  obtain ⟨t1, t2⟩ := terminal_shared (br P) (flat P h2) hs (fun u hu => nbr P (Or.inl rfl) hu) P.low
  rw [P.ch_a, hu]
  constructor
  · push_cast; linarith
  · intro h3; have := t2 h3; push_cast; linarith

/-- The sum of the prices of the two terminals. -/
lemma term (h2 : ∀ v, mult (bases 𝔾) v ≤ 2) {v : V} (hv : v = a ∨ v = b) (hs : IsShared 𝔾 v) :
    2 * ch x (bases 𝔾) a b v ≤ ((1121400 + 52480 * use x (bases 𝔾) v : ℤ) : ℝ) ∧
      (3 ≤ ex 𝔾 (bases 𝔾) v → 2 * ch x (bases 𝔾) a b v ≤ ((1073060 + 52480 * use x (bases 𝔾) v : ℤ) : ℝ)) := by
  rcases hv with rfl | rfl
  · exact term_a P h2 hs
  · rw [← ch_symm]; exact term_a P.symm h2 hs

/-- Two centres: the combinatorial setting. -/
lemma two_of {c d : V} (hcd : c ≠ d) (hc : mult (bases 𝔾) c = 2) (hd : mult (bases 𝔾) d = 2) (only : ∀ v, NoFourfold.Shared (bases 𝔾) v ↔ v = c ∨ v = d) :
    Two x (bases 𝔾) c d := by
  have sh : ∀ {v s t}, s ∈ bases 𝔾 → t ∈ bases 𝔾 → v ∈ s → v ∈ t → s ≠ t → v = c ∨ v = d := fun {v s t} hs ht h1 h2 hne =>
    (only v).1 ((sh_mult P v).2 (Finset.one_lt_card_iff.2 ⟨s, t, mem_through.2 ⟨hs, h1⟩, mem_through.2 ⟨ht, h2⟩, hne⟩))
  refine ⟨⟨P.rays, P.base, ?_⟩, P.ten, hcd, hc, hd, fun v s hs t ht h1 h2 h3 => sh hs ht h1 h2 h3⟩
  intro s hs t ht r hr d1 d2 d3 p hp q hq w hw ⟨o1, o2, o3⟩
  have n1 : p ≠ q := by rintro rfl; exact Finset.disjoint_left.1 d1 hp hq
  have n2 : p ≠ w := by rintro rfl; exact Finset.disjoint_left.1 d2 hp hw
  have n3 : q ≠ w := by rintro rfl; exact Finset.disjoint_left.1 d3 hq hw
  have B : ({p, q, w} : Finset V) ∈ bases 𝔾 := base_of ⟨n1, o1⟩ ⟨n2, o2⟩ ⟨n3, o3⟩
  have kp := sh B hs (by simp) hp (by rintro e; exact Finset.disjoint_left.1 d1 (by rw [← e]; simp : q ∈ s) hq)
  have kq := sh B ht (by simp) hq (by rintro e; exact Finset.disjoint_left.1 d1 hp (by rw [← e]; simp : p ∈ t))
  have kw := sh B hr (by simp) hw (by rintro e; exact Finset.disjoint_left.1 d2 hp (by rw [← e]; simp : p ∈ r))
  rcases kp with rfl | rfl <;> rcases kq with rfl | rfl <;> rcases kw with rfl | rfl <;> simp at n1 n2 n3 hcd

/-- **Two centres in separate bases.** -/
theorem no_separate (hV : Fintype.card V = 28) (fa : ForcedAt x (bases 𝔾) a) (fb : ForcedAt x (bases 𝔾) b) {c d : V} (hcd : c ≠ d)
    (hc : mult (bases 𝔾) c = 2) (hd : mult (bases 𝔾) d = 2) (only : ∀ v, NoFourfold.Shared (bases 𝔾) v ↔ v = c ∨ v = d)
    (sep : ∀ t ∈ bases 𝔾, ¬(c ∈ t ∧ d ∈ t)) : False := by
  have Z := two_of P hcd hc hd only
  have h2 : ∀ v, mult (bases 𝔾) v ≤ 2 := fun v => by
    by_cases h : NoFourfold.Shared (bases 𝔾) v
    · rcases (only v).1 h with rfl | rfl <;> omega
    · have := mt (sh_mult P v).2 h; omega
  have sc := (only c).2 (Or.inl rfl)
  have sd := (only d).2 (Or.inr rfl)
  have e : Finset.univ.filter (NoFourfold.Shared (bases 𝔾)) = {c, d} := by ext v; simp [only v]
  have hh : h (bases 𝔾) = 2 := by unfold Pair.h; rw [e, Finset.card_pair hcd]
  have z : ∀ v, NoFourfold.Shared (bases 𝔾) v → zz (bases 𝔾) v = 0 := fun v hv => by
    rw [← HighMultiplicity.card_mates P.lin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := HighMultiplicity.mem_mates.1 hu
    rcases (only v).1 hv with rfl | rfl <;> rcases (only u).1 h4 with rfl | rfl
    exacts [h3 rfl, sep t ht ⟨h1, h2⟩, sep t ht ⟨h2, h1⟩, h3 rfl]
  -- the prices
  have other : ∀ v, NoFourfold.Shared (bases 𝔾) v → ¬(v = a ∨ v = b) → 2 * ch x (bases 𝔾) a b v ≤ ((548570 + 52480 * use x (bases 𝔾) v : ℤ) : ℝ) := fun v hv nt => by
    obtain ⟨p1, p2⟩ := other_le P hv nt
    have z' := (HighMultiplicity.zz_eq P.base hv).1
    rw [z v hv] at z'
    have m2 : mult (bases 𝔾) v = 2 := le_antisymm (h2 v) ((sh_mult P v).1 hv)
    have u90 := P.use_le v
    rw [show HighMultiplicity.occ (bases 𝔾) 2 v = 0 by omega, show HighMultiplicity.occ (bases 𝔾) 3 v = 0 by omega, m2] at p1 p2
    rw [p2] at u90 ⊢
    exact p1.trans (Int.cast_le.2 ((price2_le (b := 0) (c := 0) (by norm_num) (by norm_num) u90).trans (by norm_num [price2])))
  -- the missing contacts
  have M4 := Z.two_missing
  have ev := Two.card_even (x := x) (T := bases 𝔾)
  have B0 := besides_nonneg P
  have six : (6:ℤ) ≤ besides x (bases 𝔾) + (missing x (bases 𝔾)).card := by
    by_cases h4 : (missing x (bases 𝔾)).card ≤ 4
    · have := two_besides P hc hd ⟨hcd, Z.orth_of_two sep h4⟩ sep
      have : (4:ℤ) ≤ (missing x (bases 𝔾)).card := by exact_mod_cast M4
      linarith
    · obtain ⟨k, hk⟩ := ev
      have : (6:ℤ) ≤ (missing x (bases 𝔾)).card := by exact_mod_cast (by omega : 6 ≤ (missing x (bases 𝔾)).card)
      linarith
  by_cases tc : c = a ∨ c = b
  · by_cases td : d = a ∨ d = b
    · -- both terminals are centres
      have cf : ForcedAt x (bases 𝔾) c := by rcases tc with rfl | rfl <;> assumption
      have df : ForcedAt x (bases 𝔾) d := by rcases td with rfl | rfl <;> assumption
      have low : ThreeSquares.cosSq (x c) (x d) ≤ 1 / 9 := by
        rcases tc with rfl | rfl <;> rcases td with rfl | rfl
        exacts [(hcd rfl).elim, cosSq_le P.low, cosSq_le P.symm.low, (hcd rfl).elim]
      have nz : ⟪x c, x d⟫_ℝ ≠ 0 := fun h0 => nbr P tc ⟨hcd, h0⟩ ((sh_iff P d).2 sd)
      have eight : 8 ≤ (missing x (bases 𝔾)).card ∨ 3 ≤ ex 𝔾 (bases 𝔾) c ∧ 3 ≤ ex 𝔾 (bases 𝔾) d := by
        by_cases h6 : (missing x (bases 𝔾)).card ≤ 6
        · obtain ⟨p, p0, p1, p2⟩ := Z.cross sep cf df low nz
          exact Or.inr ⟨Z.three_extra P.cov sep h6 p0 p2, Z.symm.three_extra P.cov (fun t ht k => sep t ht ⟨k.2, k.1⟩) h6 (missing_symm p p0) p1⟩
        · obtain ⟨k, hk⟩ := ev; exact Or.inl (by omega)
      have te1 : te a b c = 1 := ite_eq_left tc
      have te2 : te a b d = 1 := ite_eq_left td
      rcases eight with h8 | ⟨e1, e2⟩
      · have t := total P (fun _ => 1121400) fun v hv => by
          rcases (only v).1 hv with rfl | rfl
          exacts [(term P h2 tc ((sh_iff P _).2 hv)).1, (term P h2 td ((sh_iff P _).2 hv)).1]
        rw [e, Finset.sum_pair hcd, Finset.sum_pair hcd, te1, te2, hh, hV] at t
        have : (8:ℤ) ≤ (missing x (bases 𝔾)).card := by exact_mod_cast h8
        push_cast at t; linarith
      · have t := total P (fun _ => 1073060) fun v hv => by
          rcases (only v).1 hv with rfl | rfl
          exacts [(term P h2 tc ((sh_iff P _).2 hv)).2 e1, (term P h2 td ((sh_iff P _).2 hv)).2 e2]
        rw [e, Finset.sum_pair hcd, Finset.sum_pair hcd, te1, te2, hh, hV] at t
        push_cast at t; linarith
    · have te1 : te a b c = 1 := ite_eq_left tc
      have te2 : te a b d = 0 := ite_eq_right td
      have t := total P (fun v => if v = c then 1121400 else 548570) fun v hv => by
        rcases (only v).1 hv with rfl | rfl
        · rw [ite_eq_left rfl]; exact (term P h2 tc ((sh_iff P _).2 hv)).1
        · rw [ite_eq_right hcd.symm]; exact other _ hv td
      rw [e, Finset.sum_pair hcd, Finset.sum_pair hcd, te1, te2, hh, hV, ite_eq_left rfl, ite_eq_right hcd.symm] at t
      push_cast at t; linarith
  · by_cases td : d = a ∨ d = b
    · have te1 : te a b c = 0 := ite_eq_right tc
      have te2 : te a b d = 1 := ite_eq_left td
      have t := total P (fun v => if v = d then 1121400 else 548570) fun v hv => by
        rcases (only v).1 hv with rfl | rfl
        · rw [ite_eq_right hcd]; exact other _ hv tc
        · rw [ite_eq_left rfl]; exact (term P h2 td ((sh_iff P _).2 hv)).1
      rw [e, Finset.sum_pair hcd, Finset.sum_pair hcd, te1, te2, hh, hV, ite_eq_left rfl, ite_eq_right hcd] at t
      push_cast at t; linarith
    · have te1 : te a b c = 0 := ite_eq_right tc
      have te2 : te a b d = 0 := ite_eq_right td
      have t := total P (fun _ => 548570) fun v hv => by
        rcases (only v).1 hv with rfl | rfl
        exacts [other _ hv tc, other _ hv td]
      rw [e, Finset.sum_pair hcd, Finset.sum_pair hcd, te1, te2, hh, hV] at t
      push_cast at t; linarith

/-- The unordered pairs that `Turns.untouched` counts are at least half of the ordered ones. -/
lemma missing_le : (missing x (bases 𝔾)).card ≤ 2 * Turns.untouched x (bases 𝔾) := by
  unfold Turns.untouched
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p : Finset V × Finset V => ({p.1, p.2} : Finset (Finset V))) (fun p hp => ?_) 2 fun q _ => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := mem_missing.1 hp
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_powersetCard.2 ⟨by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption,
      Finset.card_pair h3⟩, fun B hB C hC hne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB hC
    rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
    exacts [(hne rfl).elim, h4, h4.symm, (hne rfl).elim]
  · by_contra hn
    push Not at hn
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < ((missing x (bases 𝔾)).filter fun p => ({p.1, p.2} : Finset (Finset V)) = q).card)
    have sub : ((missing x (bases 𝔾)).filter fun p => ({p.1, p.2} : Finset (Finset V)) = q) ⊆ {p, p.swap} := fun r hr => by
      obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      have ne := missing_ne r r1
      rw [← p2] at r2
      have k1 : r.1 = p.1 ∨ r.1 = p.2 := by have : r.1 ∈ ({p.1, p.2} : Finset (Finset V)) := by rw [← r2]; simp
                                            simpa using this
      have k2 : r.2 = p.1 ∨ r.2 = p.2 := by have : r.2 ∈ ({p.1, p.2} : Finset (Finset V)) := by rw [← r2]; simp
                                            simpa using this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
      · exact (ne (k1.trans k2.symm)).elim
      · exact Or.inl (Prod.ext k1 k2)
      · exact Or.inr (Prod.ext k1 k2)
      · exact (ne (k1.trans k2.symm)).elim
    have := (Finset.card_le_card sub).trans Finset.card_le_two
    omega

/-- **Two centres in a common base.** -/
theorem no_common (hV : Fintype.card V = 28) (fa : ForcedAt x (bases 𝔾) a) (fb : ForcedAt x (bases 𝔾) b) {c d : V} (hcd : c ≠ d)
    (hc : mult (bases 𝔾) c = 2) (hd : mult (bases 𝔾) d = 2) (only : ∀ v, NoFourfold.Shared (bases 𝔾) v ↔ v = c ∨ v = d)
    {t : Finset V} (ht : t ∈ bases 𝔾) (ct : c ∈ t) (dt : d ∈ t) : False := by
  have Z := two_of P hcd hc hd only
  have M6 := (Z.common ht ct dt).trans (missing_le P)
  have h2 : ∀ v, mult (bases 𝔾) v ≤ 2 := fun v => by
    by_cases h : NoFourfold.Shared (bases 𝔾) v
    · rcases (only v).1 h with rfl | rfl <;> omega
    · have := mt (sh_mult P v).2 h; omega
  have onl : ∀ v, IsShared 𝔾 v ↔ v = c ∨ v = d := fun v => (sh_iff P v).trans (only v)
  have hf := flat P h2
  have hr := br P
  have sq := TurnsHarmonic.noSq (x := x) hr
  have adj : (𝔾).Adj c d := (mem_bases.1 ht).isClique ct dt hcd
  have npa : ∀ v, v = a ∨ v = b → ¬IsShared 𝔾 v := fun v hv hs => by
    rcases (onl v).1 hs with rfl | rfl
    · exact nbr P hv adj ((onl _).2 (Or.inr rfl))
    · exact nbr P hv adj.symm ((onl _).2 (Or.inl rfl))
  have hk : ∀ v, numBases 𝔾 v + kk 𝔾 v ≤ 6 := fun v => by
    rw [← touched_flat hf sq v]
    have f4 := far_four P.rays P.base P.ne fa fb v
    have d : Disjoint (touched 𝔾 v) (farB x (bases 𝔾) v) := Finset.disjoint_left.2 fun t h1 h2 => by
      obtain ⟨-, u, hu, h3⟩ := Finset.mem_filter.1 h1
      exact (mem_farB.1 h2).2.2 u hu h3.2
    have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (fun t ht => (mem_farB.1 ht).1) : touched 𝔾 v ∪ farB x (bases 𝔾) v ⊆ bases 𝔾)
    rw [Finset.card_union_of_disjoint d, P.ten] at this
    omega
  have eS : Sh 𝔾 = {c, d} := by ext v; rw [mem_Sh, onl]; simp
  have hw : (Sh 𝔾).card = 2 := by rw [eS, Finset.card_pair hcd]
  have np : ¬Partner 𝔾 c d := fun h => (partner_iff.1 h).2 ⟨t, ht, ct, dt⟩
  have np' : ¬Partner 𝔾 d c := fun h => (partner_iff.1 h).2 ⟨t, ht, dt, ct⟩
  have q0 : ∀ {c : V}, (∀ u, Partner 𝔾 c u → ¬IsShared 𝔾 u) → qq 𝔾 c = 0 := fun {c} h =>
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu => h u (TurnsHarmonic.mem_par.1 (Finset.mem_filter.1 hu).1) (Finset.mem_filter.1 hu).2)
  have S : Ten x 10 := by
    refine ⟨hr, hf, P.ten, fun {c} hc => ?_, fun {c} hc => ?_, fun {v} hv => q0 fun u hu hs => ?_, fun {u} hu => ?_⟩
    · have := hk c; rw [numBases_eq hf, ite_eq_left hc] at this; omega
    · have := hk c; rw [numBases_eq hf, ite_eq_right hc] at this; omega
    · rcases (onl v).1 hv with rfl | rfl <;> rcases (onl u).1 hs with rfl | rfl
      exacts [hu.1.ne rfl, np hu, np' hu, hu.1.ne rfl]
    · refine Finset.card_le_one.2 fun p hp q hq => ?_
      by_contra hne
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      have p1 := partner_iff.1 (TurnsHarmonic.mem_par.1 p1)
      have q1 := partner_iff.1 (TurnsHarmonic.mem_par.1 q1)
      rcases (onl p).1 p2 with rfl | rfl <;> rcases (onl q).1 q2 with rfl | rfl
      · exact hne rfl
      · exact p1.2 ⟨t, ht, mem_of_two sq ht ct dt hne p1.1 q1.1, ct⟩
      · exact p1.2 ⟨t, ht, mem_of_two sq ht ct dt (Ne.symm hne) q1.1 p1.1, dt⟩
      · exact hne rfl
  have cm : ∀ {c d : V}, c ≠ d → c ∈ t → d ∈ t → (∀ v, IsShared 𝔾 v ↔ v = c ∨ v = d) → EndPrices.zz 𝔾 c = 1 := fun {c d} hcd ct dt onl => by
    rw [← card_cmates, Finset.card_eq_one]
    refine ⟨d, ?_⟩
    ext u
    rw [Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨h1, h2⟩ := cmates_adj hu
      exact ((onl u).1 h2).resolve_left h1.ne'
    · rintro rfl
      refine Finset.mem_filter.2 ⟨?_, (onl _).2 (Or.inr rfl)⟩
      simp only [EndPrices.mates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(mem_bases.1 ht).isClique ct dt hcd, fun hp => (partner_iff.1 hp).2 ⟨t, ht, ct, dt⟩⟩
  have s1 := sv27_one S ((onl c).2 (Or.inl rfl)) (cm hcd ct dt onl)
  have s2 := sv27_one S ((onl d).2 (Or.inr rfl)) (cm hcd.symm dt ct fun v => (onl v).trans or_comm)
  have m : ∑ v ∈ Sh 𝔾, sv27 x v ≤ 355040 := by rw [eS, Finset.sum_pair hcd]; linarith
  have qa : qq 𝔾 a = 0 := q0 fun u hu => nbr P (Or.inl rfl) hu.1
  have qb : qq 𝔾 b = 0 := q0 fun u hu => nbr P (Or.inr rfl) hu.1
  have t := total27 S P.ne (npa a (Or.inl rfl)) (npa b (Or.inr rfl)) qa qb P.low P.symm.low P.forced
  have c := contacts_private S
  have hn := (counts hf).1
  have hs' : numShared 𝔾 = 2 := hw
  rw [hs', hV] at hn
  have e : numPrivate 𝔾 = 26 := by omega
  have e2 : ∑ v ∈ Sh 𝔾, sv27 x v = ∑ v ∈ Sh 𝔾, (capV x v + mm 𝔾 v * fee x v) - 50640 * ∑ v ∈ Sh 𝔾, (load x v : ℝ) := by
    unfold sv27; rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have h0 : (3 : ℝ) ≤ (Turns.untouched x (bases 𝔾) : ℝ) := by exact_mod_cast (by omega : 3 ≤ Turns.untouched x (bases 𝔾))
  rw [hw, show ((10 : ℕ).choose 2 : ℝ) = 45 by norm_num [Nat.choose]] at c
  rw [c, e] at t
  rw [e2] at m
  push_cast at t
  linarith

/-- **No pair on 28 rays.** -/
theorem no_pair (hV : Fintype.card V = 28) (fa : ForcedAt x (bases 𝔾) a) (fb : ForcedAt x (bases 𝔾) b) : False := by
  rcases shapes P hV with ⟨c, h3, only⟩ | ⟨c, d, hcd, hc, hd, only⟩
  · exact no_three P hV h3 only
  · by_cases sep : ∀ t ∈ bases 𝔾, ¬(c ∈ t ∧ d ∈ t)
    · exact no_separate P hV fa fb hcd hc hd only sep
    · push Not at sep
      obtain ⟨t, ht, h1, h2⟩ := sep
      exact no_common P hV fa fb hcd hc hd only ht h1 h2

end

end ForcedTwentyEight
