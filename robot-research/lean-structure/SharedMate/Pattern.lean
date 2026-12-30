import SharedMate.Rows
import SharedMate.Finite
import BowTies.Main

/-!
# Every uncolourable configuration gives a pattern (`Conf.abs`)
-/

open scoped InnerProductSpace

namespace SharedMate

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

open Classical TriangleRules NoFourfold

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {z : ℕ → V}

namespace Conf
variable (H : Conf x T z)
include H

/-! ### Two groups -/

lemma centres_of {t : Finset V} (ht : t ∈ T) : t.filter (fun p => p ∉ P T z) = ({z 0, z 1, z 2} : Finset V).filter (· ∈ t) := by
  ext p
  simp only [Finset.mem_filter, mem_P, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, k⟩; refine ⟨?_, h⟩
    by_contra n; push Not at n; exact k ⟨⟨t, ht, h⟩, n⟩
  · rintro ⟨k, h⟩; refine ⟨h, fun ⟨_, n⟩ => ?_⟩; tauto

/-- The number of centres of `t` that are extra neighbours of `p`. -/
lemma cnt3_eq {t : Finset V} (ht : t ∈ T) (p : V) :
    Dat.cnt3 (gb z t) (uu x T z p) = (((t.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card : ℤ) := by
  have i : ∀ c < 3, ind (bit (gb z t) c && bit (uu x T z p) c) = ((if z c ∈ t then if Extra (orthGraph x) T p (z c) then 1 else 0 else 0 : ℕ) : ℤ) := by
    intro c hc
    have h1 := bit_g (z := z) (t := t) hc
    have h2 := bit_u (x := x) (T := T) (z := z) (p := p) hc
    by_cases a : z c ∈ t <;> by_cases b : Extra (orthGraph x) T p (z c)
    · rw [h1.2 a, h2.2 b]; simp [a, b, ind]
    · rw [Bool.eq_false_iff.2 (fun k => b (h2.1 k))]; simp [b, ind]
    · rw [Bool.eq_false_iff.2 (fun k => a (h1.1 k))]; simp [a, ind]
    · rw [Bool.eq_false_iff.2 (fun k => a (h1.1 k))]; simp [a, ind]
  unfold Dat.cnt3
  rw [i 0 (by norm_num), i 1 (by norm_num), i 2 (by norm_num), H.centres_of ht, Finset.card_filter, Finset.sum_filter,
    Finset.sum_insert (by simp [H.ne01, H.ne02]), Finset.sum_pair H.ne12]
  push_cast; ring

lemma qq_bases (a b : ℕ) : qq x T z a b = ∑ t ∈ T.filter (fun t => gb z t = a), ∑ s ∈ T.filter (fun s => gb z s = b),
    ∑ p ∈ t.filter (· ∈ P T z), ((s.filter (· ∈ P T z)).filter (Extra (orthGraph x) T p)).card := by
  unfold qq
  rw [H.sum_group]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.filter_filter, Finset.card_filter, H.sum_group]
  simp only [Finset.card_filter]

lemma Q_row {a b : ℕ} (ha : a ∈ grps) (hb : b ∈ grps) (h : (dat x T z).zero a b = false) :
    (qq x T z a b : ℤ) + (if a = b then 0 else ∑ p ∈ P T z, (dat x T z).wQ a b (hh T z p) (uu x T z p)) ≤ (dat x T z).bQ a b := by
  have na := H.nn_eq a ha
  have nb := H.nn_eq b hb
  set Ta := T.filter fun t => gb z t = a with hTa
  set Tb := T.filter fun t => gb z t = b with hTb
  have ca : Ta.card = (dat x T z).N a := na
  have cb : Tb.card = (dat x T z).N b := nb
  by_cases hab : a = b
  · subst hab
    have a0 : a = 0 := by
      by_contra k
      simp [Dat.zero, k] at h
    rw [ite_eq_left rfl, add_zero, H.qq_bases, ← hTa]
    unfold Dat.bQ
    rw [ite_eq_left (by simp)]
    have : ∑ t ∈ Ta, ∑ s ∈ Ta, ∑ p ∈ t.filter (· ∈ P T z), ((s.filter (· ∈ P T z)).filter (Extra (orthGraph x) T p)).card ≤
        ∑ t ∈ Ta, ∑ s ∈ Ta, if s = t then 0 else 1 := by
      refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s hs => ?_
      have ht' := (Finset.mem_filter.1 ht).1
      have hs' := (Finset.mem_filter.1 hs).1
      split_ifs with e
      · subst e
        refine (Finset.sum_eq_zero fun p hp => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun r hr k => ?_)).le
        exact k.2 s hs' (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hr).1
      · refine le_trans ?_ (H.pair_le ht' hs')
        exact (Finset.sum_le_sum fun p _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have c : ∑ t ∈ Ta, ∑ s ∈ Ta, (if s = t then 0 else 1) = Ta.card * (Ta.card - 1) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.card_erase_of_mem ht, ← Finset.filter_ne', Finset.card_filter]
      exact Finset.sum_congr rfl fun s _ => by by_cases e : s = t <;> simp [e]
    rw [c, ca] at this
    refine le_trans (Int.ofNat_le.2 this) (le_of_eq ?_)
    rcases Nat.eq_zero_or_pos ((dat x T z).N a) with e | e
    · rw [e]; simp
    · push_cast [Nat.cast_sub e]; ring
  · rw [ite_eq_right hab]
    unfold Dat.bQ
    rw [ite_eq_right (by simpa using hab)]
    have e1 : ∑ p ∈ P T z, (dat x T z).wQ a b (hh T z p) (uu x T z p) =
        ∑ t ∈ Ta, ∑ s ∈ Tb, (∑ p ∈ t.filter (· ∈ P T z), (((s.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card : ℤ) +
          ∑ p ∈ s.filter (· ∈ P T z), (((t.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card : ℤ)) := by
      unfold Dat.wQ
      simp only [beq_iff_eq, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter, H.sum_group]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← cb, ← Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
        rw [← s2, H.cnt3_eq s1]
      · rw [← Finset.sum_filter, H.sum_group, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← ca, ← Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
        rw [← s2, H.cnt3_eq s1]
    rw [e1, H.qq_bases, ← hTa, ← hTb, ← ca, ← cb]
    push_cast
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    have one : ∀ t ∈ Ta, ∀ s ∈ Tb, (∑ p ∈ t.filter (· ∈ P T z), (((s.filter (· ∈ P T z)).filter (Extra (orthGraph x) T p)).card : ℤ)) +
        (∑ p ∈ t.filter (· ∈ P T z), (((s.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card : ℤ) +
          ∑ p ∈ s.filter (· ∈ P T z), (((t.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card : ℤ)) ≤ 1 := by
      intro t ht s hs
      have k := H.pair_le (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 hs).1
      rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ P T z)] at k
      have k1 : ∀ p, (s.filter (Extra (orthGraph x) T p)).card = ((s.filter (· ∈ P T z)).filter (Extra (orthGraph x) T p)).card +
          ((s.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card := fun p => by
        rw [Finset.filter_comm, Finset.filter_comm (fun r => r ∉ P T z)]
        exact (Finset.card_filter_add_card_filter_not _).symm
      have k2 : ∑ p ∈ s.filter (· ∈ P T z), ((t.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card ≤
          ∑ p ∈ t.filter (fun p => p ∉ P T z), (s.filter (Extra (orthGraph x) T p)).card := by
        have : ∑ p ∈ s.filter (· ∈ P T z), ((t.filter fun r => r ∉ P T z).filter (Extra (orthGraph x) T p)).card =
            ∑ p ∈ t.filter (fun p => p ∉ P T z), ((s.filter (· ∈ P T z)).filter (Extra (orthGraph x) T p)).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by rw [extra_comm]
        rw [this]
        exact Finset.sum_le_sum fun p _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      rw [Finset.sum_congr rfl fun p _ => k1 p, Finset.sum_add_distrib] at k
      have k3 := (Nat.add_le_add_left k2 _).trans k
      rw [← add_assoc]; exact_mod_cast k3
    refine (Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s hs => one t ht s hs).trans (le_of_eq ?_)
    simp

lemma S_row {a b : ℕ} (hb : b ∈ grps) (sa : single a = true) :
    (qq x T z a b : ℤ) + ∑ p ∈ P T z, wS a b (hh T z p) (uu x T z p) ≤ (dat x T z).bS b := by
  have hc : cen a < 3 := by unfold cen; split_ifs <;> norm_num
  have ba : bit a (cen a) = true := by
    simp only [single, Bool.or_eq_true, beq_iff_eq] at sa
    rcases sa with (rfl | rfl) | rfl <;> decide
  have e : ∑ p ∈ P T z, wS a b (hh T z p) (uu x T z p) = ∑ p ∈ (P T z).filter (fun p => hh T z p = b),
      ((if Extra (orthGraph x) T p (z (cen a)) then 1 else 0 : ℕ) : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold wS
    have := bit_u (x := x) (T := T) (z := z) (p := p) hc
    by_cases h1 : hh T z p = b <;> by_cases h2 : Extra (orthGraph x) T p (z (cen a))
    · rw [this.2 h2]; simp [h1, h2, ind]
    · rw [Bool.eq_false_iff.2 fun k => h2 (this.1 k)]; simp [h2, ind]
    · simp [h1, ind]
    · simp [h1, ind]
  rw [e, H.qq_comm]
  unfold qq Dat.bS
  rw [← H.nn_eq b hb, ← H.card_group, Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have near : ∀ r ∈ P T z, hh T z r = a → (orthGraph x).Adj r (z (cen a)) := fun r hr h =>
    (H.adj_priv hc hr).2 (by rw [h, ba]; rfl)
  by_cases h : Extra (orthGraph x) T p (z (cen a))
  · have : (P T z).filter (fun r => hh T z r = a ∧ Extra (orthGraph x) T p r) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r hr ⟨h1, h2⟩ => H.no_common h h2.1 (near r hr h1).symm
    rw [this, ite_eq_left h]; simp
  · rw [ite_eq_right h]
    have : ((P T z).filter fun r => hh T z r = a ∧ Extra (orthGraph x) T p r).card ≤ 1 :=
      Finset.card_le_one.2 fun r hr s hs => by
        obtain ⟨r1, r2, r3⟩ := Finset.mem_filter.1 hr
        obtain ⟨s1, s2, s3⟩ := Finset.mem_filter.1 hs
        exact H.two_nbrs (P_ne (Finset.mem_filter.1 hp).1 hc) r3.1.symm (near r r1 r2) s3.1.symm (near s s1 s2)
    rw [add_zero]; exact_mod_cast this

/-- The two bases of `x` (or `y`) as a bow-tie. -/
lemma bowtie {c g : ℕ} (hc : c < 3) (r2 : (through T (z c)).card = 2)
    (hg : ∀ p ∈ P T z, hh T z p = g → bit (hh T z p) c = true) :
    ∃ W : Fin 5 → V, BowTies.IsBowTie x W ∧ (∀ i, ∃ t ∈ T, z c ∈ t ∧ W i ∈ t) ∧ ∀ p ∈ P T z, hh T z p = g → ∃ i, W i = p := by
  obtain ⟨s, t, hst, e⟩ := Finset.card_eq_two.1 r2
  obtain ⟨hs, cs⟩ := mem_through.1 (show s ∈ through T (z c) by rw [e]; simp)
  obtain ⟨ht, ct⟩ := mem_through.1 (show t ∈ through T (z c) by rw [e]; simp)
  obtain ⟨a, a', h1, h2, h3, es⟩ := TakeOver.others (H.base s hs) cs
  obtain ⟨b, b', k1, k2, k3, et⟩ := TakeOver.others (H.base t ht) ct
  have as : a ∈ s := by rw [es]; simp
  have as' : a' ∈ s := by rw [es]; simp
  have bt : b ∈ t := by rw [et]; simp
  have bt' : b' ∈ t := by rw [et]; simp
  have dis : ∀ {p r}, p ∈ s → r ∈ t → p ≠ z c → p ≠ r := by
    rintro p r hp hr hne rfl
    exact hst (two_common H.ns H.base hs ht hne hp cs hr ct)
  have sy : ∀ {p r}, (orthGraph x).Adj p r → BowTies.Orth x p r ∧ BowTies.Orth x r p := fun h => ⟨h.2, h.symm.2⟩
  have isb : ∀ {p q r}, (orthGraph x).Adj p q → (orthGraph x).Adj p r → (orthGraph x).Adj q r → BowTies.IsBase x ![p, q, r] := by
    intro p q r h1 h2 h3 i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    exacts [(sy h1).1, (sy h2).1, (sy h1).2, (sy h3).1, (sy h2).2, (sy h3).2]
  refine ⟨![z c, a, a', b, b'], ⟨?_, isb h1 h2 h3, isb k1 k2 k3⟩, ?_, ?_⟩
  · have n1 := h1.ne; have n2 := h2.ne; have n3 := h3.ne; have m1 := k1.ne; have m2 := k2.ne; have m3 := k3.ne
    have d1 := dis as bt n1.symm; have d2 := dis as bt' n1.symm; have d3 := dis as' bt n2.symm; have d4 := dis as' bt' n2.symm
    refine List.nodup_ofFn.1 ?_
    simp only [List.ofFn_succ, List.ofFn_zero]
    simp [Fin.succ, n1, n2, n3, m1, m2, m3, d1, d2, d3, d4]
  · intro i; fin_cases i
    exacts [⟨s, hs, cs, cs⟩, ⟨s, hs, cs, as⟩, ⟨s, hs, cs, as'⟩, ⟨t, ht, ct, bt⟩, ⟨t, ht, ct, bt'⟩]
  · intro p hp h
    obtain ⟨r, hr, pr, cr⟩ := (bit_h hc).1 (hg p hp h)
    have : r ∈ through T (z c) := mem_through.2 ⟨hr, cr⟩
    rw [e] at this
    have pc := P_ne hp hc
    rcases Finset.mem_insert.1 this with rfl | this
    · rw [es] at pr
      simp only [Finset.mem_insert, Finset.mem_singleton] at pr
      rcases pr with rfl | rfl | rfl
      exacts [absurd rfl pc, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rw [Finset.mem_singleton.1 this, et] at pr
      simp only [Finset.mem_insert, Finset.mem_singleton] at pr
      rcases pr with rfl | rfl | rfl
      exacts [absurd rfl pc, ⟨3, rfl⟩, ⟨4, rfl⟩]

/-- No perfect matching between the leaves of `x` and of `y`. -/
lemma pm_row (j : (dat x T z).j = false) : qq x T z 2 4 ≤ 3 := by
  have j' : ¬∃ t ∈ T, z 1 ∈ t ∧ z 2 ∈ t := of_decide_eq_false j
  obtain ⟨W, w1, w2, w3⟩ := H.bowtie (c := 1) (g := 2) (by norm_num) H.r1 fun p _ h => by rw [h]; decide
  obtain ⟨U, u1, u2, u3⟩ := H.bowtie (c := 2) (g := 4) (by norm_num) H.r2 fun p _ h => by rw [h]; decide
  have ap : BowTies.Apart W U := by
    intro i k e
    obtain ⟨s, hs, h1, h2⟩ := w2 i
    obtain ⟨t, ht, k1, k2⟩ := u2 k
    have st : s ≠ t := fun h => j' ⟨s, hs, h1, h ▸ k1⟩
    have two : 2 ≤ (through T (W i)).card := shared_iff.1 ⟨s, hs, t, ht, st, h2, e ▸ k2⟩
    by_cases a0 : W i = z 0
    · exact H.apart1 s hs (a0 ▸ h2) h1
    by_cases a1 : W i = z 1
    · exact j' ⟨t, ht, a1 ▸ e ▸ k2, k1⟩
    by_cases a2 : W i = z 2
    · exact j' ⟨s, hs, h1, a2 ▸ h2⟩
    · have := H.one _ a0 a1 a2; omega
  refine le_trans ?_ (BowTies.bowties_pairs_le_three H.rays w1 u1 ap)
  unfold qq
  rw [← Finset.card_sigma]
  refine (Finset.card_le_card (t := (BowTies.pairs x W U).image fun ij => (⟨W ij.1, U ij.2⟩ : Σ _ : V, V)) fun q hq => ?_).trans
    Finset.card_image_le
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hq
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 h1
  obtain ⟨r1, r2, r3⟩ := Finset.mem_filter.1 h2
  obtain ⟨i, hi⟩ := w3 _ p1 p2
  obtain ⟨k, hk⟩ := u3 _ r1 r2
  refine Finset.mem_image.2 ⟨(i, k), ?_, by simp only [hi, hk]⟩
  unfold BowTies.pairs
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  unfold BowTies.Orth
  rw [hi, hk]; exact r3.1.2

/-- The number of private neighbours of `v` in bases of the group `g`. -/
noncomputable def _root_.SharedMate.evn (x : V → E) (T : Finset (Finset V)) (z : ℕ → V) (g : ℕ) : ℕ :=
  ((P T z).filter fun p => (hh T z p == g && bit (uu x T z p) 0) = true).card

lemma sum_groups (f : ℕ → ℤ) : ∑ t ∈ T, f (gb z t) = (dat x T z).N 0 * f 0 + (dat x T z).N 1 * f 1 + (dat x T z).N 2 * f 2 +
    (dat x T z).N 4 * f 4 + (dat x T z).N 6 * f 6 := by
  rw [← H.nn_eq 0 (by decide), ← H.nn_eq 1 (by decide), ← H.nn_eq 2 (by decide), ← H.nn_eq 4 (by decide), ← H.nn_eq 6 (by decide)]
  unfold nn
  simp only [Finset.card_filter]
  push_cast
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rcases H.gb_cases ht with h | h | h | h | h <;> simp [h.1]

lemma far_not {c : ℕ} (hc : c < 3) {p r : V} (hp : p ∈ P T z) (hr : r ∈ P T z) (pc : (orthGraph x).Adj p (z c))
    (k : Extra (orthGraph x) T p r) : (dat x T z).far c (hh T z r) = true := by
  have key : ∀ a < 3, (a = c ∨ (dat x T z).adj c a = true) → bit (hh T z r) a = false := by
    intro a ha h
    rw [Bool.eq_false_iff]; intro b
    have ra : (orthGraph x).Adj r (z a) := (H.adj_priv ha hr).2 (by rw [b]; rfl)
    rcases h with rfl | h
    · exact H.no_common k pc ra
    · rcases H.ns p r (z a) (z c) k.1 ra ((H.adj_iff hc ha).1 h).symm pc.symm with e | e
      · exact P_ne hp ha e
      · exact P_ne hr hc e
  unfold Dat.far
  rw [key c hc (Or.inl rfl)]
  have n : ∀ a < 3, ((dat x T z).adj c a && bit (hh T z r) a) = false := fun a ha => by
    cases h : (dat x T z).adj c a
    · rfl
    · rw [key a ha (Or.inr h)]; rfl
  rw [n 0 (by norm_num), n 1 (by norm_num), n 2 (by norm_num)]; rfl

section
variable [Fintype V] (hG : GraphUncolourable (orthGraph x) T)
include hG

/-- `k ≤ 5` for a private ray. -/
lemma k_le {p : V} (hp : p ∈ P T z) : Dat.base (hh T z p) (uu x T z p) + dd x T z p ≤ 5 := by
  obtain ⟨-, h0, h1, h2⟩ := mem_P.1 hp
  have r := H.one p h0 h1 h2
  have := H.five hG (w := p) (by omega)
  rw [H.K_private hp] at this; omega

/-- `k + k ≤ 7` for an extra pair of private rays. -/
lemma k_pair {p r : V} (hp : p ∈ P T z) (hr : r ∈ P T z) (k : Extra (orthGraph x) T p r) :
    (Dat.base (hh T z p) (uu x T z p) + dd x T z p) + (Dat.base (hh T z r) (uu x T z r) + dd x T z r) ≤ 7 := by
  obtain ⟨-, h0, h1, h2⟩ := mem_P.1 hp
  obtain ⟨-, k0, k1, k2⟩ := mem_P.1 hr
  have a := H.one p h0 h1 h2
  have b := H.one r k0 k1 k2
  have := H.pair hG k
  rw [H.K_private hp, H.K_private hr] at this; omega

lemma typ_row {p : V} (hp : p ∈ P T z) : hh T z p ∈ grps ∧ uu x T z p < 8 ∧ (dat x T z).okT (hh T z p) (uu x T z p) (dd x T z p) = true := by
  refine ⟨H.hh_mem hp, code_lt _ _ _, ?_⟩
  have key : ∀ c < 3, (dat x T z).okc (hh T z p) (uu x T z p) (dd x T z p) c = true := by
    intro c hc
    unfold Dat.okc
    cases hu : bit (uu x T z p) c
    · rfl
    have k := (bit_u hc).1 hu
    have h1 : bit (hh T z p) c = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨t, ht, a, b⟩ := (bit_h hc).1 h
      exact k.2 t ht a b
    have n : ∀ a < 3, ((dat x T z).adj c a && (bit (hh T z p) a || bit (uu x T z p) a)) = false := fun a ha => by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 h
      exact H.no_common k ((H.adj_priv ha hp).2 g2) ((H.adj_iff hc ha).1 g1)
    have k7 : Dat.base (hh T z p) (uu x T z p) + dd x T z p + (dat x T z).kc c ≤ 7 := by
      obtain ⟨-, h0, h1, h2⟩ := mem_P.1 hp
      have a := H.one p h0 h1 h2
      have := H.pair hG k
      rw [H.K_private hp, H.K_centre hc, H.mult hc] at this; omega
    rw [h1, n 0 (by norm_num), n 1 (by norm_num), n 2 (by norm_num), Nat.ble_eq_true_of_le k7]; rfl
  unfold Dat.okT
  rw [Nat.ble_eq_true_of_le (H.k_le hG hp), key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)]; rfl

lemma k5_row : ∑ p ∈ P T z, wk (hh T z p) (uu x T z p) (dd x T z p) ≤ 0 := by
  unfold wk
  rw [Finset.sum_sub_distrib, sub_nonpos]
  have l : ∑ p ∈ P T z, (if Nat.ble 5 (Dat.base (hh T z p) (uu x T z p) + dd x T z p) then dd x T z p else 0) ≤
      ∑ p ∈ P T z, (if Nat.ble (Dat.base (hh T z p) (uu x T z p) + dd x T z p) 2 then dd x T z p else 0) := by
    have e : ∀ (f : V → Bool), ∑ p ∈ P T z, (if f p then dd x T z p else 0) =
        ∑ p ∈ P T z, ∑ r ∈ P T z, if f p = true ∧ Extra (orthGraph x) T p r then 1 else 0 := fun f => by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold dd
      rw [Finset.card_filter]
      cases f p <;> simp
    rw [e fun p => Nat.ble 5 _, e fun p => Nat.ble _ 2, Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · refine absurd ⟨?_, h1.2.symm⟩ h2
      have := H.k_pair hG hr hp h1.2
      have := Nat.le_of_ble_eq_true h1.1
      exact Nat.ble_eq_true_of_le (by omega)
    · exact Nat.zero_le _
    · exact le_rfl
  have := Int.ofNat_le.2 l
  push_cast at this
  exact this

lemma star_row {c : ℕ} (hc : c < 3) {t : ℕ} (ht : t = 4 ∨ t = 5) (S : ℕ) :
    ∑ p ∈ P T z, (dat x T z).wc c t S (hh T z p) (uu x T z p) (dd x T z p) ≤ (dat x T z).bc c S := by
  set D := dat x T z with hD
  let A := (P T z).filter fun p => ((bit (hh T z p) c || bit (uu x T z p) c) && Nat.ble t (Dat.base (hh T z p) (uu x T z p) + dd x T z p)) = true
  let R := (P T z).filter fun r => ∃ p ∈ A, Extra (orthGraph x) T p r
  let g : V → ℤ := fun p => if D.far c (hh T z p) then (if bit S (hh T z p) then (if bit (uu x T z p) c then ((3 - size (hh T z p) : ℕ) : ℤ) else 0)
    else if !(bit (uu x T z p) c) && Nat.ble 1 (dd x T z p) && Nat.ble (Dat.base (hh T z p) (uu x T z p) + dd x T z p) (7 - t) then -1 else 0) else 0
  have hA : ∀ {p}, p ∈ A → p ∈ P T z ∧ (orthGraph x).Adj p (z c) ∧ t ≤ Dat.base (hh T z p) (uu x T z p) + dd x T z p := fun {p} h => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h2
    exact ⟨h1, (H.adj_priv hc h1).2 h2, Nat.le_of_ble_eq_true h3⟩
  have s1 : ∑ p ∈ A, dd x T z p ≤ R.card := by
    unfold dd
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun r hr => ?_
      obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.1 hr
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h1, p, hp, h2⟩
    · intro p hp p' hp' hne
      refine Finset.disjoint_left.2 fun r h1 h2 => ?_
      obtain ⟨r1, k1⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, k2⟩ := Finset.mem_filter.1 h2
      exact P_ne r1 hc (H.two_nbrs hne k1.1.symm k2.1.symm (hA hp).2.1.symm (hA hp').2.1.symm)
  have s2 : ∑ p ∈ P T z, D.wc c t S (hh T z p) (uu x T z p) (dd x T z p) = ((∑ p ∈ A, dd x T z p : ℕ) : ℤ) + ∑ p ∈ P T z, g p := by
    unfold Dat.wc
    rw [Finset.sum_add_distrib, Finset.sum_filter]
    push_cast; rfl
  have s3 : R.card = ∑ s ∈ T, (s.filter (· ∈ R)).card := by
    rw [Finset.card_filter, H.sum_P]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.card_filter, Finset.filter_filter]
    congr 1; exact Finset.filter_congr fun r _ => by rw [Finset.mem_filter]
  have s4 : D.bc c S = ∑ s ∈ T, if (D.far c (gb z s) && bit S (gb z s)) = true then ((3 - size (gb z s) : ℕ) : ℤ) else 0 := by
    rw [H.sum_groups fun g => if (D.far c g && bit S g) = true then ((3 - size g : ℕ) : ℤ) else 0]
    unfold Dat.bc Dat.bc1
    have : ∀ g, (if (D.far c g && bit S g) = true then (((3 - size g) * D.N g : ℕ) : ℤ) else 0) =
        D.N g * if (D.far c g && bit S g) = true then ((3 - size g : ℕ) : ℤ) else 0 := fun g => by
      split_ifs
      · push_cast; ring
      · simp
    simp only [this]; rfl
  have s5 : ∀ s ∈ T, ((s.filter (· ∈ R)).card : ℤ) + ∑ p ∈ s.filter (· ∈ P T z), g p ≤
      if (D.far c (gb z s) && bit S (gb z s)) = true then ((3 - size (gb z s) : ℕ) : ℤ) else 0 := by
    intro s hs
    have hh' : ∀ p ∈ s.filter (· ∈ P T z), hh T z p = gb z s := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact H.hh_eq h2 hs h1
    have Rs : ∀ r ∈ s.filter (· ∈ R), r ∈ s.filter (· ∈ P T z) ∧ ∃ p ∈ A, Extra (orthGraph x) T p r := fun r hr => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
      exact ⟨Finset.mem_filter.2 ⟨h1, h2⟩, h3⟩
    cases hf : D.far c (gb z s)
    · have e1 : s.filter (· ∈ R) = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
        obtain ⟨h1, p, hp, k⟩ := Rs r hr
        have := H.far_not hc (hA hp).1 (Finset.mem_filter.1 h1).2 (hA hp).2.1 k
        rw [hh' r h1, ← hD, hf] at this; cases this
      rw [e1, Finset.sum_eq_zero fun p hp => by simp only [g, hh' p hp, hf]; rfl]
      simp
    cases hS : bit S (gb z s)
    · have : ((s.filter (· ∈ R)).card : ℤ) = ∑ p ∈ s.filter (· ∈ P T z), if p ∈ R then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_filter]
        congr 2; exact Finset.filter_congr fun r _ => ⟨fun h => ⟨(Finset.mem_filter.1 h).1, h⟩, fun h => h.2⟩
      rw [this, ← Finset.sum_add_distrib]
      simp only [Bool.true_and, Bool.false_eq_true, ite_false]
      refine Finset.sum_nonpos fun r hr => ?_
      simp only [g, hh' r hr, hf, hS, Bool.false_eq_true, ite_true, ite_false]
      by_cases h : r ∈ R
      · obtain ⟨rP, p, hp, k⟩ := Finset.mem_filter.1 h
        obtain ⟨pP, pc, pt⟩ := hA hp
        have u0 : bit (uu x T z r) c = false := by
          rw [Bool.eq_false_iff]; intro b
          exact H.no_common k pc ((bit_u hc).1 b).1
        have d1 : 1 ≤ dd x T z r := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨pP, k.symm⟩⟩
        have k7 := H.k_pair hG pP rP k
        rw [hh' r hr] at k7
        rw [ite_eq_left h, u0, Nat.ble_eq_true_of_le d1, Nat.ble_eq_true_of_le (show _ ≤ 7 - t by omega)]
        simp
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    · simp only [Bool.true_and, ite_true]
      have c3 := H.card_priv hs
      have c4 : (s.filter (· ∈ P T z)).card = 3 - size (gb z s) := by omega
      by_cases ex : ∃ p ∈ s.filter (· ∈ P T z), bit (uu x T z p) c = true
      · obtain ⟨p, hp, hu⟩ := ex
        have pu := (bit_u hc).1 hu
        have e1 : s.filter (· ∈ R) = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
          obtain ⟨h1, p', hp', k⟩ := Rs r hr
          obtain ⟨pP, pc, -⟩ := hA hp'
          have ps := (Finset.mem_filter.1 hp).1
          have rs := (Finset.mem_filter.1 h1).1
          by_cases e : p = r
          · subst e; exact H.no_common k pc pu.1
          · rcases H.ns p r p' (z c) (H.adj_of hs ps rs e) k.1.symm pc pu.1.symm with h | h
            · subst h; exact k.2 s hs ps rs
            · exact P_ne (Finset.mem_filter.1 h1).2 hc h
        rw [e1, Finset.sum_eq_single p]
        · simp only [g, hh' p hp, hf, hS, hu, ite_true]; simp
        · intro r hr hne
          simp only [g, hh' r hr, hf, hS, ite_true]
          rw [ite_eq_right]
          intro b
          exact H.no_common pu (H.adj_of hs (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hr).1 hne.symm) ((bit_u hc).1 b).1.symm
        · exact fun h => absurd hp h
      · push Not at ex
        rw [Finset.sum_eq_zero fun p hp => by
          simp only [g, hh' p hp, hf, hS, ite_true]; rw [ite_eq_right (ex p hp)], add_zero, ← c4]
        exact_mod_cast Finset.card_le_card fun r hr => (Rs r hr).1
  rw [s2, s4, H.sum_P g]
  refine (add_le_add_left (Int.ofNat_le.2 s1) _).trans ?_
  rw [s3]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum s5

/-- **The pattern of an uncolourable configuration.** -/
theorem abs : Abs (dat x T z) (evn x T z) (P T z) (hh T z) (uu x T z) (dd x T z) (qq x T z) where
  typ _ hp := H.typ_row hG hp
  card g hg := by rw [H.card_group, H.nn_eq g hg]
  symm a _ b _ := H.qq_comm a b
  deg g _ := H.deg_row g
  con _ hc := H.con_row hc
  evr g _ := by rw [sum_ind]; rfl
  com _ _ h h' := H.com_row h h'
  k5 := H.k5_row hG
  star _ hc _ ht S := H.star_row hG hc ht S
  zero _ ha _ hb h := H.zero_row ha hb h
  Q _ ha _ hb h := H.Q_row ha hb h
  S _ _ _ hb h := H.S_row hb h
  pm j := H.pm_row j

/-- The pattern is possible. -/
theorem valid : (dat x T z).valid = true := by
  have k0 := H.four hG (z 0)
  have k1 := H.five hG (w := z 1) (by rw [H.r1])
  have k2 := H.five hG (w := z 2) (by rw [H.r2])
  rw [H.K_centre (show 0 < 3 by norm_num), H.r0] at k0
  rw [H.K_centre (show 1 < 3 by norm_num), H.r1] at k1
  rw [H.K_centre (show 2 < 3 by norm_num), H.r2] at k2
  have pr : ∀ a b, a < 3 → b < 3 → (dat x T z).ex a b = true → (dat x T z).kc a + (dat x T z).kc b ≤ 7 := fun a b ha hb h => by
    have := H.pair hG ((H.ex_iff ha hb).1 h)
    rw [H.K_centre ha, H.K_centre hb, H.mult ha, H.mult hb] at this; omega
  have p1 := pr 0 1 (by norm_num) (by norm_num)
  have p2 := pr 0 2 (by norm_num) (by norm_num)
  have p3 := pr 1 2 (by norm_num) (by norm_num)
  have m0 : mul 0 = 3 := rfl
  have m1 : mul 1 = 2 := rfl
  have m2 : mul 2 = 2 := rfl
  have n1 : ((dat x T z).vx && (dat x T z).vy && (dat x T z).adj 1 2) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [Bool.and_eq_true] at h
    exact H.no_common (of_decide_eq_true h.1.1) (of_decide_eq_true h.1.2).1 ((H.adj_iff (by norm_num) (by norm_num)).1 h.2)
  have n2 : ((dat x T z).j && (dat x T z).xy) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨t, ht, a, b⟩ := of_decide_eq_true h.1
    exact (of_decide_eq_true h.2).2 t ht a b
  have im : ∀ (b : Bool) {m : ℕ}, (b = true → m ≤ 7) → (!b || Nat.ble m 7) = true := fun b m h => by
    cases b
    · rfl
    · rw [Nat.ble_eq_true_of_le (h rfl)]; rfl
  unfold Dat.valid
  rw [n1, n2, Nat.ble_eq_true_of_le (show (dat x T z).kc 0 ≤ 4 by omega), Nat.ble_eq_true_of_le (show (dat x T z).kc 1 ≤ 4 by omega),
    Nat.ble_eq_true_of_le (show (dat x T z).kc 2 ≤ 4 by omega), im (dat x T z).vx p1, im (dat x T z).vy p2, im (dat x T z).xy p3]
  rfl

/-- **The total charge of an uncolourable configuration is below `1`.** -/
theorem total : (dat x T z).const + ∑ p ∈ P T z, (dat x T z).cost (hh T z p) (uu x T z p) (dd x T z p) < 10 ^ 8 :=
  total_lt (H.abs hG) (H.valid hG)
end

end Conf
end SharedMate
