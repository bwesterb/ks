import ElevenThrough28.Sound3
import ElevenThrough28.Budget
import TwoMoreLines.Private

/-!
# The bases of a system, numbered

`Lab x es B ct`: the eleven bases are `B 0, …, B 10`; the codes `es` are the pairs of bases with a common ray; `ct c` is that ray.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines
open SharedWinner (basesAt)
open EndpointCaps (Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem mem_fil {A : Type} (p : A → Prop) {D : DecidablePred p} (s : Finset A) (a : A) : a ∈ @Finset.filter A p D s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter A p D s a

/-- Numbered bases. -/
structure Lab (x : V → E) (es : List ℕ) (B : ℕ → Finset V) (ct : ℕ → V) : Prop where
  mem : ∀ i < 11, B i ∈ bases (orthGraph x)
  inj : ∀ i < 11, ∀ j < 11, B i = B j → i = j
  surj : ∀ t ∈ bases (orthGraph x), ∃ i < 11, B i = t
  codes : Codes es
  adj : ∀ i < 11, ∀ j < 11, AdjL es i j ↔ i ≠ j ∧ ∃ v, v ∈ B i ∧ v ∈ B j
  ct_mem : ∀ c ∈ es, ct c ∈ B (c / 11) ∧ ct c ∈ B (c % 11)

namespace Lab

variable {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

theorem lt (L : Lab x es B ct) {c : ℕ} (hc : c ∈ es) : c / 11 < 11 ∧ c % 11 < 11 ∧ c / 11 ≠ c % 11 := by
  have := L.codes.lt c hc; omega

theorem shared_of (L : Lab x es B ct) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) {v : V} (h1 : v ∈ B i) (h2 : v ∈ B j) : IsShared 𝔾 v :=
  Finset.one_lt_card.2 ⟨B i, mem_basesAt.2 ⟨L.mem i hi, h1⟩, B j, mem_basesAt.2 ⟨L.mem j hj, h2⟩, fun e => hij (L.inj i hi j hj e)⟩

theorem shared_ct (L : Lab x es B ct) {c : ℕ} (hc : c ∈ es) : IsShared 𝔾 (ct c) :=
  L.shared_of (L.lt hc).1 (L.lt hc).2.1 (L.lt hc).2.2 (L.ct_mem c hc).1 (L.ct_mem c hc).2

theorem two_bases (L : Lab x es B ct) (hf : Flat 𝔾) {i j l : ℕ} (hi : i < 11) (hj : j < 11) (hl : l < 11) (hij : i ≠ j) {v : V} (h1 : v ∈ B i)
    (h2 : v ∈ B j) (h3 : v ∈ B l) : l = i ∨ l = j := by
  by_contra hn
  push Not at hn
  have h : ({B i, B j, B l} : Finset (Finset V)) ⊆ basesAt (bases 𝔾) v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [mem_basesAt.2 ⟨L.mem i hi, h1⟩, mem_basesAt.2 ⟨L.mem j hj, h2⟩, mem_basesAt.2 ⟨L.mem l hl, h3⟩]
  have := Finset.card_le_card h
  rw [Finset.card_eq_three.2 ⟨B i, B j, B l, fun e => hij (L.inj _ hi _ hj e), fun e => hn.1 (L.inj _ hi _ hl e).symm, fun e => hn.2 (L.inj _ hj _ hl e).symm, rfl⟩] at this
  have h2 := hf v
  unfold numBases at h2; omega

/-- The common ray of two bases is unique. -/
theorem unique (L : Lab x es B ct) (hN : NoSquare 𝔾) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) {u v : V} (h1 : u ∈ B i) (h2 : v ∈ B i)
    (h3 : u ∈ B j) (h4 : v ∈ B j) : u = v := by
  by_contra h
  exact hij (L.inj _ hi _ hj (base_unique hN (L.mem i hi) (L.mem j hj) h h1 h2 h3 h4))

theorem exists_code (L : Lab x es B ct) (hN : NoSquare 𝔾) {i : ℕ} (hi : i < 11) {v : V} (hv : v ∈ B i) (hs : IsShared 𝔾 v) :
    ∃ c ∈ es, ct c = v ∧ (c / 11 = i ∨ c % 11 = i) := by
  obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (show 1 < (basesAt (bases 𝔾) v).card from hs) (B i)
  rw [mem_basesAt] at ht
  obtain ⟨j, hj, rfl⟩ := L.surj t ht.1
  have hij : i ≠ j := fun e => hne (e ▸ rfl)
  rcases (L.adj i hi j hj).2 ⟨hij, v, hv, ht.2⟩ with h | h
  · have hc := L.ct_mem _ h
    rw [show (11 * i + j) / 11 = i by omega, show (11 * i + j) % 11 = j by omega] at hc
    exact ⟨_, h, L.unique hN hi hj hij hc.1 hv hc.2 ht.2, Or.inl (by omega)⟩
  · have hc := L.ct_mem _ h
    rw [show (11 * j + i) / 11 = j by omega, show (11 * j + i) % 11 = i by omega] at hc
    exact ⟨_, h, L.unique hN hi hj hij hc.2 hv hc.1 ht.2, Or.inr (by omega)⟩

theorem ct_at (L : Lab x es B ct) (hf : Flat 𝔾) {c : ℕ} (hc : c ∈ es) {i : ℕ} (hi : i < 11) : ct c ∈ B i ↔ c / 11 = i ∨ c % 11 = i := by
  constructor
  · intro h
    have := L.two_bases hf (L.lt hc).1 (L.lt hc).2.1 hi (L.lt hc).2.2 (L.ct_mem c hc).1 (L.ct_mem c hc).2 h
    omega
  · rintro (rfl | rfl)
    exacts [(L.ct_mem c hc).1, (L.ct_mem c hc).2]

theorem ct_inj (L : Lab x es B ct) (hf : Flat 𝔾) {c d : ℕ} (hc : c ∈ es) (hd : d ∈ es) (h : ct c = ct d) : c = d := by
  have h1 := (L.ct_at hf hd (L.lt hc).1).1 (h ▸ (L.ct_mem c hc).1)
  have h2 := (L.ct_at hf hd (L.lt hc).2.1).1 (h ▸ (L.ct_mem c hc).2)
  have := L.codes.lt c hc
  have := L.codes.lt d hd
  omega

theorem at_image (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) {i : ℕ} (hi : i < 11) : (B i).filter (IsShared 𝔾) = (at' es i).toFinset.image ct := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, at', List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc, h3, h4⟩ := L.exists_code hN hi h1 h2
    exact ⟨c, ⟨hc, h4⟩, h3⟩
  · rintro ⟨c, ⟨hc, h4⟩, rfl⟩
    exact ⟨(L.ct_at hf hc hi).2 h4, L.shared_ct hc⟩

theorem sh_image (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) : Sh 𝔾 = es.toFinset.image ct := by
  ext v
  simp only [mem_Sh, Finset.mem_image, List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (basesAt (bases 𝔾) v).card by have : 1 < (basesAt (bases 𝔾) v).card := h; omega)
    rw [mem_basesAt] at ht
    obtain ⟨i, hi, rfl⟩ := L.surj t ht.1
    obtain ⟨c, hc, h3, -⟩ := L.exists_code hN hi ht.2 h
    exact ⟨c, hc, h3⟩
  · rintro ⟨c, hc, rfl⟩; exact L.shared_ct hc

theorem sum_image {A : Type} [AddCommMonoid A] (L : Lab x es B ct) (hf : Flat 𝔾) {l : List ℕ} (hl : l ⊆ es) (hn : l.Nodup) (f : V → A) :
    ∑ v ∈ l.toFinset.image ct, f v = (l.map fun c => f (ct c)).sum := by
  rw [Finset.sum_image fun a ha b hb h => L.ct_inj hf (hl (by simpa using ha)) (hl (by simpa using hb)) h, List.sum_toFinset _ hn]

theorem sum_at (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) {i : ℕ} (hi : i < 11) (f : V → ℕ) :
    ∑ v ∈ (B i).filter (IsShared 𝔾), f v = su (at' es i) fun c => f (ct c) := by
  rw [L.at_image hN hf hi, L.sum_image (l := at' es i) hf (fun c hc => List.mem_of_mem_filter hc) (L.codes.nodup.filter _)]; rfl

theorem sum_sh {A : Type} [AddCommMonoid A] (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) (f : V → A) :
    ∑ v ∈ Sh 𝔾, f v = (es.map fun c => f (ct c)).sum := by
  rw [L.sh_image hN hf, L.sum_image hf (List.Subset.refl _) L.codes.nodup]

theorem card_filter_ct (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) (Q : V → Prop) :
    ((Finset.univ : Finset V).filter fun v => Q v ∧ IsShared 𝔾 v).card = (es.filter fun c => Q (ct c)).length := by
  have e : (Finset.univ : Finset V).filter (fun v => Q v ∧ IsShared 𝔾 v) = (es.filter fun c => Q (ct c)).toFinset.image ct := by
    ext v
    have := congrArg (v ∈ ·) (L.sh_image hN hf)
    simp only [mem_Sh, Finset.mem_image, List.mem_toFinset, eq_iff_iff] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, this, Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h, c, hc, rfl⟩; exact ⟨c, ⟨hc, h⟩, rfl⟩
    · rintro ⟨c, ⟨hc, h⟩, rfl⟩; exact ⟨h, c, hc, rfl⟩
  rw [e, Finset.card_image_of_injOn fun a ha b hb h => ?_, List.toFinset_card_of_nodup (L.codes.nodup.filter _)]
  have ha := List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 ha))
  have hb := List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hb))
  exact L.ct_inj hf ha.1 hb.1 h

theorem dd_eq (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) {i : ℕ} (hi : i < 11) : dd 𝔾 (B i) = deg es i := by
  have h := L.sum_at hN hf hi fun _ => 1
  rw [su_const, at_length, mul_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

theorem card_sh (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) : (Sh 𝔾).card = es.length := by
  have h := L.sum_sh hN hf fun _ => 1
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]; simp

/-- The bases through a centre. -/
theorem base_ct (L : Lab x es B ct) (hf : Flat 𝔾) {c : ℕ} (hc : c ∈ es) {t : Finset V} (ht : t ∈ bases 𝔾) (h : ct c ∈ t) : t = B (c / 11) ∨ t = B (c % 11) := by
  obtain ⟨i, hi, rfl⟩ := L.surj t ht
  rcases (L.ct_at hf hc hi).1 h with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

theorem zz_eq (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) {c : ℕ} (hc : c ∈ es) : zz 𝔾 (ct c) = zc es c := by
  obtain ⟨h1, h2, h3⟩ := L.lt hc
  obtain ⟨m1, m2⟩ := L.ct_mem c hc
  have hs := L.shared_ct hc
  have e : ({u ∈ mates 𝔾 (ct c) | IsShared 𝔾 u} : Finset V) = ((B (c / 11)).filter (IsShared 𝔾)).erase (ct c) ∪ ((B (c % 11)).filter (IsShared 𝔾)).erase (ct c) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hu, hs'⟩
      have hne := (mates_adj hu).ne'
      rcases adj_cases (mates_adj hu) with h | ⟨t, ht, a, b⟩
      · simp only [mates, Finset.mem_filter] at hu; exact absurd h hu.2.2
      · rcases L.base_ct hf hc ht a with rfl | rfl
        exacts [Or.inl ⟨hne, b, hs'⟩, Or.inr ⟨hne, b, hs'⟩]
    · rintro (⟨a, b, c'⟩ | ⟨a, b, c'⟩)
      exacts [⟨mem_mates (L.mem _ h1) m1 b (Ne.symm a), c'⟩, ⟨mem_mates (L.mem _ h2) m2 b (Ne.symm a), c'⟩]
  unfold zz zc
  rw [e, Finset.card_union_of_disjoint, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨m1, hs⟩), Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨m2, hs⟩), ← L.dd_eq hN hf h1,
    ← L.dd_eq hN hf h2]
  · rfl
  · refine Finset.disjoint_left.2 fun u h h' => ?_
    simp only [Finset.mem_erase, Finset.mem_filter] at h h'
    exact h.1 (L.unique hN h1 h2 h3 h.2.1 m1 h'.2.1 m2)

theorem deg_pos (L : Lab x es B ct) {c : ℕ} (hc : c ∈ es) : 1 ≤ deg es (c / 11) ∧ 1 ≤ deg es (c % 11) := by
  rw [← at_length, ← at_length]
  exact ⟨List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩), List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩)⟩

theorem deg_le (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) {i : ℕ} (hi : i < 11) : deg es i ≤ 3 := by
  rw [← L.dd_eq hN hf hi, ← (mem_bases.1 (L.mem i hi)).card_eq]; exact Finset.card_filter_le _ _

/-- Degree three: all rays of the base are centres. -/
theorem deg_three (L : Lab x es B ct) (hN : NoSquare 𝔾) (hf : Flat 𝔾) {i : ℕ} (hi : i < 11) : deg es i = 3 ↔ ∀ v ∈ B i, IsShared 𝔾 v := by
  rw [← L.dd_eq hN hf hi, ← (mem_bases.1 (L.mem i hi)).card_eq, dd]
  constructor
  · intro h
    exact Finset.filter_eq_self.1 (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge)
  · intro h; rw [Finset.filter_true_of_mem h]

/-! ### Contacts -/

/-- The bases `i` and `j` are disjoint and have no contact. -/
def Miss (x : V → E) (B : ℕ → Finset V) (i j : ℕ) : Prop := i < 11 ∧ j < 11 ∧ i ≠ j ∧ Disjoint (B i) (B j) ∧ ∀ a ∈ B i, ∀ b ∈ B j, ¬(orthGraph x).Adj a b

theorem miss_symm (i j : ℕ) (h : Miss x B i j) : Miss x B j i :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, fun a ha b hb k => h.2.2.2.2 b hb a ha k.symm⟩

theorem miss_far (L : Lab x es B ct) (i j : ℕ) (h : Miss x B i j) : Far es i j := by
  obtain ⟨hi, hj, hij, hd, hc⟩ := h
  have hd := Finset.disjoint_left.1 hd
  refine ⟨hij, fun h => ?_, fun a ha h1 h2 => ?_⟩
  · obtain ⟨_, v, h1, h2⟩ := (L.adj i hi j hj).1 h; exact hd h1 h2
  · obtain ⟨_, v, v1, v2⟩ := (L.adj i hi a ha).1 h1
    obtain ⟨_, u, u1, u2⟩ := (L.adj a ha j hj).1 h2
    exact hc v v1 u u2 (adj_of (L.mem a ha) v2 u1 fun e => hd v1 (e ▸ u2))

/-- The number of missing contacts of a selection. -/
theorem card_miss (L : Lab x es B ct) {S : Finset ℕ} (hS : S ⊆ Finset.range 11) : Turns.untouched x (S.image B) = (prs S (Miss x B)).card := by
  have lt : ∀ i ∈ S, i < 11 := fun i hi => by simpa using hS hi
  symm
  unfold Turns.untouched
  refine Finset.card_bij (fun p _ => {B p.1, B p.2}) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [prs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hi, hj⟩, _, h1, h2, h3, h4, h5⟩ := hp
    refine (mem_fil _ _ _).2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair fun e => h3 (L.inj _ h1 _ h2 e)⟩, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hj]
    · have key : ∀ a ∈ B i, ∀ b ∈ B j, ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha b hb h => h5 a ha b hb ⟨fun e => Finset.disjoint_left.1 h4 ha (e ▸ hb), h⟩
      intro s hs t ht hst
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact absurd rfl hst
      · exact ⟨h4, key⟩
      · exact ⟨h4.symm, fun a ha b hb h => key b hb a ha (by rwa [real_inner_comm])⟩
      · exact absurd rfl hst
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
    simp only [prs, Finset.mem_filter, Finset.mem_product] at hp hp'
    simp only at h
    have hi := lt i hp.1.1; have hj := lt j hp.1.2; have hi' := lt i' hp'.1.1; have hj' := lt j' hp'.1.2
    have m1 : B i ∈ ({B i', B j'} : Finset (Finset V)) := by rw [← h]; simp
    have m2 : B j ∈ ({B i', B j'} : Finset (Finset V)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    have := hp.2.1; have := hp'.2.1
    rcases m1 with e | e <;> rcases m2 with e' | e' <;>
      (first | have e1 := L.inj _ hi _ hi' e | have e1 := L.inj _ hi _ hj' e) <;> (first | have e2 := L.inj _ hj _ hi' e' | have e2 := L.inj _ hj _ hj' e') <;>
      first | omega | exact Prod.ext e1 e2
  · intro P hP
    obtain ⟨h1, h2⟩ := (mem_fil _ _ _).1 hP
    obtain ⟨h1, h3⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 h3
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (h1 (Finset.mem_insert_self _ _))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨h4, h5⟩ := h2 _ (by simp) _ (by simp) hst
    have hM : Miss x B i j := ⟨lt i hi, lt j hj, fun e => hst (e ▸ rfl), h4, fun a ha b hb h => h5 a ha b hb h.2⟩
    rcases lt_or_gt_of_ne hM.2.2.1 with h | h
    · exact ⟨(j, i), by simp only [prs, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hj, hi⟩, h, miss_symm _ _ hM⟩, Finset.pair_comm _ _⟩
    · exact ⟨(i, j), by simp only [prs, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hi, hj⟩, h, hM⟩, rfl⟩

end Lab

/-- The bases disjoint from `t` without a contact. -/
noncomputable def free (G : SimpleGraph V) (t : Finset V) : Finset (Finset V) := {s ∈ bases G | Disjoint t s ∧ ∀ a ∈ t, ∀ b ∈ s, ¬G.Adj a b}

/-- **Formula (3)**, the inequality that is needed: `T - 1 + d - ∑ k ≤ g`. -/
theorem free_ge {G : SimpleGraph V} (hN : NoSquare G) (hf : Flat G) {t : Finset V} (ht : t ∈ bases G) :
    (bases G).card + dd G t ≤ (free G t).card + ∑ v ∈ t, kk G v + 1 := by
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
  set t : Finset V := {p, q, r} with et
  have pt : p ∈ t := by simp [et]
  have qt : q ∈ t := by simp [et]
  have rt : r ∈ t := by simp [et]
  let D : Finset (Finset V) := (bases G).filter fun s => ¬Disjoint t s
  -- the bases that meet `t`
  have hD : 1 + dd G t ≤ D.card := by
    have ho : ∀ v, ∃ s, v ∈ t ∧ IsShared G v → s ∈ bases G ∧ v ∈ s ∧ s ≠ t := fun v => by
      by_cases h : v ∈ t ∧ IsShared G v
      · obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne (show 1 < (basesAt (bases G) v).card from h.2) t
        rw [mem_basesAt] at hs
        exact ⟨s, fun _ => ⟨hs.1, hs.2, hne⟩⟩
      · exact ⟨∅, fun k => absurd k h⟩
    choose o ho using ho
    have h1 : insert t ((t.filter (IsShared G)).image o) ⊆ D := by
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Finset.mem_filter.2 ⟨ht, fun h => Finset.disjoint_left.1 h pt pt⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
        have hv := Finset.mem_filter.1 hv
        have := ho v hv
        exact Finset.mem_filter.2 ⟨this.1, fun h => Finset.disjoint_left.1 h hv.1 this.2.1⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn] at h2
    · have e : dd G t = (t.filter (IsShared G)).card := by unfold dd; congr
      omega
    · intro v hv w hw h
      have hv := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      have hw := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      by_contra hne
      have a := ho v hv; have b := ho w hw
      exact a.2.2 (base_unique hN a.1 ht hne a.2.1 (h ▸ b.2.1) hv.1 hw.1)
    · intro h
      obtain ⟨v, hv, h⟩ := Finset.mem_image.1 h
      exact (ho v (Finset.mem_filter.1 hv)).2.2 h
  -- each ray of `t` touches all of them
  have hsub : ∀ v ∈ t, D ⊆ touched G v := by
    intro v hv s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨u, u1, u2⟩ := Finset.not_disjoint_iff.1 h2
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    by_cases e : v = u
    · subst e
      obtain ⟨a, b, va, _, _, e⟩ := tri_mem (mem_bases.1 h1) u2
      exact ⟨a, by rw [e]; simp, va⟩
    · exact ⟨u, u2, adj_of ht hv u1 e⟩
  have hk : ∀ v ∈ t, (touched G v \ D).card + D.card = numBases G v + kk G v := fun v hv => by
    rw [← touched_flat hf hN v]; exact Finset.card_sdiff_add_card_eq_card (hsub v hv)
  have tot : bases G ⊆ free G t ∪ (D ∪ ((touched G p \ D) ∪ ((touched G q \ D) ∪ (touched G r \ D)))) := by
    intro s hs
    by_cases h1 : Disjoint t s
    swap
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, h1⟩))
    by_cases h2 : ∀ a ∈ t, ∀ b ∈ s, ¬G.Adj a b
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, h1, h2⟩)
    push Not at h2
    obtain ⟨a, ha, b, hb, hab⟩ := h2
    have hd : s ∉ D := fun h => (Finset.mem_filter.1 h).2 h1
    have : s ∈ touched G a \ D := Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hs, b, hb, hab⟩, hd⟩
    simp only [et, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_union]
    rcases ha with rfl | rfl | rfl <;> tauto
  have h1 := Finset.card_le_card tot
  have h2 := Finset.card_union_le (free G t) (D ∪ ((touched G p \ D) ∪ ((touched G q \ D) ∪ (touched G r \ D))))
  have h3 := Finset.card_union_le D ((touched G p \ D) ∪ ((touched G q \ D) ∪ (touched G r \ D)))
  have h4 := Finset.card_union_le (touched G p \ D) ((touched G q \ D) ∪ (touched G r \ D))
  have h5 := Finset.card_union_le (touched G q \ D) (touched G r \ D)
  have hs : ∀ f : V → ℕ, ∑ v ∈ t, f v = f p + f q + f r := fun f => by
    rw [et, Finset.sum_insert (by simp [pq.ne, pr.ne]), Finset.sum_pair qr.ne, add_assoc]
  have n3 : numBases G p + numBases G q + numBases G r = 3 + dd G t := by
    rw [← hs, Finset.sum_congr rfl fun v _ => numBases_eq hf v]
    have : ∀ v ∈ t, (if IsShared G v then 2 else 1) = 1 + if IsShared G v then 1 else 0 := fun v _ => by split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.card_filter, hs]; rfl
  have := hk p pt; have := hk q qt; have := hk r rt
  rw [hs]; omega

end ElevenThrough28
