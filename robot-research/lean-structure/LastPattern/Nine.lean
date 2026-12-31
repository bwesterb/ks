import LastPattern.Statement
import TwoMoreLines.Main

/-!
# The count of contacts after two bases are omitted (056j, section 1)

`Named x a b c d e y`: the centres are `a, b, d` (a path: bases `{a,b,c}`, `{b,d,e}`) and `y` (joined to none of them).
`Named.count`: the bases `{a,b,c}`, `{b,d,e}` are omitted; of the other nine, only the two through `y` share a ray, and
`E - m(b) - m(c) - m(e) + m(y) - (extra pairs of y with b, c, e) ≤ 31`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open SharedWinner (basesAt)
open ThreeLoose (numExtra)
open TwoMoreLines

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **The names of line 4.**  `c` and `e` are private; no base contains `a` and `d`, or `y` and another centre. -/
structure Named (x : V → E) (a b c d e y : V) : Prop where
  B : ({a, b, c} : Finset V) ∈ bases (orthGraph x)
  D : ({b, d, e} : Finset V) ∈ bases (orthGraph x)
  shared : ∀ u, IsShared (orthGraph x) u ↔ u = a ∨ u = b ∨ u = d ∨ u = y
  ad : ∀ t ∈ bases (orthGraph x), a ∈ t → d ∉ t
  iso : ∀ t ∈ bases (orthGraph x), y ∈ t → a ∉ t ∧ b ∉ t ∧ d ∉ t
  c_priv : ¬IsShared (orthGraph x) c
  e_priv : ¬IsShared (orthGraph x) e

namespace Named

variable {a b c d e y : V}

/-- The path read from the other end. -/
theorem symm (N : Named x a b c d e y) : Named x d b e a c y := by
  refine ⟨?_, ?_, fun u => ?_, fun t ht h h' => N.ad t ht h' h, fun t ht h => ?_, N.e_priv, N.c_priv⟩
  · have := N.D; rwa [Finset.insert_comm] at this
  · have := N.B; rwa [Finset.insert_comm] at this
  · rw [N.shared]; tauto
  · have := N.iso t ht h; tauto

theorem sa (N : Named x a b c d e y) : IsShared 𝔾 a := (N.shared a).2 (by simp)
theorem sb (N : Named x a b c d e y) : IsShared 𝔾 b := (N.shared b).2 (by simp)
theorem sd (N : Named x a b c d e y) : IsShared 𝔾 d := (N.shared d).2 (by simp)
theorem sy (N : Named x a b c d e y) : IsShared 𝔾 y := (N.shared y).2 (by simp)

theorem tri {p q r : V} (h : ({p, q, r} : Finset V) ∈ bases 𝔾) : (𝔾).Adj p q ∧ (𝔾).Adj p r ∧ (𝔾).Adj q r := by
  have hc := (mem_bases.1 h).card_eq
  have pq : p ≠ q := by rintro rfl; rw [Finset.insert_eq_self.2 (by simp)] at hc; have := Finset.card_le_two (a := p) (b := r); omega
  have pr : p ≠ r := by
    rintro rfl; rw [Finset.insert_eq_self.2 (by simp)] at hc; have := Finset.card_le_two (a := q) (b := p); omega
  have qr : q ≠ r := by
    rintro rfl; rw [Finset.pair_eq_singleton] at hc; have := Finset.card_le_two (a := p) (b := q); omega
  exact ⟨adj_of h (by simp) (by simp) pq, adj_of h (by simp) (by simp) pr, adj_of h (by simp) (by simp) qr⟩

theorem ab (N : Named x a b c d e y) : (𝔾).Adj a b := (tri N.B).1
theorem ac (N : Named x a b c d e y) : (𝔾).Adj a c := (tri N.B).2.1
theorem bc (N : Named x a b c d e y) : (𝔾).Adj b c := (tri N.B).2.2
theorem bd (N : Named x a b c d e y) : (𝔾).Adj b d := (tri N.D).1
theorem be (N : Named x a b c d e y) : (𝔾).Adj b e := (tri N.D).2.1
theorem de (N : Named x a b c d e y) : (𝔾).Adj d e := (tri N.D).2.2

theorem hya (N : Named x a b c d e y) : y ≠ a := by
  rintro rfl; exact (N.iso _ N.B (by simp)).1 (by simp)
theorem hyb (N : Named x a b c d e y) : y ≠ b := by
  rintro rfl; exact (N.iso _ N.B (by simp)).2.1 (by simp)
theorem hyd (N : Named x a b c d e y) : y ≠ d := N.symm.hya
theorem hyc (N : Named x a b c d e y) : y ≠ c := fun h => N.c_priv (h ▸ N.sy)
theorem hye (N : Named x a b c d e y) : y ≠ e := fun h => N.e_priv (h ▸ N.sy)
theorem hda (N : Named x a b c d e y) : a ≠ d := by
  rintro rfl; exact N.ad _ N.B (by simp) (by simp)
theorem BD (N : Named x a b c d e y) : ({a, b, c} : Finset V) ≠ {b, d, e} := fun h =>
  N.ad _ N.B (by simp) (h ▸ by simp)
theorem hce (N : Named x a b c d e y) (hf : Flat 𝔾) : c ≠ e := by
  rintro rfl
  exact N.BD (base_eq (by rw [numBases_eq hf, ite_eq_right N.c_priv]) N.B N.D (by simp) (by simp))
theorem hae (N : Named x a b c d e y) : a ≠ e := fun h => N.e_priv (h ▸ N.sa)
theorem hdc (N : Named x a b c d e y) : d ≠ c := N.symm.hae

/-- `a` and `d` are not at a right angle. -/
theorem not_ad (N : Named x a b c d e y) : ¬(𝔾).Adj a d := fun h => N.ad _ (base_of N.ab h N.bd) (by simp) (by simp)

/-- A private ray in a base. -/
theorem base_eq' (hf : Flat 𝔾) {u : V} (hu : ¬IsShared 𝔾 u) {s t : Finset V} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (us : u ∈ s)
    (ut : u ∈ t) : s = t := base_eq (by rw [numBases_eq hf, ite_eq_right hu]) hs ht us ut

/-- A centre lies in just two bases. -/
theorem third (hf : Flat 𝔾) {u : V} {r s t : Finset V} (hr : r ∈ bases 𝔾) (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (ur : u ∈ r)
    (us : u ∈ s) (ut : u ∈ t) (rs : r ≠ s) : t = r ∨ t = s := by
  by_contra hn
  push Not at hn
  have h2 : (basesAt (bases 𝔾) u).card ≤ 2 := by have := hf u; unfold numBases at this; omega
  have h3 : ({r, s, t} : Finset (Finset V)) ⊆ basesAt (bases 𝔾) u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [mem_basesAt.2 ⟨hr, ur⟩, mem_basesAt.2 ⟨hs, us⟩, mem_basesAt.2 ⟨ht, ut⟩]
  have := Finset.card_le_card h3
  rw [Finset.card_eq_three.2 ⟨r, s, t, rs, hn.1.symm, hn.2.symm, rfl⟩] at this
  omega

/-- The two bases through a centre. -/
theorem two_bases (hf : Flat 𝔾) {u : V} (hu : IsShared 𝔾 u) : ∃ s t, s ∈ bases 𝔾 ∧ t ∈ bases 𝔾 ∧ s ≠ t ∧ u ∈ s ∧ u ∈ t := by
  obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 (show (basesAt (bases 𝔾) u).card = 2 by
    have := numBases_eq hf (v := u); rw [ite_eq_left hu] at this; exact this)
  have h1 : s ∈ basesAt (bases 𝔾) u := by rw [h]; simp
  have h2 : t ∈ basesAt (bases 𝔾) u := by rw [h]; simp
  rw [mem_basesAt] at h1 h2
  exact ⟨s, t, h1.1, h2.1, hst, h1.2, h2.2⟩

/-! ### The nine bases -/

/-- The bases without `{a,b,c}` and `{b,d,e}`. -/
noncomputable def nine (_ : Named x a b c d e y) : Finset (Finset V) := ((bases 𝔾).erase {a, b, c}).erase {b, d, e}

theorem mem_nine (N : Named x a b c d e y) {t : Finset V} : t ∈ N.nine ↔ t ≠ {b, d, e} ∧ t ≠ {a, b, c} ∧ t ∈ bases 𝔾 := by
  simp [nine]

theorem card_nine (N : Named x a b c d e y) : N.nine.card + 2 = (bases 𝔾).card := by
  have h1 := Finset.card_erase_add_one N.B
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨N.BD.symm, N.D⟩)
  unfold nine; omega

/-- `b`, `c`, `e` occur in none of the nine. -/
theorem gone (N : Named x a b c d e y) (hf : Flat 𝔾) {t : Finset V} (ht : t ∈ N.nine) : b ∉ t ∧ c ∉ t ∧ e ∉ t := by
  rw [N.mem_nine] at ht
  refine ⟨fun h => ?_, fun h => ht.2.1 (base_eq' hf N.c_priv ht.2.2 N.B h (by simp)),
    fun h => ht.1 (base_eq' hf N.e_priv ht.2.2 N.D h (by simp))⟩
  rcases third hf N.B N.D ht.2.2 (u := b) (by simp) (by simp) h N.BD with k | k
  exacts [ht.2.1 k, ht.1 k]

/-- Only `y` lies in two of the nine. -/
theorem nine_share (N : Named x a b c d e y) (hf : Flat 𝔾) {s t : Finset V} (hs : s ∈ N.nine) (ht : t ∈ N.nine) (hst : s ≠ t)
    {u : V} (us : u ∈ s) (ut : u ∈ t) : u = y := by
  have hb := N.gone hf hs
  rw [N.mem_nine] at hs ht
  have hsh : IsShared 𝔾 u := by
    by_contra h; exact hst (base_eq' hf h hs.2.2 ht.2.2 us ut)
  rcases (N.shared u).1 hsh with rfl | rfl | rfl | rfl
  · rcases third hf hs.2.2 ht.2.2 N.B us ut (by simp) hst with k | k
    exacts [absurd k.symm hs.2.1, absurd k.symm ht.2.1]
  · exact absurd us hb.1
  · rcases third hf hs.2.2 ht.2.2 N.D us ut (by simp) hst with k | k
    exacts [absurd k.symm hs.1, absurd k.symm ht.1]
  · rfl

/-- Every ray but `b, c, e` lies in one of the nine. -/
theorem exists_nine (N : Named x a b c d e y) (hf : Flat 𝔾) {u : V} (h1 : u ≠ b) (h2 : u ≠ c) (h3 : u ≠ e) : ∃ t ∈ N.nine, u ∈ t := by
  by_cases hs : IsShared 𝔾 u
  · obtain ⟨s, t, s1, t1, hst, us, ut⟩ := two_bases hf hs
    by_cases k : s ∈ N.nine
    · exact ⟨s, k, us⟩
    refine ⟨t, ?_, ut⟩
    rw [N.mem_nine] at k ⊢
    have hs' : s = {b, d, e} ∨ s = {a, b, c} := by tauto
    refine ⟨?_, ?_, t1⟩
    · rintro rfl
      rcases hs' with rfl | rfl
      · exact hst rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, false_or, or_false] at us ut
        exact N.hda (us.symm.trans ut)
    · rintro rfl
      rcases hs' with rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, false_or, or_false] at us ut
        exact N.hda (ut.symm.trans us)
      · exact hst rfl
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (basesAt (bases 𝔾) u).card by have := hf u; unfold numBases at this; omega)
    rw [mem_basesAt] at ht
    refine ⟨t, N.mem_nine.2 ⟨?_, ?_, ht.1⟩, ht.2⟩
    · rintro rfl
      have := ht.2
      simp only [Finset.mem_insert, Finset.mem_singleton, h1, h3, false_or, or_false] at this
      exact hs (this ▸ N.sd)
    · rintro rfl
      have := ht.2
      simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, or_false] at this
      exact hs (this ▸ N.sa)

theorem nine_y (N : Named x a b c d e y) {t : Finset V} (ht : t ∈ bases 𝔾) (hy : y ∈ t) : t ∈ N.nine :=
  N.mem_nine.2 ⟨fun h => (N.iso _ ht hy).2.1 (h ▸ by simp), fun h => (N.iso _ ht hy).1 (h ▸ by simp), ht⟩

/-- No base has its three rays in three different ones of the nine. -/
theorem nine_triangle (N : Named x a b c d e y) (hf : Flat 𝔾) {s t r : Finset V} (hs : s ∈ N.nine) (ht : t ∈ N.nine)
    (hr : r ∈ N.nine) (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r) {u v w : V} (hu : u ∈ s) (hv : v ∈ t) (hw : w ∈ r)
    (h1 : (𝔾).Adj u v) (h2 : (𝔾).Adj u w) (h3 : (𝔾).Adj v w) : False := by
  have hB := base_of h1 h2 h3
  have gs := N.gone hf hs
  have gt := N.gone hf ht
  have gr := N.gone hf hr
  have hm : ({u, v, w} : Finset V) ∈ N.nine := by
    refine N.mem_nine.2 ⟨fun h => ?_, fun h => ?_, hB⟩
    · have : e ∈ ({u, v, w} : Finset V) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [gs.2.2 hu, gt.2.2 hv, gr.2.2 hw]
    · have : c ∈ ({u, v, w} : Finset V) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [gs.2.1 hu, gt.2.1 hv, gr.2.1 hw]
  -- at most one of the three bases is `{u,v,w}`; the two others share a ray with it, so `y` twice
  have k : ∀ {z : V} {q : Finset V}, z ∈ ({u, v, w} : Finset V) → q ∈ N.nine → z ∈ q → q ≠ {u, v, w} → z = y := fun h1 h2 h3 h4 =>
    N.nine_share hf h2 hm h4 h3 h1
  by_cases e1 : s = {u, v, w}
  · have := k (by simp) ht hv (fun h => hst (e1.trans h.symm))
    have := k (by simp) hr hw (fun h => hsr (e1.trans h.symm))
    exact h3.ne (by simp_all)
  · have hu' := k (by simp) hs hu e1
    by_cases e2 : t = {u, v, w}
    · have := k (by simp) hr hw (fun h => htr (e2.trans h.symm))
      exact h2.ne (by simp_all)
    · have := k (by simp) ht hv e2
      exact h1.ne (by simp_all)

end Named

/-- `family_contacts` (`TwoMoreLines`) for eight bases of a system with at most twelve bases. -/
theorem eight_contacts (H : EightBound) (h : IsKS x) (h12 : (bases 𝔾).card ≤ 12) {R : Finset (Finset V)} (h8 : R.card = 8)
    (hR : R ⊆ bases 𝔾) (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t)
    (hT : ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, s ≠ t → s ≠ r → t ≠ r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ¬((𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c)) :
    ({p ∈ R ×ˢ R | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b} : Finset (Finset V × Finset V)).card ≤ 48 := by
  let σ : Fin 8 ≃ R := (R.equivFinOfCardEq h8).symm
  have τ' : ∀ t : R, Nonempty (Fin 3 ≃ t.1) := fun t => ⟨(t.1.equivFinOfCardEq (mem_bases.1 (hR t.2)).card_eq).symm⟩
  let τ : ∀ t : R, Fin 3 ≃ t.1 := fun t => (τ' t).some
  let f : Fin 8 → Fin 3 → V := fun i a => (τ (σ i) a).1
  have fm : ∀ i a, f i a ∈ (σ i).1 := fun i a => (τ (σ i) a).2
  have fs : ∀ i, ∀ u ∈ (σ i).1, ∃ a, f i a = u := fun i u hu => ⟨(τ (σ i)).symm ⟨u, hu⟩, by simp [f]⟩
  have sne : ∀ i j, i ≠ j → (σ i).1 ≠ (σ j).1 := fun i j hij e => hij (σ.injective (Subtype.ext e))
  have fne : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b := fun i j hij a b e =>
    Finset.disjoint_left.1 (hd _ (σ i).2 _ (σ j).2 (sne i j hij)) (fm i a) (e ▸ fm j b)
  have hD : DisjointBases fun i a => x (f i a) := by
    refine ⟨fun i a => h.ne_zero _, fun i a b hab => ?_, fun i j hij a b r => h.not_parallel _ _ (fne i j hij a b) r, ?_⟩
    · exact (adj_of (hR (σ i).2) (fm i a) (fm i b) fun e => hab ((τ (σ i)).injective (Subtype.ext e))).2
    · rintro i j l hij hil hjl a b c ⟨h1, h2, h3⟩
      exact hT _ (σ i).2 _ (σ j).2 _ (σ l).2 (sne _ _ hij) (sne _ _ hil) (sne _ _ hjl) _ (fm i a) _ (fm j b) _ (fm l c)
        ⟨⟨fne _ _ hij _ _, h1⟩, ⟨fne _ _ hil _ _, h2⟩, ⟨fne _ _ hjl _ _, h3⟩⟩
  have h1 := H x h h12 f hD
  unfold contacts at h1
  have h2 := two_mul_pairs (fun i j : Fin 8 => ∃ a b, ⟪x (f i a), x (f j b)⟫_ℝ = 0) fun i j ⟨a, b, k⟩ => ⟨b, a, by rwa [real_inner_comm]⟩
  have h3 := h2.le.trans (Nat.mul_le_mul_left 2 (le_trans (le_of_eq (by congr)) h1))
  refine le_trans ?_ h3
  refine Finset.card_le_card_of_surjOn (fun p => ((σ p.1).1, (σ p.2).1)) ?_
  rintro ⟨s, t⟩ hst
  obtain ⟨hst, hne, a, ha, b, hb, hab⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hst)
  obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
  obtain ⟨i, hi⟩ := σ.surjective ⟨s, hs⟩
  obtain ⟨j, hj⟩ := σ.surjective ⟨t, ht⟩
  have ei : (σ i).1 = s := by rw [hi]
  have ej : (σ j).1 = t := by rw [hj]
  obtain ⟨a', ha'⟩ := fs i a (ei ▸ ha)
  obtain ⟨b', hb'⟩ := fs j b (ej ▸ hb)
  refine ⟨(i, j), ?_, by simp [ei, ej]⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun e => hne (by rw [← ei, ← ej, e]), a', b', by rw [ha', hb']; exact hab.2⟩

namespace Named

variable {a b c d e y : V}

/-- `m` split: the extra neighbours outside a set. -/
theorem mm_split (u : V) (Z : Finset V) :
    mm 𝔾 u = ({v ∈ partners 𝔾 u | v ∉ Z} : Finset V).card + ({v ∈ partners 𝔾 u | v ∈ Z} : Finset V).card := by
  unfold mm
  have := Finset.card_filter_add_card_filter_not (s := partners 𝔾 u) (fun v => v ∈ Z)
  omega

/-- **The count of section 1.** -/
theorem count (N : Named x a b c d e y) (S : Covered11 x) (H : EightBound) :
    numExtra 𝔾 + mm 𝔾 y ≤ 31 + (mm 𝔾 b + mm 𝔾 c + mm 𝔾 e) + ({v ∈ partners 𝔾 y | v ∈ ({b, c, e} : Finset V)} : Finset V).card := by
  have hf := S.flat
  have hN := S.square
  obtain ⟨T1, T2, hT1, hT2, hT, y1, y2⟩ := two_bases hf N.sy
  have n1 := N.nine_y hT1 y1
  have n2 := N.nine_y hT2 y2
  have onlyT : ∀ t ∈ N.nine, y ∈ t → t = T1 ∨ t = T2 := fun t ht hy => third hf hT1 hT2 (N.mem_nine.1 ht).2.2 y1 y2 hy hT
  let R := N.nine
  let R1 := R.erase T2
  have r1 : ∀ t ∈ R1, t ∈ N.nine ∧ t ≠ T2 := fun t ht => ⟨Finset.mem_of_mem_erase ht, Finset.ne_of_mem_erase ht⟩
  have c9 := N.card_nine
  rw [S.eleven] at c9
  have c8 : R1.card = 8 := by rw [Finset.card_erase_of_mem n2]; show N.nine.card - 1 = 8; omega
  -- the pairs of bases in contact
  let P : Finset (Finset V × Finset V) := {p ∈ R1 ×ˢ R1 | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b}
  have hP : P.card ≤ 48 := eight_contacts H S.ks (by rw [S.eleven]; norm_num) c8 (fun t ht => (N.mem_nine.1 (r1 t ht).1).2.2)
    (fun s hs t ht hst => Finset.disjoint_left.2 fun u us ut => by
      have := N.nine_share hf (r1 s hs).1 (r1 t ht).1 hst us ut
      subst this
      rcases onlyT s (r1 s hs).1 us with rfl | rfl
      · rcases onlyT t (r1 t ht).1 ut with rfl | rfl
        exacts [hst rfl, (r1 _ ht).2 rfl]
      · exact (r1 _ hs).2 rfl)
    fun s hs t ht r hr hst hsr htr u hu v hv w hw ⟨h1, h2, h3⟩ =>
      N.nine_triangle hf (r1 s hs).1 (r1 t ht).1 (r1 r hr).1 hst hsr htr hu hv hw h1 h2 h3
  let R0 := R1.erase T1
  have c7 : R0.card = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hT, n1⟩), c8]
  let P' : Finset (Finset V × Finset V) := R0.image (fun t => (T2, t)) ∪ R0.image fun t => (t, T2)
  have hP' : P'.card ≤ 14 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := R0) (f := fun t => (T2, t))
    have h2 := Finset.card_image_le (s := R0) (f := fun t => (t, T2))
    omega
  -- a base for every ray, once with `T1` and once with `T2` for `y`
  let Z : Finset V := {b, c, e}
  have hβ : ∀ T ∈ N.nine, y ∈ T → ∃ β : V → Finset V, (∀ u, u ∉ Z → β u ∈ N.nine ∧ u ∈ β u) ∧ β y = T := fun T hT yT => by
    have : ∀ u, ∃ t, (u ∉ Z → t ∈ N.nine ∧ u ∈ t) ∧ (u = y → t = T) := fun u => by
      by_cases k : u = y
      · subst k; exact ⟨T, fun _ => ⟨hT, yT⟩, fun _ => rfl⟩
      by_cases h : u ∈ Z
      · exact ⟨∅, fun h' => absurd h h', fun h' => absurd h' k⟩
      · simp only [Z, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        obtain ⟨t, t1, t2⟩ := N.exists_nine hf h.1 h.2.1 h.2.2
        exact ⟨t, fun _ => ⟨t1, t2⟩, fun h' => absurd h' k⟩
    choose β b1 b2 using this
    exact ⟨β, b1, b2 y rfl⟩
  obtain ⟨β, b1, b2⟩ := hβ T1 n1 y1
  obtain ⟨γ, g1, g2⟩ := hβ T2 n2 y2
  have base : ∀ t ∈ N.nine, t ∈ bases 𝔾 := fun t ht => (N.mem_nine.1 ht).2.2
  -- the bases of an extra pair have no ray in common
  have apart : ∀ {u v s t}, Partner 𝔾 u v → s ∈ N.nine → t ∈ N.nine → u ∈ s → v ∈ t → s ≠ t ∧ Disjoint s t := by
    intro u v s t hp hs ht us vt
    have hst : s ≠ t := by rintro rfl; exact (partner_iff.1 hp).2 ⟨s, base s hs, us, vt⟩
    refine ⟨hst, Finset.disjoint_left.2 fun w ws wt => ?_⟩
    have hw := N.nine_share hf hs ht hst ws wt
    have uw : u ≠ w := by rintro rfl; exact (partner_iff.1 hp).2 ⟨t, base t ht, wt, vt⟩
    have vw : v ≠ w := by rintro rfl; exact (partner_iff.1 hp).2 ⟨s, base s hs, us, ws⟩
    exact hp.2 ⟨w, adj_of (base s hs) us ws uw, adj_of (base t ht) vt wt vw⟩
  -- the extra pairs that survive
  let Q : Finset (V × V) := {p | Partner 𝔾 p.1 p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z}
  let Qy : Finset (V × V) := {p | (Partner 𝔾 p.1 p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z) ∧ (p.1 = y ∨ p.2 = y)}
  have two : Q.card + Qy.card ≤ 62 := by
    have inj : ∀ δ : V → Finset V, (∀ u, u ∉ Z → δ u ∈ N.nine ∧ u ∈ δ u) → Set.InjOn (fun p : V × V => (δ p.1, δ p.2)) Q := by
      rintro δ hδ ⟨u, v⟩ h ⟨u', v'⟩ h' e
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h)
      obtain ⟨-, h1', h2', h3'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h')
      simp only [Prod.mk.injEq] at e
      have k := apart h1 (hδ u h2).1 (hδ v h3).1 (hδ u h2).2 (hδ v h3).2
      obtain ⟨r1, r2⟩ := one_contact hN (base _ (hδ u h2).1) (base _ (hδ v h3).1) k.2 (hδ u h2).2 (e.1 ▸ (hδ u' h2').2)
        (hδ v h3).2 (e.2 ▸ (hδ v' h3').2) h1.1 h1'.1
      simp only at r1 r2; rw [r1, r2]
    have sub : Qy ⊆ Q := fun p hp => by
      obtain ⟨-, h, -⟩ := Finset.mem_filter.1 hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [← Finset.card_image_of_injOn (inj β b1), ← Finset.card_image_of_injOn ((inj γ g1).mono (Finset.coe_subset.2 sub)),
      ← Finset.card_union_of_disjoint]
    · refine (Finset.card_le_card (t := P ∪ P') ?_).trans ((Finset.card_union_le _ _).trans (by omega))
      -- membership
      have key : ∀ δ : V → Finset V, (∀ u, u ∉ Z → δ u ∈ N.nine ∧ u ∈ δ u) → ∀ p ∈ Q, (δ p.1, δ p.2) ∈ P ∪ P' := by
        rintro δ hδ ⟨u, v⟩ h
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 h
        have k := apart h1 (hδ u h2).1 (hδ v h3).1 (hδ u h2).2 (hδ v h3).2
        have d12 : ¬Disjoint T1 T2 := fun h => Finset.disjoint_left.1 h y1 y2
        by_cases e1 : δ u = T2
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨δ v, ?_, by simp [e1]⟩))
          refine Finset.mem_erase.2 ⟨fun e => d12 (e ▸ e1 ▸ k.2.symm), Finset.mem_erase.2 ⟨fun e => k.1 (e1.trans e.symm), (hδ v h3).1⟩⟩
        by_cases e2 : δ v = T2
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨δ u, ?_, by simp [e2]⟩))
          exact Finset.mem_erase.2 ⟨fun e => d12 (e ▸ e2 ▸ k.2), Finset.mem_erase.2 ⟨e1, (hδ u h2).1⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨e1, (hδ u h2).1⟩,
            Finset.mem_erase.2 ⟨e2, (hδ v h3).1⟩⟩, k.1, u, (hδ u h2).2, v, (hδ v h3).2, h1.1⟩)
      refine Finset.union_subset ?_ ?_
      · rintro _ h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h; exact key β b1 p hp
      · rintro _ h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h; exact key γ g1 p (sub hp)
    · -- the two images are disjoint
      refine Finset.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨⟨u', v'⟩, h', e⟩ := Finset.mem_image.1 hz'
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 h
      obtain ⟨-, ⟨h1', h2', h3'⟩, hy⟩ := Finset.mem_filter.1 h'
      simp only [Prod.mk.injEq] at e h1 h2 h3 h1' h2' h3' hy
      have k := apart h1 (b1 u h2).1 (b1 v h3).1 (b1 u h2).2 (b1 v h3).2
      obtain ⟨r1, r2⟩ := one_contact hN (base _ (b1 u h2).1) (base _ (b1 v h3).1) k.2 (b1 u h2).2 (e.1 ▸ (g1 u' h2').2)
        (b1 v h3).2 (e.2 ▸ (g1 v' h3').2) h1.1 h1'.1
      subst r1; subst r2
      rcases hy with rfl | rfl
      · exact hT (by rw [← b2, ← g2]; exact e.1.symm)
      · exact hT (by rw [← b2, ← g2]; exact e.2.symm)
  -- how many survive
  have fib : ∀ A : V → V → Prop, ({p : V × V | A p.1 p.2} : Finset (V × V)).card = ∑ u, ({v | A u v} : Finset V).card := by
    intro A
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.card_bij' (fun p _ => p.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      obtain ⟨h1, rfl⟩ := h; exact h1
    · intro b h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h, trivial⟩
    · rintro ⟨p, q⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨h1, rfl⟩ := h; rfl
    · intros; rfl
  have q1 : 2 * numExtra 𝔾 ≤ Q.card + 2 * (mm 𝔾 b + mm 𝔾 c + mm 𝔾 e) := by
    let M : V → Finset (V × V) := fun u => (partners 𝔾 u).image (fun z => (u, z)) ∪ (partners 𝔾 u).image fun z => (z, u)
    have hM : ∀ u, (M u).card ≤ 2 * mm 𝔾 u := fun u => by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := Finset.card_image_le (s := partners 𝔾 u) (f := fun z => (u, z))
      have h2 := Finset.card_image_le (s := partners 𝔾 u) (f := fun z => (z, u))
      unfold mm; omega
    have eQ : 2 * numExtra 𝔾 = ({p : V × V | Partner 𝔾 p.1 p.2} : Finset (V × V)).card := by
      rw [fib fun u v => Partner 𝔾 u v, ← sum_mm]; rfl
    have hs : ({p : V × V | Partner 𝔾 p.1 p.2} : Finset (V × V)) ⊆ Q ∪ (M b ∪ (M c ∪ M e)) := by
      rintro ⟨u, v⟩ h
      have hp := (Finset.mem_filter.1 h).2
      simp only at hp
      have hv : ∀ z, u = z ∨ v = z → (u, v) ∈ M z := by
        rintro z (rfl | rfl)
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, by simpa [partners] using hp, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, by simpa [partners] using partner_symm hp, rfl⟩)
      by_cases hZ : u ∉ Z ∧ v ∉ Z
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hZ⟩)
      refine Finset.mem_union_right _ ?_
      simp only [Z, Finset.mem_insert, Finset.mem_singleton, not_and_or, not_or, not_not] at hZ
      simp only [Finset.mem_union]
      have : (u = b ∨ v = b) ∨ (u = c ∨ v = c) ∨ (u = e ∨ v = e) := by tauto
      rcases this with k | k | k
      exacts [Or.inl (hv _ k), Or.inr (Or.inl (hv _ k)), Or.inr (Or.inr (hv _ k))]
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le Q (M b ∪ (M c ∪ M e))
    have h3 := Finset.card_union_le (M b) (M c ∪ M e)
    have h4 := Finset.card_union_le (M c) (M e)
    have := hM b
    have := hM c
    have := hM e
    omega
  have yZ : y ∉ Z := by simp [Z, N.hyb, N.hyc, N.hye]
  have q2 : 2 * ({v ∈ partners 𝔾 y | v ∉ Z} : Finset V).card ≤ Qy.card := by
    have h1 : (({v ∈ partners 𝔾 y | v ∉ Z} : Finset V).image fun v => (y, v)) ∪ (({v ∈ partners 𝔾 y | v ∉ Z} : Finset V).image fun v => (v, y)) ⊆ Qy := by
      refine Finset.union_subset ?_ ?_ <;> intro p hp <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp <;>
        simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hv.1, yZ, hv.2⟩, Or.inl rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨partner_symm hv.1, hv.2, yZ⟩, Or.inr rfl⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at h2
    · omega
    · refine Finset.disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨v', hv', e⟩ := Finset.mem_image.1 hp'
      simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv.1.1.ne (Prod.mk.inj e).2
  have q3 := mm_split (x := x) y Z
  have : ({v ∈ partners 𝔾 y | v ∈ Z} : Finset V).card = ({v ∈ partners 𝔾 y | v ∈ ({b, c, e} : Finset V)} : Finset V).card := rfl
  omega

end Named

end LastPattern
