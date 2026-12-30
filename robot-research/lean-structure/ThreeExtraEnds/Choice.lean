import ThreeExtraEnds.Core
import ThreeExtraEnds.Rows

/-!
# Choices from short lists, for the graph `G`

`Lists`: `k` single bases `K i` with allowed rays `A i`, and a set `X` of further rays; `one`, `two`: a row of `Rows.lean` with one or two
such sets gives a choice of pairwise not joined rays.  `pick2`: two single bases with two allowed rays each and at least two further rays.
-/

set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V}

/-- `k` disjoint cliques of three with allowed vertices. -/
structure Singles (G : SimpleGraph V) (k : ℕ) (K A : ℕ → Finset V) : Prop where
  square : NoSquare G
  three : ∀ i < k, (K i).card = 3
  clique : ∀ i < k, ∀ a ∈ K i, ∀ b ∈ K i, a ≠ b → G.Adj a b
  disj : ∀ i < k, ∀ j < k, i ≠ j → ∀ v ∈ K i, v ∉ K j
  sub : ∀ i < k, A i ⊆ K i

theorem enum {A K : Finset V} (hK : K.card = 3) (hA : A ⊆ K) [Inhabited V] : ∃ e : ℕ → V, (∀ j < 3, e j ∈ K) ∧
    (∀ i < 3, ∀ j < 3, e i = e j → i = j) ∧ ∀ j < A.card, e j ∈ A := by
  have hl : (A.toList ++ (K \ A).toList).length = 3 := by
    rw [List.length_append, Finset.length_toList, Finset.length_toList]
    have := Finset.card_sdiff_add_card_eq_card hA; omega
  have hnd : (A.toList ++ (K \ A).toList).Nodup := List.nodup_append.2 ⟨A.nodup_toList, (K \ A).nodup_toList, fun a ha b hb e => by
    subst e; exact (Finset.mem_sdiff.1 (Finset.mem_toList.1 hb)).2 (Finset.mem_toList.1 ha)⟩
  refine ⟨fun j => (A.toList ++ (K \ A).toList).getD j default, fun j hj => ?_, fun i hi j hj e => ?_, fun j hj => ?_⟩
  · simp only
    rw [List.getD_eq_getElem _ _ (by omega)]
    have := List.getElem_mem (l := A.toList ++ (K \ A).toList) (n := j) (by omega)
    rcases List.mem_append.1 this with h | h
    · exact hA (Finset.mem_toList.1 h)
    · exact (Finset.mem_sdiff.1 (Finset.mem_toList.1 h)).1
  · simp only at e
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    exact (List.Nodup.getElem_inj_iff hnd).1 e
  · simp only
    have : j < A.toList.length := by rwa [Finset.length_toList]
    have h3 := Finset.card_le_card hA
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left this]
    exact Finset.mem_toList.1 (List.getElem_mem _)

theorem enumX {X : Finset V} [Inhabited V] : ∃ x : ℕ → V, (∀ j < X.card, x j ∈ X) ∧ ∀ i < X.card, ∀ j < X.card, x i = x j → i = j := by
  have hl := X.length_toList
  refine ⟨fun j => X.toList.getD j default, fun j hj => ?_, fun i hi j hj e => ?_⟩
  · simp only
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Finset.mem_toList.1 (List.getElem_mem _)
  · simp only at e
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    exact (List.Nodup.getElem_inj_iff X.nodup_toList).1 e

/-- What a shape must look like: `k` cliques with `s i` allowed points each, then one interval of `m₁` points and one of `m₂`. -/
structure Rows.Fit (sh : Rows.Shape) (k : ℕ) (s : ℕ → ℕ) (m₁ m₂ : ℕ) : Prop where
  n : sh.n = 3 * k + m₁ + m₂
  base : ∀ c ∈ sh.B, Rows.ca c < 3 * k ∧ Rows.cb c < 3 * k ∧ Rows.ca c / 3 = Rows.cb c / 3 ∧ Rows.ca c ≠ Rows.cb c
  slots : ∀ i < k, (3 * i, 3 * i + s i) ∈ sh.L
  list : (3 * k, 3 * k + m₁) ∈ sh.L
  list' : m₂ = 0 ∨ (3 * k + m₁, 3 * k + m₁ + m₂) ∈ sh.L
  L : ∀ l ∈ sh.L, (∃ i < k, l = (3 * i, 3 * i + s i)) ∨ l = (3 * k, 3 * k + m₁) ∨ l = (3 * k + m₁, 3 * k + m₁ + m₂)
  X : ∀ l ∈ sh.X, l = (3 * k, 3 * k + m₁) ∨ (0 < m₂ ∧ l = (3 * k + m₁, 3 * k + m₁ + m₂))
  s3 : ∀ i < k, s i ≤ 3

/-- **A row for two sets `X`, `Y`** (`m₂ = 0`: only `X`). -/
theorem Singles.row {k : ℕ} {K A : ℕ → Finset V} (H : Singles G k K A) {sh : Rows.Shape} {s : ℕ → ℕ} {m₁ m₂ : ℕ} (hf : Rows.Fit sh k s m₁ m₂)
    (hch : ∀ g, Rows.Gr sh g → Rows.Sol sh g) (hs : ∀ i < k, s i ≤ (A i).card) {X Y : Finset V} (hX : m₁ ≤ X.card) (hY : m₂ ≤ Y.card)
    (hm : 0 < m₁) (dX : ∀ i < k, ∀ v ∈ K i, v ∉ X) (dY : 0 < m₂ → ∀ i < k, ∀ v ∈ K i, v ∉ Y) (dXY : 0 < m₂ → ∀ v ∈ X, v ∉ Y)
    (cX : ∀ z, ((∃ i < k, z ∈ K i) ∨ (0 < m₂ ∧ z ∈ Y)) → (X.filter fun u => G.Adj z u).card ≤ 2)
    (cY : 0 < m₂ → ∀ z, ((∃ i < k, z ∈ K i) ∨ z ∈ X) → (Y.filter fun u => G.Adj z u).card ≤ 2) :
    ∃ c : Set V, Ind G c ∧ (∀ v ∈ c, (∃ i < k, v ∈ A i) ∨ v ∈ X ∨ (0 < m₂ ∧ v ∈ Y)) ∧ (∀ i < k, ∃ v ∈ A i, v ∈ c) ∧ (∃ v ∈ X, v ∈ c) ∧
      (0 < m₂ → ∃ v ∈ Y, v ∈ c) := by
  obtain ⟨v₀, -⟩ := Finset.card_pos.1 (hm.trans_le hX)
  have : Inhabited V := ⟨v₀⟩
  have hen : ∀ i, ∃ e : ℕ → V, i < k → (∀ j < 3, e j ∈ K i) ∧ (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ ∀ j < (A i).card, e j ∈ A i := fun i => by
    by_cases hi : i < k
    · obtain ⟨e, h⟩ := enum (H.three i hi) (H.sub i hi); exact ⟨e, fun _ => h⟩
    · exact ⟨fun _ => v₀, fun h => absurd h hi⟩
  choose e he using hen
  obtain ⟨x, x1, x2⟩ := enumX (X := X)
  obtain ⟨y, y1, y2⟩ := enumX (X := Y)
  let u : ℕ → V := fun a => if a < 3 * k then e (a / 3) (a % 3) else if a < 3 * k + m₁ then x (a - 3 * k) else y (a - 3 * k - m₁)
  have uK : ∀ a < 3 * k, u a = e (a / 3) (a % 3) ∧ u a ∈ K (a / 3) := fun a ha => by
    have : u a = e (a / 3) (a % 3) := by simp only [u, ha, ite_true]
    exact ⟨this, this ▸ (he (a / 3) (by omega)).1 _ (Nat.mod_lt _ (by norm_num))⟩
  have uX : ∀ a, 3 * k ≤ a → a < 3 * k + m₁ → u a = x (a - 3 * k) ∧ u a ∈ X := fun a h1 h2 => by
    have : u a = x (a - 3 * k) := by simp only [u, not_lt.2 h1, h2, ite_true, ite_false]
    exact ⟨this, this ▸ x1 _ (by omega)⟩
  have uY : ∀ a, 3 * k + m₁ ≤ a → a < 3 * k + m₁ + m₂ → u a = y (a - 3 * k - m₁) ∧ u a ∈ Y := fun a h1 h2 => by
    have h3 : ¬a < 3 * k := by omega
    have : u a = y (a - 3 * k - m₁) := by simp only [u, h3, not_lt.2 h1, ite_false]
    exact ⟨this, this ▸ y1 _ (by omega)⟩
  have cases : ∀ a < sh.n, a < 3 * k ∨ (3 * k ≤ a ∧ a < 3 * k + m₁) ∨ (3 * k + m₁ ≤ a ∧ a < 3 * k + m₁ + m₂) := fun a ha => by
    rw [hf.n] at ha; omega
  have inj : ∀ a < sh.n, ∀ b < sh.n, u a = u b → a = b := fun a ha b hb h => by
    rcases cases a ha with a1 | a1 | a1 <;> rcases cases b hb with b1 | b1 | b1
    · obtain ⟨p1, p2⟩ := uK a a1; obtain ⟨q1, q2⟩ := uK b b1
      have h3 : a / 3 = b / 3 := by
        by_contra n
        exact H.disj _ (by omega) _ (by omega) n _ p2 (h ▸ q2)
      rw [p1, q1, h3] at h
      have := (he (b / 3) (by omega)).2.1 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h
      omega
    · exact (dX _ (by omega) _ (uK a a1).2 (h ▸ (uX b b1.1 b1.2).2)).elim
    · exact (dY (by omega) _ (by omega) _ (uK a a1).2 (h ▸ (uY b b1.1 b1.2).2)).elim
    · exact (dX _ (by omega) _ (uK b b1).2 (h ▸ (uX a a1.1 a1.2).2)).elim
    · have p := uX a a1.1 a1.2; have q := uX b b1.1 b1.2
      have := x2 _ (by omega) _ (by omega) (p.1.symm.trans (h.trans q.1)); omega
    · exact (dXY (by omega) _ (uX a a1.1 a1.2).2 (h ▸ (uY b b1.1 b1.2).2)).elim
    · exact (dY (by omega) _ (by omega) _ (uK b b1).2 (h ▸ (uY a a1.1 a1.2).2)).elim
    · exact (dXY (by omega) _ (uX b b1.1 b1.2).2 (h ▸ (uY a a1.1 a1.2).2)).elim
    · have p := uY a a1.1 a1.2; have q := uY b b1.1 b1.2
      have := y2 _ (by omega) _ (by omega) (p.1.symm.trans (h.trans q.1)); omega
  let g : ℕ → ℕ → Prop := fun a b => a < sh.n ∧ b < sh.n ∧ G.Adj (u a) (u b)
  have three : ∀ {Z : Finset V} {z : V}, (Z.filter fun u => G.Adj z u).card ≤ 2 → ∀ {a b c : V}, a ∈ Z → b ∈ Z → c ∈ Z → a ≠ b → a ≠ c → b ≠ c →
      G.Adj z a → G.Adj z b → ¬G.Adj z c := by
    intro Z z h a b c ha hb hc n1 n2 n3 h1 h2 h3
    exact absurd h (not_le.2 (Finset.two_lt_card_iff.2
      ⟨a, b, c, Finset.mem_filter.2 ⟨ha, h1⟩, Finset.mem_filter.2 ⟨hb, h2⟩, Finset.mem_filter.2 ⟨hc, h3⟩, n1, n2, n3⟩))
  have hg : Rows.Gr sh g := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun a h => h.2.2.ne rfl, fun a b h => h.1, fun a b c d n1 n2 h1 h2 h3 h4 => ?_, fun c hc => ?_, ?_⟩
    · rcases H.square (u a) (u b) (u c) (u d) h1.2.2 h2.2.2 h3.2.2 h4.2.2 with h | h
      · exact n1 (inj _ h1.1 _ h2.2.1 h)
      · exact n2 (inj _ h1.2.1 _ h3.2.1 h)
    · obtain ⟨b1, b2, b3, b4⟩ := hf.base c hc
      have hn := hf.n
      refine ⟨by omega, by omega, H.clique _ (by omega) _ (uK _ b1).2 _ (b3 ▸ (uK _ b2).2) fun e => b4 (inj _ (by omega) _ (by omega) e)⟩
    · intro m hm a ha p q r hp hq hr n1 n2 n3 g1 g2 g3
      have hu : ∀ {p q}, p ≠ q → p < sh.n → q < sh.n → u p ≠ u q := fun n h1 h2 e => n (inj _ h1 _ h2 e)
      rw [Rows.isIn_iff] at hp hq hr
      have ha' : ¬(m.1 ≤ a ∧ a < m.2) := fun h => by rw [Rows.isIn_iff.2 h] at ha; cases ha
      rcases hf.X m hm with rfl | ⟨h2, rfl⟩
      · refine three (cX (u a) ?_) (uX p hp.1 hp.2).2 (uX q hq.1 hq.2).2 (uX r hr.1 hr.2).2 (hu n1 g1.2.1 g2.2.1) (hu n2 g1.2.1 g3.2.1)
          (hu n3 g2.2.1 g3.2.1) g1.2.2 g2.2.2 g3.2.2
        rcases cases a g1.1 with a1 | a1 | a1
        · exact Or.inl ⟨_, by omega, (uK a a1).2⟩
        · exact absurd a1 ha'
        · exact Or.inr ⟨by omega, (uY a a1.1 a1.2).2⟩
      · refine three (cY h2 (u a) ?_) (uY p hp.1 hp.2).2 (uY q hq.1 hq.2).2 (uY r hr.1 hr.2).2 (hu n1 g1.2.1 g2.2.1) (hu n2 g1.2.1 g3.2.1)
          (hu n3 g2.2.1 g3.2.1) g1.2.2 g2.2.2 g3.2.2
        rcases cases a g1.1 with a1 | a1 | a1
        · exact Or.inl ⟨_, by omega, (uK a a1).2⟩
        · exact Or.inr (uX a a1.1 a1.2).2
        · exact absurd a1 ha'
  obtain ⟨S, h1, h2⟩ := hch g hg
  have ln : ∀ l ∈ sh.L, ∀ a, l.1 ≤ a → a < l.2 → a < sh.n := fun l hl a a1 a2 => by
    have hn := hf.n
    rcases hf.L l hl with ⟨i, hi, rfl⟩ | rfl | rfl
    · have := hf.s3 i hi; simp only at a1 a2; omega
    · simp only at a1 a2; omega
    · simp only at a1 a2; omega
  have uA : ∀ i < k, ∀ a, 3 * i ≤ a → a < 3 * i + s i → u a ∈ A i := fun i hi a a1 a2 => by
    have := hf.s3 i hi
    have e1 : a / 3 = i := by omega
    have := (uK a (by omega)).1
    rw [this, e1]
    exact (he i hi).2.2 _ (by have := hs i hi; omega)
  refine ⟨{v | ∃ l ∈ sh.L, ∃ a, l.1 ≤ a ∧ a < l.2 ∧ S a ∧ u a = v}, ?_, ?_, fun i hi => ?_, ?_, fun hm2 => ?_⟩
  · rintro _ ⟨l, hl, a, a1, a2, a3, rfl⟩ _ ⟨l', hl', b, b1, b2, b3, rfl⟩ hab
    exact h1 a b a3 b3 ⟨ln l hl a a1 a2, ln l' hl' b b1 b2, hab⟩
  · rintro _ ⟨l, hl, a, a1, a2, a3, rfl⟩
    rcases hf.L l hl with ⟨i, hi, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨i, hi, uA i hi a a1 a2⟩
    · exact Or.inr (Or.inl (uX a a1 a2).2)
    · simp only at a1 a2
      exact Or.inr (Or.inr ⟨by omega, (uY a a1 a2).2⟩)
  · obtain ⟨a, a1, a2⟩ := h2 _ (hf.slots i hi)
    rw [Rows.isIn_iff] at a1
    exact ⟨u a, uA i hi a a1.1 a1.2, _, hf.slots i hi, a, a1.1, a1.2, a2, rfl⟩
  · obtain ⟨a, a1, a2⟩ := h2 _ hf.list
    rw [Rows.isIn_iff] at a1
    exact ⟨u a, (uX a a1.1 a1.2).2, _, hf.list, a, a1.1, a1.2, a2, rfl⟩
  · have hl := hf.list'.resolve_left (by omega)
    obtain ⟨a, a1, a2⟩ := h2 _ hl
    rw [Rows.isIn_iff] at a1
    exact ⟨u a, (uY a a1.1 a1.2).2, _, hl, a, a1.1, a1.2, a2, rfl⟩

/-! ### Two single bases by hand -/

/-- Between two disjoint cliques of three there is at most one edge. -/
theorem contact (hG : NoSquare G) {K L : Finset V} (hK : K.card = 3) (hL : L.card = 3) (cK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (cL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b) (hd : ∀ v ∈ K, v ∉ L) {a a' b b' : V} (ha : a ∈ K) (ha' : a' ∈ K) (hb : b ∈ L) (hb' : b' ∈ L)
    (h1 : G.Adj a b) (h2 : G.Adj a' b') : a = a' ∧ b = b' := by
  have hd' : ∀ v ∈ L, v ∉ K := fun v h1 h2 => hd v h2 h1
  by_cases e : a = a'
  · subst e; exact ⟨rfl, hit_le hG hL cL (hd a ha) hb hb' h1 h2⟩
  by_cases e' : b = b'
  · subst e'; exact ⟨hit_le hG hK cK (hd' b hb) ha ha' h1.symm h2.symm, rfl⟩
  exfalso
  rcases hG a b b' a' h1 (cL b hb b' hb' e') h2.symm (cK a' ha' a ha (Ne.symm e)) with h | h
  · exact hd a ha (h ▸ hb')
  · exact hd a' ha' (h ▸ hb)

/-- **Two single bases with two allowed rays each, and two further rays.** -/
theorem pick2 (hG : NoSquare G) {K L A B Y : Finset V} (hK : K.card = 3) (hL : L.card = 3) (cK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (cL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b) (hd : ∀ v ∈ K, v ∉ L) (hA : A ⊆ K) (hB : B ⊆ L) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hY2 : 2 ≤ Y.card) (yK : ∀ y ∈ Y, y ∉ K) (yL : ∀ y ∈ Y, y ∉ L) :
    ∃ y ∈ Y, ∃ a ∈ A, ∃ b ∈ B, ¬G.Adj y a ∧ ¬G.Adj y b ∧ ¬G.Adj a b := by
  by_contra! hcon
  -- each `y` hits a ray of `A` and a ray of `B`, the other ones of a contact
  have key : ∀ y ∈ Y, ∃ a ∈ A, ∃ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B, G.Adj a b ∧ a' ≠ a ∧ b' ≠ b ∧ G.Adj y a' ∧ G.Adj y b' ∧ A = {a, a'} ∧ B = {b, b'} := by
    intro y hy
    have one : ∀ {K A : Finset V}, K.card = 3 → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) → A ⊆ K → y ∉ K → 2 ≤ A.card → (A.filter fun a => ¬G.Adj y a).Nonempty :=
      fun {K A} hK cK hA hyK h2 => by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
        obtain ⟨a, ha, b, hb, n⟩ := Finset.one_lt_card.1 h2
        exact n (hit_le hG hK cK hyK (hA ha) (hA hb) (by simpa using hn ha) (by simpa using hn hb))
    obtain ⟨a, ha⟩ := one hK cK hA (yK y hy) hA2
    obtain ⟨b, hb⟩ := one hL cL hB (yL y hy) hB2
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    have hab := hcon y hy a a1 b b1 a2 b2
    have allA : ∀ a' ∈ A, a' ≠ a → G.Adj y a' := fun a' h1 n => by
      by_contra h; exact n (contact hG hK hL cK cL hd (hA h1) (hA a1) (hB b1) (hB b1) (hcon y hy a' h1 b b1 h b2) hab).1
    have allB : ∀ b' ∈ B, b' ≠ b → G.Adj y b' := fun b' h1 n => by
      by_contra h; exact n (contact hG hK hL cK cL hd (hA a1) (hA a1) (hB h1) (hB b1) (hcon y hy a a1 b' h1 a2 h) hab).2
    obtain ⟨a', a3, a4⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
    obtain ⟨b', b3, b4⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b
    refine ⟨a, a1, b, b1, a', a3, b', b3, hab, a4, b4, allA a' a3 a4, allB b' b3 b4, ?_, ?_⟩
    · ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hv => ?_, by rintro (rfl | rfl) <;> assumption⟩
      by_cases e : v = a
      · exact Or.inl e
      · exact Or.inr (hit_le hG hK cK (yK y hy) (hA hv) (hA a3) (allA v hv e) (allA a' a3 a4))
    · ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hv => ?_, by rintro (rfl | rfl) <;> assumption⟩
      by_cases e : v = b
      · exact Or.inl e
      · exact Or.inr (hit_le hG hL cL (yL y hy) (hB hv) (hB b3) (allB v hv e) (allB b' b3 b4))
  obtain ⟨y, hy, z, hz, n⟩ := Finset.one_lt_card.1 (by omega : 1 < Y.card)
  obtain ⟨a, a1, b, b1, a', a2, b', b2, c1, c2, c3, c4, c5, c6, c7⟩ := key y hy
  obtain ⟨d, d1, e, e1, d', d2, e', e2, f1, f2, f3, f4, f5, f6, f7⟩ := key z hz
  obtain ⟨rfl, rfl⟩ := contact hG hK hL cK cL hd (hA a1) (hA d1) (hB b1) (hB e1) c1 f1
  have ea : d' = a' := by rw [c6] at d2; simp only [Finset.mem_insert, Finset.mem_singleton] at d2; exact d2.resolve_left f2
  have eb : e' = b' := by rw [c7] at e2; simp only [Finset.mem_insert, Finset.mem_singleton] at e2; exact e2.resolve_left f3
  rw [ea] at f4; rw [eb] at f5
  rcases hG y a' z b' c4 f4.symm f5 c5.symm with h | h
  · exact n h
  · exact hd a' (hA a2) (h ▸ hB b2)

end ThreeExtraEnds
