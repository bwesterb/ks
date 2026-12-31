import OneLowPair.Local
import Turns.Statement

/-!
# The counts of section 1 (math-model 056ab)

* `stars`: pairs through two marked points; `losses`: `U ≥ G₉ + L`, the inequality needed from (2); `split`: `G₉` with one base taken out;
* `forest`: among two to four active ordinary rays at least two have a leaf;
* `Setting`: `q + H = 34 - n`, `H ≤ 3`, `M = ∑ (active extra neighbours)`, `M ≥ 1` if `q = 1`, `M ≥ 2` if `2 ≤ q ≤ 4`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate ActivePairs
open BowTies (IsRays)

namespace OneLowPair

variable {V : Type} [Fintype V] {x : V → E} {o u v s h z : V} {F t : Finset V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Pairs through marked points -/

lemma pair_same {α : Type} [DecidableEq α] {a s t : α} (hs : s ≠ a) (e : ({a, s} : Finset α) = {a, t}) : s = t := by
  have : s ∈ ({a, t} : Finset α) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this.resolve_left hs

lemma pair_cross {α : Type} [DecidableEq α] {a b s t : α} (n : a ≠ b) (e : ({a, s} : Finset α) = {b, t}) : s = b ∧ t = a := by
  have h1 : a ∈ ({b, t} : Finset α) := e ▸ by simp
  have h2 : b ∈ ({a, s} : Finset α) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  exact ⟨(h2.resolve_left n.symm).symm, (h1.resolve_left n).symm⟩

/-- **Pairs through two marked points** overlap at most in the pair of the two points. -/
lemma stars {α : Type} [DecidableEq α] (T : Finset (Finset α)) {a b : α} (n : a ≠ b) {A B : Finset α} (hA : ∀ t ∈ A, t ≠ a ∧ ({a, t} : Finset α) ∈ T)
    (hB : ∀ t ∈ B, t ≠ b ∧ ({b, t} : Finset α) ∈ T) :
    A.card + B.card + (T.filter fun P => a ∉ P ∧ b ∉ P).card ≤ T.card + if b ∈ A then 1 else 0 := by
  have cA : (A.image fun t => ({a, t} : Finset α)).card = A.card :=
    Finset.card_image_of_injOn fun s hs t _ e => pair_same (hA s hs).1 e
  have cB : (B.image fun t => ({b, t} : Finset α)).card = B.card :=
    Finset.card_image_of_injOn fun s hs t _ e => pair_same (hB s hs).1 e
  have hi := Finset.card_union_add_card_inter (A.image fun t => ({a, t} : Finset α)) (B.image fun t => ({b, t} : Finset α))
  have ci : ((A.image fun t => ({a, t} : Finset α)) ∩ (B.image fun t => ({b, t} : Finset α))).card ≤ if b ∈ A then 1 else 0 := by
    have key : ∀ P ∈ (A.image fun t => ({a, t} : Finset α)) ∩ (B.image fun t => ({b, t} : Finset α)), P = {a, b} ∧ b ∈ A := by
      intro P hP
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hP
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h2
      obtain ⟨rfl, rfl⟩ := pair_cross n e.symm
      exact ⟨rfl, hs⟩
    split_ifs with hb
    · exact Finset.card_le_one.2 fun P hP Q hQ => (key P hP).1.trans (key Q hQ).1.symm
    · exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP => hb (key P hP).2)).le
  have d : Disjoint ((A.image fun t => ({a, t} : Finset α)) ∪ (B.image fun t => ({b, t} : Finset α))) (T.filter fun P => a ∉ P ∧ b ∉ P) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 h2
    rcases Finset.mem_union.1 h1 with h | h
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h; exact h3 (by simp)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h; exact h4 (by simp)
  have sub : (A.image fun t => ({a, t} : Finset α)) ∪ (B.image fun t => ({b, t} : Finset α)) ∪ (T.filter fun P => a ∉ P ∧ b ∉ P) ⊆ T := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) (Finset.filter_subset _ _)
    · intro P hP; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hP; exact (hA t ht).2
    · intro P hP; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hP; exact (hB t ht).2
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d] at this
  omega

/-! ### `U ≥ G₉ + L` -/

/-- The pairs of bases in `R` without a common ray and without a right angle; their number is `Turns.untouched x R`. -/
noncomputable def geo (x : V → E) (R : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (R.powersetCard 2).filter fun P => ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0

lemma geo_card (R : Finset (Finset V)) : (geo x R).card = Turns.untouched x R := by
  unfold geo Turns.untouched; congr

lemma pair_geo (hx : IsRays x) {R : Finset (Finset V)} {A B : Finset V} (n : A ≠ B) :
    ({A, B} : Finset (Finset V)) ∈ geo x R ↔ A ∈ R ∧ B ∈ R ∧ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬(G).Adj a b := by
  unfold geo
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    obtain ⟨h3, h4⟩ := h2 A (by simp) B (by simp) n
    exact ⟨h1 (by simp), h1 (by simp), h3, fun a ha b hb e => h4 a ha b hb e.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by simp [Finset.insert_subset_iff, h1, h2], Finset.card_pair n⟩, fun X hX Y hY ne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    exacts [absurd rfl ne, ⟨h3, fun a ha b hb e => h4 a ha b hb ((adj_iff hx).2 e)⟩,
      ⟨h3.symm, fun a ha b hb e => h4 b hb a ha ((adj_iff hx).2 e).symm⟩, absurd rfl ne]

lemma exists_pair_of {R : Finset (Finset V)} {P : Finset (Finset V)} (hP : P ∈ geo x R) : ∃ A B, A ≠ B ∧ P = {A, B} :=
  Finset.card_eq_two.1 (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hP).1).2

/-- **`U ≥ G₉ + L`.**  The text has equality; only this inequality is used. -/
theorem losses (hx : IsRays x) (o : V) :
    (geo x (off x o)).card + ∑ F ∈ pairs x o (off x o), (loss x o F).card ≤ (gaps x o).card := by
  have c : ∀ F ∈ pairs x o (off x o), ((loss x o F).image fun t => ({F, t} : Finset (Finset V))).card = (loss x o F).card := fun F hF =>
    Finset.card_image_of_injOn fun s hs t _ e => pair_same (gap_loss hx hF hs).2.1.symm e
  rw [← Finset.sum_congr rfl c, ← Finset.card_biUnion]
  · rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset (fun P hP => ?_) (Finset.biUnion_subset.2 fun F hF P hP => ?_))
      · obtain ⟨A, B, n, rfl⟩ := exists_pair_of hP
        obtain ⟨h1, h2, h3, h4⟩ := (pair_geo hx n).1 hP
        exact (gap_iff hx h1 h2 n).2 ⟨h3, fun a ha b hb _ _ => h4 a ha b hb⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hP
        exact (gap_loss hx hF ht).2.2.1
    · rw [Finset.disjoint_left]
      intro P h1 h2
      obtain ⟨F, hF, h2⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨-, h3, h4⟩ := (pair_geo hx (gap_loss hx hF ht).2.1).1 h1 |>.2
      obtain ⟨-, h, hh, -, z, zt, e⟩ := mem_loss.1 ht
      exact h4 h hh z zt e.1
  · intro F hF F' hF' n
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨t', ht', e⟩ := Finset.mem_image.1 h2
    obtain ⟨rfl, -⟩ := pair_cross n e.symm
    exact (gap_loss hx hF ht).2.2.2.1 hF'

/-- **One base taken out of `G₉`.** -/
theorem split (hx : IsRays x) {A : Finset V} (hA : A ∈ pairs x o (off x o)) :
    (geo x ((off x o).erase A)).card + (away x A).card ≤ (geo x (off x o)).card := by
  have c : ((away x A).image fun t => ({A, t} : Finset (Finset V))).card = (away x A).card :=
    Finset.card_image_of_injOn fun s hs t _ e => pair_same (gap_away hx hA hs).2.1.symm e
  rw [← c, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset (fun P hP => ?_) fun P hP => ?_)
    · obtain ⟨X, Y, n, rfl⟩ := exists_pair_of hP
      obtain ⟨h1, h2, h3⟩ := (pair_geo hx n).1 hP
      exact (pair_geo hx n).2 ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨h1, h2, -⟩ := gap_away hx hA ht
      exact (pair_geo hx h2).2 ⟨((mem_pairs hx).1 hA).1, h1, (mem_away.1 ht).2⟩
  · rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h2
    exact (Finset.mem_erase.1 (((pair_geo hx (gap_away hx hA ht).2.1).1 h1).1)).1 rfl

/-! ### Forests -/

/-- **At least two leaves.**  `Q` has two to four vertices of a graph without squares; a vertex is *inner* if it has two neighbours in `Q` that are
not joined to each other.  At least two vertices of `Q` are not inner. -/
theorem forest {H : SimpleGraph V} (sq : TwoThreefold.NoSquare H) {Q : Finset V} (h2 : 2 ≤ Q.card) (h4 : Q.card ≤ 4) :
    2 ≤ (Q.filter fun s => ¬∃ a ∈ Q, ∃ b ∈ Q, H.Adj s a ∧ H.Adj s b ∧ a ≠ b ∧ ¬H.Adj a b).card := by
  by_contra hc
  set I : V → Prop := fun s => ∃ a ∈ Q, ∃ b ∈ Q, H.Adj s a ∧ H.Adj s b ∧ a ≠ b ∧ ¬H.Adj a b with hI
  have le1 : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → I a ∨ I b := by
    intro a ha b hb n
    by_contra h
    push Not at h
    exact hc (Finset.one_lt_card.2 ⟨a, Finset.mem_filter.2 ⟨ha, h.1⟩, b, Finset.mem_filter.2 ⟨hb, h.2⟩, n⟩)
  have five : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q, ∀ e ∈ Q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → e = a ∨ e = b ∨ e = c ∨ e = d := by
    intro a ha b hb c hc d hd e he ab ac ad bc bd cd
    by_contra h
    push Not at h
    obtain ⟨h1, h2, h3, h5⟩ := h
    have : ({a, b, c, d, e} : Finset V) ⊆ Q := by simp [Finset.insert_subset_iff, *]
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [ab, ac, ad, h1.symm]), Finset.card_insert_of_notMem (by simp [bc, bd, h2.symm]),
      Finset.card_insert_of_notMem (by simp [cd, h3.symm]), Finset.card_pair h5.symm] at this
    omega
  -- an inner vertex `s` with neighbours `a`, `b`, and `a` inner too
  have main : ∀ s ∈ Q, ∀ a ∈ Q, ∀ b ∈ Q, H.Adj s a → H.Adj s b → a ≠ b → ¬H.Adj a b → I a → False := by
    intro s hs a ha b hb sa sb ab nab Ia
    obtain ⟨c, hc', d, hd, ac, ad, cd, ncd⟩ := Ia
    obtain ⟨t, ht, hat, ts⟩ : ∃ t ∈ Q, H.Adj a t ∧ t ≠ s := by
      by_cases e : c = s
      · exact ⟨d, hd, ad, fun e' => cd (e.trans e'.symm)⟩
      · exact ⟨c, hc', ac, e⟩
    have tb : t ≠ b := by rintro rfl; exact nab hat
    have nst : H.Adj a s := sa.symm
    have q : ∀ e ∈ Q, e = s ∨ e = a ∨ e = b ∨ e = t := fun e he => five s hs a ha b hb t ht e he sa.ne sb.ne ts.symm ab hat.ne tb.symm
    have nbt : ¬H.Adj b t := fun k => sq s a t b ts.symm ab sa hat k.symm sb.symm
    rcases le1 b hb t ht tb.symm with ⟨c, hc, d, hd, bc, bd, cd, ncd⟩ | ⟨c, hc, d, hd, bc, bd, cd, ncd⟩
    · have : ∀ e ∈ Q, H.Adj b e → e = s := fun e he k => by
        rcases q e he with rfl | rfl | rfl | rfl
        exacts [rfl, absurd k.symm nab, absurd rfl k.ne, absurd k nbt]
      exact cd ((this c hc bc).trans (this d hd bd).symm)
    · have : ∀ e ∈ Q, H.Adj t e → e = s ∨ e = a := fun e he k => by
        rcases q e he with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, absurd k.symm nbt, absurd rfl k.ne]
      rcases this c hc bc with rfl | rfl <;> rcases this d hd bd with rfl | rfl
      exacts [cd rfl, ncd sa, ncd sa.symm, cd rfl]
  obtain ⟨p, hp, p', hp', n⟩ := Finset.one_lt_card.1 h2
  obtain ⟨s, hs, a, ha, b, hb, sa, sb, ab, nab⟩ : ∃ s ∈ Q, I s := by
    rcases le1 p hp p' hp' n with h | h
    exacts [⟨p, hp, h⟩, ⟨p', hp', h⟩]
  rcases le1 a ha b hb ab with h | h
  · exact main s hs a ha b hb sa sb ab nab h
  · exact main s hs b hb a ha sb sa ab.symm (fun k => nab k.symm) h

/-! ### The situation of the text -/

lemma mem_active2 : s ∈ active2 x o ↔ Act G o s ∧ mul G s = 2 := by simp [active2]

namespace Setting
variable (S : Setting x o)
include S

lemma ks : IsKS x := S.around.ks
lemma hx : IsRays x := rays_of S.around.ks

lemma nine : (off x o).card = 9 := by have := off_card (x := x) o; have := S.twelve; have := S.three; omega

lemma private_of (n : v ≠ o) (h2 : mul G v ≠ 2) : mul G v = 1 := by
  have := S.around.covered v; have := S.around.others v n; omega

/-- Two bases that miss `o` meet in an active ordinary ray. -/
lemma crossing {A B : Finset V} (hA : A ∈ off x o) (hB : B ∈ off x o) (n : A ≠ B) (wA : v ∈ A) (wB : v ∈ B) : v ∈ active2 x o := by
  have vo := ne_of_off hA wA
  have m := S.around.others v vo
  obtain ⟨a1, a2⟩ := mem_off.1 hA
  obtain ⟨b1, b2⟩ := mem_off.1 hB
  have two : mul G v = 2 := by
    refine le_antisymm m ?_
    rw [← Finset.card_pair n]
    exact Finset.card_le_card (Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨a1, wA⟩, Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨b1, wB⟩)⟩)
  refine mem_active2.2 ⟨⟨vo, fun a => ?_⟩, two⟩
  obtain ⟨t, ht, ot, vt⟩ := S.mates v a two
  have sub : ({t, A, B} : Finset (Finset V)) ⊆ (bases G).filter fun t => v ∈ t := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [Finset.mem_filter.2 ⟨ht, vt⟩, Finset.mem_filter.2 ⟨a1, wA⟩, Finset.mem_filter.2 ⟨b1, wB⟩]
  have := Finset.card_le_card sub
  rw [Finset.card_eq_three.2 ⟨t, A, B, fun e => a2 (e ▸ ot), fun e => b2 (e ▸ ot), n, rfl⟩] at this
  have : mul G v = ((bases G).filter fun t => v ∈ t).card := rfl
  omega

/-- The two bases of an active ordinary ray. -/
lemma two_bases (hs : s ∈ active2 x o) : ∃ A B, A ≠ B ∧ A ∈ off x o ∧ B ∈ off x o ∧ s ∈ A ∧ s ∈ B ∧ ∀ t ∈ bases G, s ∈ t → t = A ∨ t = B := by
  obtain ⟨a, m⟩ := mem_active2.1 hs
  obtain ⟨A, B, n, e⟩ := Finset.card_eq_two.1 (show ((bases G).filter fun t => s ∈ t).card = 2 from m)
  have h : ∀ t, t ∈ bases G ∧ s ∈ t ↔ t = A ∨ t = B := fun t => by rw [← Finset.mem_filter (p := fun t => s ∈ t), e]; simp
  obtain ⟨a1, a2⟩ := (h A).2 (Or.inl rfl)
  obtain ⟨b1, b2⟩ := (h B).2 (Or.inr rfl)
  exact ⟨A, B, n, act_off a a1 a2, act_off a b1 b2, a2, b2, fun t h1 h2 => (h t).1 ⟨h1, h2⟩⟩

/-- `q + H = w`. -/
lemma q_eq : (active2 x o).card + (twofoldMates x o).card = (twofold x).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext v
    simp only [Finset.mem_union, mem_active2, twofoldMates, twofold, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro m
      have vo : v ≠ o := by rintro rfl; have := S.three; omega
      by_cases a : (G).Adj o v
      exacts [Or.inr ⟨⟨a, S.mates v a m⟩, m⟩, Or.inl ⟨⟨vo, a⟩, m⟩]
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact (mem_active2.1 h1).1.2 (Finset.mem_filter.1 h2).2.1.1

/-- `q + H + n = 34`. -/
lemma order_q : (active2 x o).card + (twofoldMates x o).card + Fintype.card V = 34 := by
  rw [S.q_eq]; exact order_eq S.around S.twelve S.three

/-- **`H ≤ 3`**; and if `H = 3`, every base at `o` contains an ordinary mate. -/
lemma mates_three : (twofoldMates x o).card ≤ 3 ∧
    ((twofoldMates x o).card = 3 → ∀ t ∈ bases G, o ∈ t → ∃ h ∈ t, h ∈ twofoldMates x o) := by
  have key : ∀ h ∈ twofoldMates x o, ∃ t, t ∈ (bases G).filter (fun t => o ∈ t) ∧ h ∈ t := fun h hh => by
    obtain ⟨-, ⟨-, t, h1, h2, h3⟩, -⟩ := Finset.mem_filter.1 hh
    exact ⟨t, Finset.mem_filter.2 ⟨h1, h2⟩, h3⟩
  choose! f f1 f2 using key
  have inj : Set.InjOn f (twofoldMates x o) := fun h hh h' hh' e => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (f1 h hh)
    exact S.single _ h1 h2 h (f2 h hh) h' (e ▸ f2 h' hh') (Finset.mem_filter.1 hh).2.2 (Finset.mem_filter.1 hh').2.2
  have c : ((bases G).filter fun t => o ∈ t).card = 3 := S.three
  have im : (twofoldMates x o).image f ⊆ (bases G).filter fun t => o ∈ t := Finset.image_subset_iff.2 f1
  have ci := Finset.card_image_of_injOn inj
  refine ⟨by rw [← ci, ← c]; exact Finset.card_le_card im, fun h3 t ht ot => ?_⟩
  have := Finset.eq_of_subset_of_card_le im (by rw [c, ci, h3])
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 (this ▸ Finset.mem_filter.2 ⟨ht, ot⟩ : t ∈ (twofoldMates x o).image f)
  exact ⟨h, f2 h hh, hh⟩

/-- `M` is the sum of the numbers of active extra neighbours of the active ordinary rays. -/
lemma M_eq : (doubled x o).card = ∑ s ∈ active2 x o, (activeExtra x o s).card := by
  have : doubled x o = (active2 x o).biUnion fun s => (activeExtra x o s).image fun u => (u, s) := by
    ext ⟨u, s⟩
    simp only [doubled, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, mem_active2, activeExtra, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨s, ⟨h2, h4⟩, u, ⟨h1, h3⟩, rfl, rfl⟩
    · rintro ⟨s, ⟨h2, h4⟩, u, ⟨h1, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  rw [this, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun s _ => Finset.card_image_of_injective _ fun a b e => (Prod.ext_iff.1 e).1
  · intro s _ s' _ n
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨_, -, e⟩ := Finset.mem_image.1 h2
    exact n (Prod.ext_iff.1 e).2.symm

/-- An active ordinary ray without two other active ordinary rays, one in each of its bases, has an active extra neighbour. -/
lemma leaf' (hs : s ∈ active2 x o) (hn : ¬∃ a ∈ active2 x o, ∃ b ∈ active2 x o, (G).Adj s a ∧ (G).Adj s b ∧ a ≠ b ∧ ¬(G).Adj a b) :
    1 ≤ (activeExtra x o s).card := by
  obtain ⟨A, B, n, hA, hB, sA, sB, all⟩ := S.two_bases hs
  obtain ⟨as, s2⟩ := mem_active2.1 hs
  have a1 := (mem_off.1 hA).1
  have b1 := (mem_off.1 hB).1
  have go : ∀ {X}, X ∈ bases G → s ∈ X → (¬∃ u ∈ X, u ≠ s ∧ u ∈ active2 x o) → 1 ≤ (activeExtra x o s).card := fun hX sX h =>
    Finset.card_pos.2 (leaf S.ks S.nine.le as s2 hX sX fun u hu us au => S.private_of au.1 fun m => h ⟨u, hu, us, mem_active2.2 ⟨au, m⟩⟩)
  by_cases h1 : ∃ u ∈ A, u ≠ s ∧ u ∈ active2 x o
  · by_cases h2 : ∃ u ∈ B, u ≠ s ∧ u ∈ active2 x o
    · obtain ⟨a, aA, as', ha⟩ := h1
      obtain ⟨b, bB, bs, hb⟩ := h2
      have ab : a ≠ b := by rintro rfl; exact n (base_eq (sq S.hx) a1 b1 as' aA sA bB sB)
      refine absurd ⟨a, ha, b, hb, adj_in a1 sA aA as'.symm, adj_in b1 sB bB bs.symm, ab, fun k => ?_⟩ hn
      have T := triangle (adj_in a1 sA aA as'.symm) (adj_in b1 sB bB bs.symm) k
      rcases all _ T (by simp) with e | e
      · have bA : b ∈ A := e ▸ by simp
        exact n (base_eq (sq S.hx) a1 b1 bs bA sA bB sB)
      · have aB : a ∈ B := e ▸ by simp
        exact n (base_eq (sq S.hx) a1 b1 as' aA sA aB sB)
    · exact go b1 sB h2
  · exact go a1 sA h1

/-- For `q ≤ 2` every active ordinary ray has an active extra neighbour. -/
lemma extra_two (h2 : (active2 x o).card ≤ 2) (hs : s ∈ active2 x o) : 1 ≤ (activeExtra x o s).card := by
  refine S.leaf' hs ?_
  rintro ⟨a, ha, b, hb, sa, sb, ab, -⟩
  have : ({s, a, b} : Finset V) ⊆ active2 x o := by simp [Finset.insert_subset_iff, *]
  have := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨s, a, b, sa.ne, sb.ne, ab, rfl⟩] at this
  omega

/-- **`M ≥ 1` for `q = 1` and `M ≥ 2` for `2 ≤ q ≤ 4`**. -/
lemma M_ge (h1 : 1 ≤ (active2 x o).card) (h4 : (active2 x o).card ≤ 4) :
    1 ≤ (doubled x o).card ∧ (2 ≤ (active2 x o).card → 2 ≤ (doubled x o).card) := by
  rw [S.M_eq]
  constructor
  · by_cases h : (active2 x o).card = 1
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h
      have := S.extra_two (by omega) (s := s) (by rw [hs]; simp)
      rw [hs, Finset.sum_singleton]; exact this
    · have f := forest (sq S.hx) (by omega) h4
      refine le_trans (show 1 ≤ 2 by norm_num) (f.trans ?_)
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun s hs => ?_
      split_ifs with k
      exacts [Nat.zero_le _, S.leaf' hs k]
  · intro h
    refine (forest (sq S.hx) h h4).trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun s hs => ?_
    split_ifs with k
    exacts [Nat.zero_le _, S.leaf' hs k]

end Setting

end OneLowPair
