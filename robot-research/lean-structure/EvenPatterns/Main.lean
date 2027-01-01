import EvenPatterns.Statement
import EvenPatterns.Tables
import ListedSigns.Main
import IntegralRank.Binary
import TwoPartitions.Main

/-!
# From complete lists to the hypotheses `OnePattern`, `Twenties` and `SixCandidates`

READ THIS.  `twiceFamily`: real even families are of the listed kind.  `copy`: if the right angles of a pattern are found in a family of the same size, the family is a copy of the pattern.
`Refuted L`: what the tables prove of the six lists: every graph is refuted, except one for 27 rays and five for 30 rays, and those are the patterns (`left27`, ...) or `lastOne`, which is excluded in
`TwoPartitions`.  Then `onePattern`, `fourAtThirty`, `twenties`, `sixCandidates`, `fivePatterns`, and with `NoFourfold` the theorems `equalAbs`, `realRelations`, `binaryRank`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used EvenFamily mem_used Label eighteen Joined IsPattern OnePattern NoFourfold)
open EvenBases.Dodecahedron (twenty face)
open ListedSigns (frameGraph Found AllRefuted found_refutes frame_le)
open PathSigns (digitGraph)
open IntegralRank (IsDodecahedral Twenties)

set_option linter.constructorNameAsVariable false

namespace EvenPatterns

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-! ### Real even families are of the listed kind -/

theorem twiceFamily (hx : RealRays x) (h : EvenFamily x T) (two : ∀ v ∈ used T, mult T v = 2) : TwiceFamily T.card T :=
  ⟨fun s hs => (h.base s hs).card_eq, rfl, two, fun a b p q ab pq ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨y, u, e⟩ := EvenBases.unit_of hx h
    have o : ∀ {v w}, (frameGraph T).Adj v w → (orthGraph y).Adj v w := fun k => e ▸ frame_le h k
    exact pq (u.sq a b p q ab (o h1) (o h2) (o h3) (o h4))⟩

/-- Three times the bases is twice the rays, and there are at least ten bases. -/
theorem sizes_of (hx : RealRays x) (h : EvenFamily x T) (two : ∀ v ∈ used T, mult T v = 2) : 3 * T.card = 2 * (used T).card ∧ 10 ≤ T.card := by
  obtain ⟨y, u, -⟩ := EvenBases.unit_of hx h
  have two' : ∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4 := fun v hv => Or.inl (two v hv)
  have none4 : ∀ v, v ∈ used T → mult T v ≠ 4 := fun v hv => by rw [two v hv]; norm_num
  refine ⟨?_, ?_⟩
  · have := EvenBases.three_mul u two'
    rwa [EvenBases.numFour, filter_eq_empty_iff.2 fun v hv => none4 v hv, card_empty, mul_zero, add_zero] at this
  · obtain ⟨t, ht⟩ := h.nonempty
    obtain ⟨v, hv⟩ : t.Nonempty := card_pos.1 (by rw [(h.base t ht).card_eq]; norm_num)
    have hv := mem_used.2 ⟨t, ht, hv⟩
    have := EvenBases.le_card u two' hv
    rw [EvenBases.outer_eq u two' v, two v hv] at this; omega

/-- The triples with these names. -/
def triples {L ι : Type} [DecidableEq L] [Fintype ι] (tri : ι → Fin 3 → L) : Finset (Finset L) := univ.image fun i => univ.image (tri i)

/-- **A pattern found in a family of the same size is the family.** -/
theorem copy {L ι : Type} [DecidableEq L] [Fintype ι] (tri : ι → Fin 3 → L) {f : L → V} (inj : Function.Injective f) (hx : RealRays x) (h : EvenFamily x T)
    (adj : ∀ i a b, a ≠ b → (frameGraph T).Adj (f (tri i a)) (f (tri i b))) (c : T.card = (triples tri).card) : T = (triples tri).image (Finset.image f) := by
  have sq := SevenAndThree.noSquare hx.1 hx.2
  refine (eq_of_subset_of_card_le (fun t ht => ?_) (by rw [c, card_image_of_injective _ (image_injective inj)])).symm
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
  obtain ⟨i, -, rfl⟩ := mem_image.1 hs
  have ti : Function.Injective fun a => f (tri i a) := fun a b e => by_contra fun k => (adj i a b k).1 e
  have cl : (orthGraph x).IsNClique 3 ((univ.image (tri i)).image f) := by
    rw [image_image]
    refine ⟨fun a ha b hb ab => ?_, (card_image_of_injective _ (f := f ∘ tri i) ti).trans (by rw [card_univ, Fintype.card_fin])⟩
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_coe.1 ha); obtain ⟨q, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact frame_le h (adj i p q fun e => ab (by rw [e]))
  have m : ∀ a, f (tri i a) ∈ (univ.image (tri i)).image f := fun a => mem_image_of_mem f (mem_image_of_mem _ (mem_univ a))
  obtain ⟨-, t, ht, a, b⟩ := adj i 0 1 (by decide)
  rw [SevenAndThree.same sq cl (h.base t ht) (ti.ne (by decide : (0 : Fin 3) ≠ 1)) (m 0) (m 1) a b]; exact ht

/-! ### The graphs that are left -/

/-- The numbering `g` carries all right angles of the triples `tri` to edges of the graph with these digits. -/
def Carries {L ι : Type} (tri : ι → Fin 3 → L) {n : ℕ} (g : L → Fin n) (len bits : ℕ) : Prop :=
  (∀ p q, g p = g q → p = q) ∧ ∀ i a b, a ≠ b → (digitGraph n len bits).Adj (g (tri i a)) (g (tri i b))

/-- The 18 triples of the pattern of 057zzam. -/
def tri18 : Fin 2 × Fin 9 → Fin 3 → Label := fun i => if i.1 = 0 then ![(i.2, 0), (i.2, 1), (i.2, 2)] else ![(i.2, 0), (i.2 + 2, 1), (i.2 + 6, 2)]

/-- The 20 triples of a candidate of 057zzas. -/
def tri20 (k : Fin 6) : Fin 2 × Fin 10 → Fin 3 → Fin 30 := fun i => TwoPartitions.six k i.1 i.2

/-- **What the tables prove of the six lists.** -/
structure Refuted (L : Six) : Prop where
  l15 : (∀ l ∈ L.l15, ∀ b ∈ l, b < 64 ^ 18) ∧ AllRefuted 15 18 L.l15
  l18 : (∀ l ∈ L.l18, ∀ b ∈ l, b < 64 ^ 26) ∧ AllRefuted 18 26 L.l18
  l21 : (∀ l ∈ L.l21, ∀ b ∈ l, b < 64 ^ 35) ∧ AllRefuted 21 35 L.l21
  l24 : (∀ l ∈ L.l24, ∀ b ∈ l, b < 64 ^ 46) ∧ AllRefuted 24 46 L.l24
  l27 : ∀ l ∈ L.l27, ∀ b ∈ l, (b < 64 ^ 59 ∧ ThreeSquares.NotEmbeddable (PathSigns.g6Of 27 59 b)) ∨ ∃ g : Label → Fin 27, Carries tri18 g (6 * 59) b
  l30 : ∀ l ∈ L.l30, ∀ b ∈ l, (b < 64 ^ 73 ∧ ThreeSquares.NotEmbeddable (PathSigns.g6Of 30 73 b)) ∨ (∃ n, ∃ g : Fin 30 → Fin 30, Carries (tri20 (TwoPartitions.pattern n)) g (6 * 73) b) ∨
    (∃ g : Fin 30 → Fin 30, Carries face g (6 * 73) b) ∨ ∃ g : Fin 30 → Fin 30, Carries TwoPartitions.lastOne g (6 * 73) b

/-- One found graph is refuted, or something else holds of it. -/
theorem found_or {n m : ℕ} (hn : n ≤ 62) {L : List (List ℕ)} {R : ℕ → Prop} (all : ∀ l ∈ L, ∀ b ∈ l, (b < 64 ^ m ∧ ThreeSquares.NotEmbeddable (PathSigns.g6Of n m b)) ∨ R b) (hx : RealRays x)
    (h : EvenFamily x T) (F : Found n m L (frameGraph T)) :
    ∃ b, R b ∧ ∃ f : Fin n → V, Function.Injective f ∧ ∀ i j, (digitGraph n (6 * m) b).Adj i j → (frameGraph T).Adj (f i) (f j) := by
  obtain ⟨l, hl, b, hb, f, inj, adj⟩ := F
  rcases all l hl b hb with ⟨s, no⟩ | r
  · refine absurd ⟨[b], List.mem_singleton_self _, b, List.mem_singleton_self _, f, inj, adj⟩ (found_refutes (L := [[b]]) hn (fun l hl b' hb' => ?_) (fun l hl b' hb' => ?_) hx (frame_le h))
    · obtain rfl := List.mem_singleton.1 hl; obtain rfl := List.mem_singleton.1 hb'; exact s
    · obtain rfl := List.mem_singleton.1 hl; obtain rfl := List.mem_singleton.1 hb'; exact no
  · exact ⟨b, r, f, inj, adj⟩

/-! ### The triples as sets -/

theorem eq18 : triples tri18 = eighteen := by
  have u : ∀ i, univ.image (tri18 (0, i)) = EvenBases.U i := by decide +kernel
  have w : ∀ i, univ.image (tri18 (1, i)) = EvenBases.W i := by decide +kernel
  ext t
  simp only [triples, eighteen, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, i⟩, rfl⟩
    rcases (by revert s; decide : s = 0 ∨ s = 1) with rfl | rfl
    · exact Or.inl ⟨i, (u i).symm⟩
    · exact Or.inr ⟨i, (w i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(0, i), u i⟩
    · exact ⟨(1, i), w i⟩

theorem eq20 (k : Fin 6) : triples (tri20 k) = TwoPartitions.all k := by
  ext t
  rw [TwoPartitions.mem_all]
  simp only [triples, tri20, mem_image, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨s, i, e⟩ => ⟨s, i, e.symm⟩, fun ⟨s, i, e⟩ => ⟨s, i, e.symm⟩⟩

theorem lists : ∀ n, TwoPartitions.Lists (TwoPartitions.pattern n)
  | 0 => TwoPartitions.lists2
  | 1 => TwoPartitions.lists4
  | 2 => TwoPartitions.lists5

theorem apart : ∀ n i j, ∃ a, ∀ b, TwoPartitions.six (TwoPartitions.pattern n) 0 i a ≠ TwoPartitions.six (TwoPartitions.pattern n) 1 j b := by decide +kernel

theorem part_disjoint (n : Fin 3) : Disjoint (TwoPartitions.part (TwoPartitions.pattern n) 0) (TwoPartitions.part (TwoPartitions.pattern n) 1) := disjoint_left.2 fun t h1 h2 => by
  obtain ⟨i, rfl⟩ := TwoPartitions.mem_part.1 h1
  obtain ⟨j, e⟩ := TwoPartitions.mem_part.1 h2
  obtain ⟨a, k⟩ := apart n i j
  obtain ⟨b, -, q⟩ := mem_image.1 (e ▸ mem_image_of_mem _ (mem_univ a)); exact k b q.symm

/-- Two bases of a partition with a common ray are equal. -/
theorem part_eq (n : Fin 3) (s : Fin 2) {i j : Fin 10} {v : Fin 30} (hi : v ∈ univ.image (TwoPartitions.six (TwoPartitions.pattern n) s i)) (hj : v ∈ univ.image (TwoPartitions.six (TwoPartitions.pattern n) s j)) : i = j := by
  obtain ⟨a, -, e⟩ := mem_image.1 hi; obtain ⟨b, -, e'⟩ := mem_image.1 hj
  exact ((lists n).inj s i j a b (e.trans e'.symm)).1

theorem part_card (n : Fin 3) (s : Fin 2) : (TwoPartitions.part (TwoPartitions.pattern n) s).card = 10 := by
  rw [TwoPartitions.part, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j e
  dsimp only at e
  have m : TwoPartitions.six (TwoPartitions.pattern n) s i 0 ∈ univ.image (TwoPartitions.six (TwoPartitions.pattern n) s i) := mem_image_of_mem _ (mem_univ _)
  exact part_eq n s m (e ▸ m)

theorem all_card (n : Fin 3) : (TwoPartitions.all (TwoPartitions.pattern n)).card = 20 := by
  rw [TwoPartitions.all, card_union_of_disjoint (part_disjoint n), part_card, part_card]

theorem part_mult (n : Fin 3) (s : Fin 2) (v : Fin 30) : mult (TwoPartitions.part (TwoPartitions.pattern n) s) v = 1 := by
  obtain ⟨i, a, e⟩ := (lists n).onto s v
  refine card_eq_one.2 ⟨univ.image (TwoPartitions.six (TwoPartitions.pattern n) s i), ?_⟩
  have m : v ∈ univ.image (TwoPartitions.six (TwoPartitions.pattern n) s i) := e ▸ mem_image_of_mem _ (mem_univ a)
  ext t
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨ht, hv⟩
    obtain ⟨j, rfl⟩ := TwoPartitions.mem_part.1 ht; rw [part_eq n s hv m]
  · rintro rfl; exact ⟨TwoPartitions.mem_part.2 ⟨i, rfl⟩, m⟩

-- no evaluation of the sets from here on
attribute [local irreducible] TwoPartitions.all TwoPartitions.part twenty eighteen triples

variable {L : Six}

/-- **`OnePattern` of `EvenBases`** (the search of 057zzam) from complete lists. -/
theorem onePattern (R : Refuted L) (c : Lists L) : OnePattern := by
  intro V _ x T hx h n two
  obtain ⟨e, ge⟩ := sizes_of hx h two
  have F := twiceFamily hx h two
  obtain k | k | k | k | k : T.card = 10 ∨ T.card = 12 ∨ T.card = 14 ∨ T.card = 16 ∨ T.card = 18 := by omega
  all_goals rw [k] at F
  · exact absurd (c.ten V T F) (found_refutes (by norm_num) R.l15.1 R.l15.2 hx (frame_le h))
  · exact absurd (c.twelve V T F) (found_refutes (by norm_num) R.l18.1 R.l18.2 hx (frame_le h))
  · exact absurd (c.fourteen V T F) (found_refutes (by norm_num) R.l21.1 R.l21.2 hx (frame_le h))
  · exact absurd (c.sixteen V T F) (found_refutes (by norm_num) R.l24.1 R.l24.2 hx (frame_le h))
  · obtain ⟨b, ⟨g, g1, g2⟩, f, inj, adj⟩ := found_or (by norm_num) R.l27 hx h (c.eighteen V T F)
    have i' : Function.Injective (f ∘ g) := inj.comp fun p q => g1 p q
    refine ⟨f ∘ g, i', ?_⟩
    rw [← eq18]
    exact copy tri18 i' hx h (fun i a b ab => adj _ _ (g2 i a b ab)) (by rw [k, eq18, EvenBases.card_eighteen])

/-- **057zzau, sections 2 to 4**, from complete lists: the four patterns on thirty rays. -/
theorem fourAtThirty (R : Refuted L) (c : Lists L) : FourAtThirty := by
  intro V _ x T hx h k two
  have F := twiceFamily hx h two
  rw [k] at F
  rcases c.twenty V T F with F | F
  · obtain ⟨b, r, f, inj, adj⟩ := found_or (by norm_num) R.l30 hx h F
    rcases r with ⟨n, g, g1, g2⟩ | ⟨g, g1, g2⟩ | ⟨g, g1, g2⟩
    · have i' : Function.Injective (f ∘ g) := inj.comp fun p q => g1 p q
      refine Or.inl ⟨n, f ∘ g, i', ?_⟩
      rw [← eq20]
      exact copy _ i' hx h (fun i a b ab => adj _ _ (g2 i a b ab)) (by rw [k, eq20, all_card])
    · have i' : Function.Injective (f ∘ g) := inj.comp fun p q => g1 p q
      have e : triples face = twenty := by unfold triples twenty; rfl
      refine Or.inr ⟨f ∘ g, i', ?_⟩
      rw [← e]
      exact copy _ i' hx h (fun i a b ab => adj _ _ (g2 i a b ab)) (by rw [k, e, EvenBases.Dodecahedron.card_twenty])
    · have i' : Function.Injective (f ∘ g) := inj.comp fun p q => g1 p q
      exact absurd (fun i a b ab => (frame_le h (adj _ _ (g2 i a b ab))).2) (TwoPartitions.lastExcluded (x ∘ f ∘ g) ⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ (i'.ne vw)⟩)
  · exact absurd F (found_refutes (by norm_num) R.l15.1 R.l15.2 hx (frame_le h))

/-! ### The hypotheses of the other libraries -/

theorem used_image {L : Type} [DecidableEq L] {A : Finset (Finset L)} {f : L → V} {v : V} (hv : v ∈ used (A.image (Finset.image f))) : ∃ p, f p = v := by
  obtain ⟨t, ht, k⟩ := mem_used.1 hv
  obtain ⟨s, -, rfl⟩ := mem_image.1 ht
  obtain ⟨p, -, e⟩ := mem_image.1 k; exact ⟨p, e⟩

theorem two_of_candidate {n : Fin 3} (h : IsCandidate T (TwoPartitions.pattern n)) : IntegralRank.TwoPartitions T := by
  obtain ⟨f, inj, rfl⟩ := h
  refine ⟨_, _, (disjoint_image (image_injective inj)).2 (part_disjoint n), by unfold TwoPartitions.all; exact image_union _ _, fun v hv => ?_⟩
  obtain ⟨p, rfl⟩ := used_image hv
  exact ⟨(IntegralRank.mult_image inj _ p).trans (part_mult n 0 p), (IntegralRank.mult_image inj _ p).trans (part_mult n 1 p)⟩

/-- **`Twenties` of `IntegralRank`** (the list of 057zzau) from complete lists. -/
theorem twenties (R : Refuted L) (c : Lists L) : Twenties := fun V _ x T hx h k _ two =>
  (fourAtThirty R c V x T hx h k two).imp (fun ⟨_, h⟩ => two_of_candidate h) id

/-- **057zzau, the theorem.** -/
theorem fivePatterns (R : Refuted L) (c : Lists L) (no4 : NoFourfold) : FivePatterns := fun V _ x T hx h n => by
  obtain ⟨m, ⟨-, -, p⟩ | ⟨a, -⟩⟩ := EvenBases.shape31 (onePattern R c) no4 hx n h
  · exact Or.inl p
  · exact Or.inr (fourAtThirty R c V x T hx h a m)

/-- **`EqualAbs` of `ModularRank`**: the coefficients of a real dependence through 31 rays have equal absolute values. -/
theorem equalAbs (R : Refuted L) (c : Lists L) (no4 : NoFourfold) : ModularRank.EqualAbs := IntegralRank.equalAbs (onePattern R c) no4 (twenties R c)
theorem realRelations (R : Refuted L) (c : Lists L) (no4 : NoFourfold) : IntegralRank.RealRelations := IntegralRank.realRelations (onePattern R c) no4 (twenties R c)
theorem binaryRank (R : Refuted L) (c : Lists L) (no4 : NoFourfold) : IntegralRank.BinaryRank := IntegralRank.binaryRank (onePattern R c) no4 (twenties R c)

end EvenPatterns
