import TwoColumns.Columns
import TwoColumns.Metric
import TwoColumns.Strings

/-!
# One side of a cut (057zzbi, sections 1 and 2)

READ THIS.  `Loc x S U`: `U` is the boundary of bases inside `S`.  `kinds`: among at most eighteen rays `S` the boundaries of three or four rays are geometric, or `S` is the rigid eighteen rays, or `S` contains the prism and its
ten bases are all bases in `S`.  Then the lists of these boundaries in the last two cases.
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open SevenAndThree (RealRays NoSquare noSquare third same)
open EvenBases (mult used mem_used)
open ParityBlocks

namespace TwoColumns

variable {V : Type} {x : V → E} {S : Finset V}

/-- **Local**: the boundary of a list of bases inside `S`. -/
def Loc (x : V → E) (S U : Finset V) : Prop := ∃ T, Bases x T ∧ (∀ t ∈ T, t ⊆ S) ∧ boundary T = U

theorem boundary_symm (T T' : Finset (Finset V)) : boundary (symmDiff T T') = symmDiff (boundary T) (boundary T') := by
  ext v
  have e : (symmDiff T T').filter (v ∈ ·) = symmDiff (T.filter (v ∈ ·)) (T'.filter (v ∈ ·)) := by ext t; simp only [mem_filter, mem_symmDiff]; tauto
  have c := symm_card (T.filter (v ∈ ·)) (T'.filter (v ∈ ·))
  rw [← e] at c
  rw [mem_symmDiff, mem_boundary, mem_boundary, mem_boundary]
  have c : mult (symmDiff T T') v + 2 * _ = mult T v + mult T' v := c
  simp only [Nat.odd_iff]; omega

theorem Loc.symm {U U' : Finset V} (h : Loc x S U) (h' : Loc x S U') : Loc x S (symmDiff U U') := by
  obtain ⟨T, a, b, rfl⟩ := h; obtain ⟨T', a', b', rfl⟩ := h'
  have m : ∀ t ∈ symmDiff T T', t ∈ T ∨ t ∈ T' := fun t ht => (mem_symmDiff.1 ht).imp And.left And.left
  exact ⟨_, fun t ht => (m t ht).elim (a t) (a' t), fun t ht => (m t ht).elim (b t) (b' t), boundary_symm T T'⟩

theorem Loc.base {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) (s : t ⊆ S) : Loc x S t := by
  refine ⟨{t}, fun u hu => by rwa [mem_singleton.1 hu], fun u hu => by rwa [mem_singleton.1 hu], ?_⟩
  ext v; rw [mem_boundary, mult]
  by_cases k : v ∈ t <;> simp [filter_singleton, k]

/-- The symmetric difference of two bases of `S` with one common ray. -/
def Geo4 (x : V → E) (S U : Finset V) : Prop := ∃ C D, (orthGraph x).IsNClique 3 C ∧ (orthGraph x).IsNClique 3 D ∧ C ⊆ S ∧ D ⊆ S ∧ (C ∩ D).card = 1 ∧ U = symmDiff C D

/-- All boundaries of three or four rays are geometric. -/
def Plain (x : V → E) (S : Finset V) : Prop := ∀ U, Loc x S U → U.card = 3 ∨ U.card = 4 → Geometric x S U

/-- **The rigid side.** -/
structure Rigid (x : V → E) (S : Finset V) (f : Fin 18 → V) : Prop where
  inj : Function.Injective f
  placed : Placed eleven fun i => x (f i)
  img : S = univ.image f

/-- **A side with the prism**, and no basis in `S` outside it. -/
structure Prism (x : V → E) (S : Finset V) (f : Fin 17 → V) : Prop where
  inj : Function.Injective f
  placed : Placed ten fun i => x (f i)
  img : univ.image f ⊆ S
  all : ∀ t ⊆ S, (orthGraph x).IsNClique 3 t → t ⊆ univ.image f

/-- The three terminals, and the four rays of the prism. -/
noncomputable def ends (f : Fin 18 → V) : Finset V := ends3.image f
noncomputable def quad (f : Fin 17 → V) : Finset V := ({0, 1, 2, 3} : Finset (Fin 17)).image f

theorem no_common (sq : NoSquare (orthGraph x)) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {y a b : V} (hy : y ∈ t) (ha : a ∈ t) (hb : b ∈ t) (ya : y ≠ a) (yb : y ≠ b) {z : V} (ab : a ≠ b)
    (za : (orthGraph x).Adj a z) (zb : (orthGraph x).Adj b z) : z = y := sq a b z y ab za zb (ht.isClique ha hy ya.symm) (ht.isClique hb hy yb.symm)

theorem kinds (L : PairLists) (M : PrismLists) (hx : RealRays x) (n : S.card ≤ 18) : Plain x S ∨ (∃ f, Rigid x S f) ∨ ∃ f, Prism x S f := by
  by_contra no
  rw [not_or, not_or] at no
  obtain ⟨n1, n2, n3⟩ := no
  rw [Plain] at n1; push Not at n1
  obtain ⟨U, ⟨T, hT, tS, rfl⟩, c34, ng⟩ := n1
  obtain ⟨T₀, sub, ⟨b', b1, b2, h0⟩, min⟩ := least (p := fun T => ∃ b, 3 ≤ b ∧ b ≤ 4 ∧ Exceptional x S b T) ⟨_, by omega, by omega, (⟨hT, tS, rfl, ng⟩ : Exceptional x S (boundary T).card T)⟩
  have uS := used_inside h0.inside
  have cu := card_le_card uS
  have small : ∀ T' ⊆ T₀, (boundary T').card ≠ 1 ∧ (boundary T').card ≠ 2 := fun T' s =>
    noPair24 L V x T' hx (h0.base.sub s) ((card_le_card (used_inside fun t ht => h0.inside t (s ht))).trans (by omega))
  have sep := separated hx (by omega) h0 small fun T' s l c c3 cb k => min T' (s.trans sub) l ⟨c, c3, by omega, k⟩
  obtain ⟨-, r4, e⟩ := quad_rows hx h0.base sep (by omega)
  have sz := h0.size
  have ne : (boundary T₀).Nonempty := card_pos.1 (by omega)
  rcases (by omega : b' = 3 ∨ b' = 4) with rfl | rfl
  · obtain ⟨f, c, s, -, p⟩ := (threeAt18 L M).2.1 V x S T₀ hx n h0
    exact n2 ⟨f, c.1, p, s⟩
  have n17 : (used T₀).card ≤ 17 := by
    have := e ne
    rcases r4 sz with F | F | F <;> have := F.card <;> omega
  have h1 : Exceptional x (used T₀) 4 T₀ := by
    refine ⟨h0.base, fun t ht v hv => mem_used.2 ⟨t, ht, hv⟩, sz, fun g => h0.not ?_⟩
    rcases g with ⟨g, s⟩ | ⟨C, D, hC, hD, s, s', r⟩
    exacts [Or.inl ⟨g, s.trans uS⟩, Or.inr ⟨C, D, hC, hD, s.trans uS, s'.trans uS, r⟩]
  obtain ⟨f, c, s, -, p⟩ := (fourAt17 L M).1 V x _ T₀ hx n17 h1
  have iS : univ.image f ⊆ S := s ▸ uS
  refine n3 ⟨f, c.1, p, iS, fun t ht k => ?_⟩
  by_contra out
  obtain ⟨y, yt, yi⟩ := not_subset.1 out
  have ci : (univ.image f).card = 17 := by rw [card_image_of_injective _ c.1, card_univ, Fintype.card_fin]
  have Se : S = insert y (univ.image f) := (eq_of_subset_of_card_le (insert_subset (ht yt) iS) (by rw [card_insert_of_notMem yi, ci]; exact n)).symm
  obtain ⟨a, b, ab, ay, b_y, te⟩ := split3 k.card_eq yt
  have inS : ∀ z ∈ t, z ≠ y → ∃ i, f i = z := fun z hz zy => by
    have := ht hz; rw [Se, mem_insert] at this; simpa using this.resolve_left zy
  have at' : a ∈ t := by rw [te]; simp
  have bt : b ∈ t := by rw [te]; simp
  obtain ⟨i, rfl⟩ := inS a at' ay; obtain ⟨j, rfl⟩ := inS b bt b_y
  have sq := noSquare hx.1 hx.2
  have ij : i ≠ j := fun e => ab (by rw [e])
  have adj := k.isClique at' bt ab
  have old : ∀ i j, near ten i j = true → (orthGraph x).Adj (f i) (f j) := fun i j n => ⟨fun e => near_ne n (c.1 e), p.orth i j n⟩
  have third' : near ten i j = false := by
    by_contra n
    rw [Bool.not_eq_false] at n
    have thr : ∀ i j : Fin 17, near ten i j = true → ∃ k, near ten i k = true ∧ near ten j k = true := by decide +kernel
    obtain ⟨l, h1, h2⟩ := thr i j n
    exact yi (no_common sq k yt at' bt ay.symm b_y.symm ab (old _ _ h1) (old _ _ h2) ▸ mem_image_of_mem f (mem_univ l))
  have z03 : i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 := (((placed_iff p i j).1 ⟨ij, adj.2⟩).resolve_left (by simp [third'])).2
  have y0 : ⟪x (f 0), x y⟫_ℝ = 0 ∧ ⟪x (f 3), x y⟫_ℝ = 0 := by
    have h1 := (k.isClique at' yt ay).2; have h2 := (k.isClique bt yt b_y).2
    rcases z03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
  have f03 : ⟪x (f 0), x (f 3)⟫_ℝ = 0 := by
    rcases z03 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [adj.2, adj.symm.2]
  let g : Fin 18 → V := Fin.lastCases y f
  have gc : ∀ i : Fin 17, g i.castSucc = f i := fun i => Fin.lastCases_castSucc ..
  have gl : g (Fin.last 17) = y := Fin.lastCases_last ..
  have fy : ∀ i, f i ≠ y := fun i k => yi (k ▸ mem_image_of_mem f (mem_univ i))
  have gi : Function.Injective g := fun i j e => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;> rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · rw [gc, gc] at e; rw [c.1 e]
    · rw [gc, gl] at e; exact absurd e (fy i)
    · rw [gc, gl] at e; exact absurd e.symm (fy j)
    · rfl
  refine n2 ⟨g, gi, ⟨⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ (gi.ne vw)⟩, fun v w n => ?_⟩, ?_⟩
  · have last : ∀ i : Fin 17, near eleven i.castSucc (Fin.last 17) = true → i = 0 ∨ i = 3 := by decide +kernel
    show ⟪x (g v), x (g w)⟫_ℝ = 0
    have L' : ∀ i : Fin 17, near eleven i.castSucc (Fin.last 17) = true → ⟪x (f i), x y⟫_ℝ = 0 := fun i n => by
      rcases last i n with rfl | rfl
      exacts [y0.1, y0.2]
    rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl <;> rcases Fin.eq_castSucc_or_eq_last w with ⟨j, rfl⟩ | rfl
    · rw [gc, gc]
      rcases (near_old i j).1 n with n | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [p.orth _ _ n, f03, by rw [real_inner_comm]; exact f03]
    · rw [gc, gl]; exact L' i n
    · rw [gc, gl, real_inner_comm]; exact L' j (by rw [near_symm]; exact n)
    · exact absurd rfl (near_ne n)
  · rw [Se]; ext v; simp only [mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨_, gl⟩, ⟨_, gc i⟩]
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      exacts [Or.inr ⟨i, (gc i).symm⟩, Or.inl gl]

/-! ### Copies -/

section
variable {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V}

theorem pull (inj : Function.Injective f) {t : Finset V} (s : t ⊆ univ.image f) (ht : (orthGraph x).IsNClique 3 t) : ∃ r : Finset (Fin n), t = r.image f ∧ (orthGraph fun i => x (f i)).IsNClique 3 r := by
  have e : (univ.filter fun i => f i ∈ t).image f = t := by
    ext v; simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hv => by obtain ⟨i, -, rfl⟩ := mem_image.1 (s hv); exact ⟨i, hv, rfl⟩⟩
  refine ⟨_, e.symm, fun i hi j hj ij => ?_, by rw [← card_image_of_injective _ inj, e]; exact ht.card_eq⟩
  rw [mem_coe, mem_filter] at hi hj
  exact ⟨ij, (ht.isClique hi.2 hj.2 (inj.ne ij)).2⟩

theorem push (inj : Function.Injective f) {r : Finset (Fin n)} (hr : (orthGraph fun i => x (f i)).IsNClique 3 r) : (orthGraph x).IsNClique 3 (r.image f) := by
  refine ⟨fun a ha b hb ab => ?_, by rw [card_image_of_injective _ inj]; exact hr.card_eq⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 ha); obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  exact ⟨ab, (hr.isClique hi hj fun e => ab (by rw [e])).2⟩

theorem loc_pull (inj : Function.Injective f) (all : ∀ t ⊆ S, (orthGraph x).IsNClique 3 t → ∃ r ∈ fam l, t = r.image f) {U : Finset V} (h : Loc x S U) : ∃ T ⊆ fam l, U = (boundary T).image f := by
  obtain ⟨T, hT, tS, rfl⟩ := h
  have e : T = ((fam l).filter fun r => r.image f ∈ T).image (Finset.image f) := by
    ext t; simp only [mem_image, mem_filter]
    constructor
    · intro ht; obtain ⟨r, hr, e⟩ := all t (tS t ht) (hT t ht); exact ⟨r, ⟨hr, e ▸ ht⟩, e.symm⟩
    · rintro ⟨r, ⟨-, h⟩, rfl⟩; exact h
  refine ⟨_, filter_subset (fun r => r.image f ∈ T) _, ?_⟩
  ext v; rw [mem_image]
  constructor
  · intro hv
    obtain ⟨t, ht, k⟩ := mem_used.1 (boundary_used hv)
    obtain ⟨r, -, rfl⟩ := all t (tS t ht) (hT t ht); obtain ⟨i, -, rfl⟩ := mem_image.1 k
    refine ⟨i, ?_, rfl⟩
    rw [mem_boundary] at hv ⊢; rw [e, IntegralRank.mult_image inj] at hv; exact hv
  · rintro ⟨i, hi, rfl⟩
    rw [mem_boundary] at hi ⊢; rw [e, IntegralRank.mult_image inj]; exact hi
end

/-! ### The rigid side -/

section
variable {f : Fin 18 → V} (h : Rigid x S f)
include h

theorem Rigid.base {t : Finset V} (s : t ⊆ S) (ht : (orthGraph x).IsNClique 3 t) : ∃ r ∈ fam eleven, t = r.image f := by
  obtain ⟨r, e, k⟩ := pull h.inj (h.img ▸ s) ht; exact ⟨r, (clique18 h.placed r).1 k, e⟩
theorem Rigid.back {r : Finset (Fin 18)} (hr : r ∈ fam eleven) : (orthGraph x).IsNClique 3 (r.image f) ∧ r.image f ⊆ S :=
  ⟨push h.inj ((clique18 h.placed r).2 hr), by rw [h.img]; exact image_subset_image (subset_univ _)⟩

theorem Rigid.ends_card : (ends f).card = 3 := by rw [ends, card_image_of_injective _ h.inj]; decide
theorem Rigid.ends_sub : ends f ⊆ S := by rw [h.img]; exact image_subset_image (subset_univ _)
theorem Rigid.ends_loc : Loc x S (ends f) := by
  refine ⟨(fam eleven).image (Finset.image f), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 ht; exact (h.back hr).1
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 ht; exact (h.back hr).2
  · rw [boundary_copy (f := f) ⟨h.inj, rfl⟩, boundary_eleven]; rfl

theorem Rigid.three {U : Finset V} (hU : Loc x S U) (c : U.card = 3) : (orthGraph x).IsNClique 3 U ∨ U = ends f := by
  obtain ⟨T, hT, rfl⟩ := loc_pull h.inj (fun t s ht => h.base s ht) hU
  rw [card_image_of_injective _ h.inj] at c
  rcases (small11 hT).1 c with k | k
  · exact Or.inl (h.back k).1
  · exact Or.inr (by rw [k]; rfl)

theorem Rigid.four {U : Finset V} (hU : Loc x S U) (c : U.card = 4) : Geo4 x S U ∨ ∃ t ⊆ S, (orthGraph x).IsNClique 3 t ∧ (t ∩ ends f).card = 1 ∧ U = symmDiff (ends f) t := by
  obtain ⟨T, hT, rfl⟩ := loc_pull h.inj (fun t s ht => h.base s ht) hU
  rw [card_image_of_injective _ h.inj] at c
  rcases (small11 hT).2 c with ⟨s, hs, t, ht, i, e⟩ | ⟨t, ht, i, e⟩
  · exact Or.inl ⟨_, _, (h.back hs).1, (h.back ht).1, (h.back hs).2, (h.back ht).2, by rw [← image_inter _ _ h.inj, card_image_of_injective _ h.inj, i], by rw [e, image_symmDiff _ _ h.inj]⟩
  · exact Or.inr ⟨_, (h.back ht).2, (h.back ht).1, by rw [ends, ← image_inter _ _ h.inj, card_image_of_injective _ h.inj, i], by rw [e, image_symmDiff _ _ h.inj]; rfl⟩

/-- Two bases of the side that meet the terminals are equal or disjoint. -/
theorem Rigid.apart {s t : Finset V} (sS : s ⊆ S) (hs : (orthGraph x).IsNClique 3 s) (tS : t ⊆ S) (ht : (orthGraph x).IsNClique 3 t) (s1 : (s ∩ ends f).Nonempty) (t1 : (t ∩ ends f).Nonempty) (i : (s ∩ t).Nonempty) : s = t := by
  obtain ⟨a, ha, rfl⟩ := h.base sS hs; obtain ⟨b, hb, rfl⟩ := h.base tS ht
  obtain ⟨a, ha', rfl⟩ := mem_fam.1 ha; obtain ⟨b, hb', rfl⟩ := mem_fam.1 hb
  rw [ends, ← image_inter _ _ h.inj, image_nonempty] at s1 t1; rw [← image_inter _ _ h.inj, image_nonempty] at i
  rcases ends_apart a ha' b hb' s1 t1 with k | k
  · rw [k]
  · rw [k] at i; exact absurd i not_nonempty_empty

theorem Rigid.adj (i j : Fin 18) : (orthGraph x).Adj (f i) (f j) ↔ near eleven i j = true := by
  rw [← adj18 h.placed]; exact and_congr h.inj.ne_iff.symm.symm Iff.rfl

theorem Rigid.ends_far : ∀ a ∈ ends f, ∀ b ∈ ends f, ¬(orthGraph x).Adj a b := fun a ha b hb k => by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha; obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
  have : ∀ i ∈ ends3, ∀ j ∈ ends3, near eleven i j = false := by decide +kernel
  rw [h.adj, this i hi j hj] at k; cases k

/-- **No other ray of the side is in the plane of two terminals.** -/
theorem Rigid.plane {a b c z : V} (hx : RealRays x) (ha : a ∈ ends f) (hb : b ∈ ends f) (ab : a ≠ b) (hc : c ∈ S) (ca : c ≠ a) (cb : c ≠ b) (za : (orthGraph x).Adj z a) (zb : (orthGraph x).Adj z b) (zc : (orthGraph x).Adj z c) : False := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha; obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
  rw [h.img] at hc; obtain ⟨k, -, rfl⟩ := mem_image.1 hc
  exact no_plane h.placed hi hj (fun e => ab (by rw [e])) (fun e => ca (by rw [e])) (fun e => cb (by rw [e])) (hx.1 z) za.2 zb.2 zc.2

/-- **The terminals are known from their angles**: the terminals of another rigid side that are in this side are terminals of this side. -/
theorem Rigid.ends_eq {S' : Finset V} {f' : Fin 18 → V} (h' : Rigid x S' f') (s : ends f' ⊆ S) : ends f' = ends f := by
  obtain ⟨ρ, hρ⟩ := root_exists
  refine eq_of_subset_of_card_le (fun a ha => ?_) (by rw [h.ends_card, h'.ends_card])
  obtain ⟨b, hb, ba⟩ : ∃ b ∈ ends f', b ≠ a := exists_mem_ne (by rw [h'.ends_card]; norm_num) a
  have aS := s ha; have bS := s hb
  rw [h.img] at aS bS
  obtain ⟨i, -, rfl⟩ := mem_image.1 aS; obtain ⟨j, -, rfl⟩ := mem_image.1 bS
  obtain ⟨i', hi', e⟩ := mem_image.1 ha; obtain ⟨j', hj', e'⟩ := mem_image.1 hb
  have q := overlap18 h'.placed hρ hi' hj' fun k => ba (by rw [← e, ← e', k])
  simp only [e, e'] at q
  exact mem_image_of_mem f (tied h.placed hρ (fun k => ba (by rw [k])) q).1

/-- Every terminal has only two right angles in the side. -/
theorem Rigid.ends_low : ∀ a ∈ ends f, ∃ b c, ∀ w ∈ S, (orthGraph x).Adj a w → w = b ∨ w = c := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨b, c, k⟩ := ends_two i hi
  refine ⟨f b, f c, fun w hw a => ?_⟩
  rw [h.img] at hw; obtain ⟨j, -, rfl⟩ := mem_image.1 hw
  exact (k j ((h.adj i j).1 a)).imp (congrArg f) (congrArg f)
end

/-! ### The side with the prism -/

section
variable {f : Fin 17 → V} (h : Prism x S f)
include h

theorem Prism.base {t : Finset V} (s : t ⊆ S) (ht : (orthGraph x).IsNClique 3 t) : ∃ r ∈ fam ten, t = r.image f := by
  obtain ⟨r, e, k⟩ := pull h.inj (h.all t s ht) ht; exact ⟨r, (clique10 h.placed r).1 k, e⟩
theorem Prism.back {r : Finset (Fin 17)} (hr : r ∈ fam ten) : (orthGraph x).IsNClique 3 (r.image f) ∧ r.image f ⊆ S :=
  ⟨push h.inj ((clique10 h.placed r).2 hr), (image_subset_image (subset_univ _)).trans h.img⟩
theorem Prism.quad_card : (quad f).card = 4 := by rw [quad, card_image_of_injective _ h.inj]; decide
theorem Prism.three {U : Finset V} (hU : Loc x S U) (c : U.card = 3) : (orthGraph x).IsNClique 3 U := by
  obtain ⟨T, hT, rfl⟩ := loc_pull h.inj (fun t s ht => h.base s ht) hU
  rw [card_image_of_injective _ h.inj] at c
  exact (h.back ((small10 hT).1 c)).1
theorem Prism.four {U : Finset V} (hU : Loc x S U) (c : U.card = 4) : Geo4 x S U ∨ U = quad f := by
  obtain ⟨T, hT, rfl⟩ := loc_pull h.inj (fun t s ht => h.base s ht) hU
  rw [card_image_of_injective _ h.inj] at c
  rcases (small10 hT).2 c with e | ⟨s, hs, t, ht, i, e⟩
  · exact Or.inr (by rw [e]; rfl)
  · exact Or.inl ⟨_, _, (h.back hs).1, (h.back ht).1, (h.back hs).2, (h.back ht).2, by rw [← image_inter _ _ h.inj, card_image_of_injective _ h.inj, i], by rw [e, image_symmDiff _ _ h.inj]⟩

/-- A basis of the side has at most one of the four rays. -/
theorem Prism.one {t : Finset V} (s : t ⊆ S) (ht : (orthGraph x).IsNClique 3 t) : (t ∩ quad f).card ≤ 1 := by
  obtain ⟨r, hr, rfl⟩ := h.base s ht
  rw [quad, ← image_inter _ _ h.inj, card_image_of_injective _ h.inj]; exact one_of_four r hr
/-- Two of the four rays have no common mate: a geometric boundary has at most one of them. -/
theorem Prism.mates {U : Finset V} (g : Geo4 x S U) : (U ∩ quad f).card ≤ 1 := by
  obtain ⟨C, D, hC, hD, sC, sD, i, rfl⟩ := g
  obtain ⟨r, hr, rfl⟩ := h.base sC hC; obtain ⟨s, hs, rfl⟩ := h.base sD hD
  rw [← image_inter _ _ h.inj, card_image_of_injective _ h.inj] at i
  rw [← image_symmDiff _ _ h.inj, quad, ← image_inter _ _ h.inj, card_image_of_injective _ h.inj]
  have : ∀ s ∈ ten, ∀ t ∈ ten, (s.toFinset ∩ t.toFinset).card = 1 → (symmDiff s.toFinset t.toFinset ∩ {0, 1, 2, 3}).card ≤ 1 := by decide +kernel
  obtain ⟨r, hr', rfl⟩ := mem_fam.1 hr; obtain ⟨s, hs', rfl⟩ := mem_fam.1 hs
  convert this r hr' s hs' (by convert i) using 3
end

/-! ### Geometric boundaries -/

section
variable {U T : Finset V}

/-- The centre of a geometric boundary: orthogonal to all its rays, which are in pairs in bases with it. -/
theorem Geo4.centre (g : Geo4 x S U) : ∃ z, (∀ v ∈ U, (orthGraph x).Adj z v) ∧ ∀ v ∈ U, ∃ w ∈ U, v ≠ w ∧ (orthGraph x).IsNClique 3 {z, v, w} := by
  obtain ⟨C, D, hC, hD, -, -, i, rfl⟩ := g
  obtain ⟨z, hz⟩ := card_eq_one.1 i
  obtain ⟨zC, zD⟩ := mem_inter.1 (hz ▸ mem_singleton_self z : z ∈ C ∩ D)
  have only : ∀ v ∈ C, v ∈ D → v = z := fun v a b => mem_singleton.1 (hz ▸ mem_inter.2 ⟨a, b⟩)
  have piece : ∀ {C D : Finset V}, (orthGraph x).IsNClique 3 C → z ∈ C → z ∈ D → (∀ v ∈ C, v ∈ D → v = z) → ∀ v ∈ C, v ∉ D → (orthGraph x).Adj z v ∧ ∃ w, (w ∈ C ∧ w ∉ D) ∧ v ≠ w ∧ (orthGraph x).IsNClique 3 {z, v, w} := by
    intro C D hC zC zD only v vC vD
    obtain ⟨a, b, ab, az, bz, e⟩ := split3 hC.card_eq zC
    have aC : a ∈ C := by rw [e]; simp
    have bC : b ∈ C := by rw [e]; simp
    have vz : z ≠ v := fun k => vD (k ▸ zD)
    refine ⟨hC.isClique zC vC vz, ?_⟩
    have va := vC; rw [e, mem_insert, mem_insert, mem_singleton] at va
    rcases va with k | rfl | rfl
    · exact absurd k.symm vz
    · exact ⟨b, ⟨bC, fun k => bz (only b bC k)⟩, ab, e ▸ hC⟩
    · exact ⟨a, ⟨aC, fun k => az (only a aC k)⟩, ab.symm, by rw [pair_comm]; exact e ▸ hC⟩
  refine ⟨z, fun v hv => ?_, fun v hv => ?_⟩ <;> rcases mem_symmDiff.1 hv with ⟨a, b⟩ | ⟨a, b⟩
  · exact (piece hC zC zD only v a b).1
  · exact (piece hD zD zC (fun v a b => only v b a) v a b).1
  · obtain ⟨-, w, k, r⟩ := piece hC zC zD only v a b; exact ⟨w, mem_symmDiff.2 (Or.inl k), r⟩
  · obtain ⟨-, w, k, r⟩ := piece hD zD zC (fun v a b => only v b a) v a b; exact ⟨w, mem_symmDiff.2 (Or.inr k), r⟩

/-- **A geometric boundary with two rays of a basis**: the third ray of the basis is the centre, and two other rays of the boundary form a basis with it. -/
theorem Geo4.meets (sq : NoSquare (orthGraph x)) (g : Geo4 x S U) (c : U.card = 4) (hT : (orthGraph x).IsNClique 3 T) (i : (U ∩ T).card = 2) :
    ∃ w ∈ T, U ∩ T = T.erase w ∧ ∃ E ⊆ U ∪ T, (orthGraph x).IsNClique 3 E ∧ E ∩ T = {w} := by
  obtain ⟨z, z1, z2⟩ := g.centre
  obtain ⟨p, q, pq, e⟩ := card_eq_two.1 i
  obtain ⟨pU, pT⟩ := mem_inter.1 (by rw [e]; simp : p ∈ U ∩ T); obtain ⟨qU, qT⟩ := mem_inter.1 (by rw [e]; simp : q ∈ U ∩ T)
  have zT : z ∈ T := third sq hT pT qT pq (z1 p pU).symm (z1 q qU).symm
  have zU : z ∉ U := fun k => (z1 z k).ne rfl
  refine ⟨z, zT, eq_of_subset_of_card_le (fun v hv => ?_) (by rw [card_erase_of_mem zT, hT.card_eq, i]), ?_⟩
  · rw [mem_inter] at hv; exact mem_erase.2 ⟨fun k => zU (k ▸ hv.1), hv.2⟩
  obtain ⟨v, vU, vT⟩ : ∃ v ∈ U, v ∉ T := by
    by_contra k; push Not at k
    rw [inter_eq_left.2 k] at i; omega
  obtain ⟨w, wU, vw, hE⟩ := z2 v vU
  refine ⟨_, ?_, hE, ?_⟩
  · intro u hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [mem_union_right _ zT, mem_union_left _ vU, mem_union_left _ wU]
  · have wT : w ∉ T := fun k => vT ((same sq hE hT (z1 w wU).ne (by simp) (by simp) zT k) ▸ (by simp : v ∈ ({z, v, w} : Finset V)))
    ext u; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, k⟩
      exacts [rfl, absurd k vT, absurd k wT]
    · rintro rfl; exact ⟨Or.inl rfl, zT⟩

/-- **Two geometric boundaries with two common rays have the same pairs.** -/
theorem Geo4.pairs (sq : NoSquare (orthGraph x)) {S' U' : Finset V} (g : Geo4 x S U) (c : U.card = 4) : ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ ∀ U', Geo4 x S' U' → 2 ≤ (U' ∩ U).card → (p ∈ U' ↔ q ∈ U') := by
  obtain ⟨z, z1, z2⟩ := g.centre
  obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < U.card)
  obtain ⟨q, hq, pq, hE⟩ := z2 p hp
  refine ⟨p, hp, q, hq, pq, fun U' g' two => ?_⟩
  obtain ⟨y, y1, y2⟩ := g'.centre
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 two
  rw [mem_inter] at ha hb
  obtain rfl : y = z := sq a b y z ab (y1 a ha.1).symm (y1 b hb.1).symm (z1 a ha.2).symm (z1 b hb.2).symm
  have step : ∀ p q, p ≠ q → (orthGraph x).IsNClique 3 {y, p, q} → p ∈ U' → q ∈ U' := fun p q pq hE hp' => by
    obtain ⟨w, hw, pw, hF⟩ := y2 p hp'
    have e := same sq hF hE (y1 p hp').ne (by simp) (by simp) (by simp) (by simp)
    have : w ∈ ({y, p, q} : Finset V) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with k | k | k
    · exact absurd k.symm (y1 w hw).ne
    · exact absurd k.symm pw
    · exact k ▸ hw
  exact ⟨step p q pq hE, step q p pq.symm (by rw [pair_comm]; exact hE)⟩
end
end TwoColumns
