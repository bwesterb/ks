import DisjointObstructions.Statement
import OneCopy.Position
import RigidFifteen.Field
import ThreeSquares.Space

/-! # Section 1 of 049zzk: terminals of Yu-Oh, crossing bases, menus, and the assignment -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures
open ThreeSquares (cosSq)

namespace DisjointObstructions

variable {U : E ≃ₗᵢ[ℝ] E} {D X : Finset Ray}

theorem osymm {p q : Ray} (h : Orth rep p q) : Orth rep q p := by unfold Orth at *; rw [real_inner_comm]; exact h

/-! ### Lists -/

/-- In the twenty-five lines different coordinates are different lines. -/
theorem apart_Z : ∀ v ∈ YV ++ CV, ∀ w ∈ YV ++ CV, cross v w = zero3 → v = w := by decide +kernel
theorem doubled_ok : (∀ v ∈ doubled.map whole, Good v) ∧ (∀ v ∈ doubled.map whole, InList CV v) ∧ ∀ v ∈ CV, InList (doubled.map whole) v := by decide +kernel
theorem terminal_list : ∀ v ∈ YV, ∀ w ∈ YV, dot v w = zeroN → Good (cross v w) ∧ InList (YV ++ CV) (cross v w) := by decide +kernel

theorem pt_inj {v w : Vec} (hv : v ∈ YV ++ CV) (hw : w ∈ YV ++ CV) (e : pt U v = pt U w) : v = w := apart_Z v hv w hw ((pt_eq (good_Z v hv) (good_Z w hw)).1 e)

theorem mem_Y {v : Vec} (h : v ∈ YV) : v ∈ YV ++ CV := List.mem_append_left _ h
theorem mem_C {v : Vec} (h : v ∈ CV) : v ∈ YV ++ CV := List.mem_append_right _ h

/-! ### The terminals -/

theorem terminals : Terminals := fun U => by
  refine ⟨fun r => ⟨?_, fun h => ?_⟩, ?_, card_rays good_CV (by decide +kernel), fun r h => C_two h, fun r hr p hp q hq pq h1 h2 => two_old_C hr hp hq pq h1 h2⟩
  · rintro ⟨hr, p, hp, q, hq, B⟩; exact two_old_C hr hp hq (perp_ne B.2.2) B.1 B.2.1
  · obtain ⟨b, hb, f, hf, -, bf, k⟩ := C_two h
    exact ⟨C_outside h, b, body_copy hb, f, hf, (k b (body_copy hb)).2 (Or.inl rfl), (k f hf).2 (Or.inr rfl), bf⟩
  · obtain ⟨g, h1, h2⟩ := doubled_ok
    exact Finset.Subset.antisymm (rays_sub good_CV g h2) (rays_sub g good_CV h1)

/-! ### Crossing bases -/

theorem mem_crossing {t : Finset Ray} : t ∈ crossingBases rep (copy U) D ↔ (t ⊆ copy U ∪ D ∧ t.card = 3) ∧ (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Orth rep a b) ∧ (∃ a ∈ t, a ∈ copy U) ∧ ∃ b ∈ t, b ∈ D := by
  simp only [crossingBases, Finset.mem_filter, Finset.mem_powersetCard]

/-- A base with a ray of the copy and a ray of `D`, as a crossing base. -/
theorem crossing_of {a b c : Ray} (B : Base rep a b c) (ha : a ∈ copy U ∪ D) (hb : b ∈ copy U ∪ D) (hc : c ∈ copy U ∪ D) (h1 : ∃ p ∈ ({a, b, c} : Finset Ray), p ∈ copy U) (h2 : ∃ p ∈ ({a, b, c} : Finset Ray), p ∈ D) :
    ({a, b, c} : Finset Ray) ∈ crossingBases rep (copy U) D := by
  refine mem_crossing.2 ⟨⟨fun p hp => ?_, Finset.card_eq_three.2 ⟨a, b, c, perp_ne B.1, perp_ne B.2.1, perp_ne B.2.2, rfl⟩⟩, fun p hp q hq pq => ?_, h1, h2⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    exacts [absurd rfl pq, B.1, B.2.1, osymm B.1, absurd rfl pq, B.2.2, osymm B.2.1, osymm B.2.2, absurd rfl pq]

/-- The shape of a crossing base. -/
theorem shape (dis : Disjoint (copy U) D) {t : Finset Ray} (ht : t ∈ crossingBases rep (copy U) D) :
    (∃ d ∈ D, ∃ p ∈ copy U, ∃ q ∈ copy U, t = {d, p, q} ∧ t ∩ D = {d} ∧ Base rep d p q) ∨ ∃ d ∈ D, ∃ d' ∈ D, ∃ y ∈ copy U, t = {y, d, d'} ∧ t ∩ D = {d, d'} ∧ Base rep y d d' := by
  obtain ⟨⟨sub, c3⟩, o, ⟨a, ha, aY⟩, b, hb, bD⟩ := mem_crossing.1 ht
  have nY : ∀ {p}, p ∈ D → p ∉ copy U := fun h k => Finset.disjoint_left.1 dis k h
  have nD : ∀ {p}, p ∈ copy U → p ∉ D := fun h k => Finset.disjoint_left.1 dis h k
  have ab : a ≠ b := fun e => nD aY (e ▸ bD)
  obtain ⟨c, hc⟩ : ∃ c, c ∈ (t.erase a).erase b := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ab.symm, hb⟩), Finset.card_erase_of_mem ha, c3]; norm_num
  obtain ⟨cb, hc⟩ := Finset.mem_erase.1 hc
  obtain ⟨ca, hc⟩ := Finset.mem_erase.1 hc
  have e : ({a, b, c} : Finset Ray) = t := Finset.eq_of_subset_of_card_le (fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption) (by rw [c3, Finset.card_eq_three.2 ⟨a, b, c, ab, ca.symm, cb.symm, rfl⟩])
  rcases Finset.mem_union.1 (sub hc) with cY | cD
  · refine Or.inl ⟨b, bD, a, aY, c, cY, ?_, ?_, o _ hb _ ha ab.symm, o _ hb _ hc cb.symm, o _ ha _ hc ca.symm⟩
    · rw [← e, Finset.insert_comm]
    · rw [← e]; ext p
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        exacts [absurd h (nD aY), rfl, absurd h (nD cY)]
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), bD⟩
  · refine Or.inr ⟨b, bD, c, cD, a, aY, e.symm, ?_, o _ ha _ hb ab, o _ ha _ hc ca.symm, o _ hb _ hc cb.symm⟩
    rw [← e]; ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h, k⟩
      exacts [absurd k (nD aY), h]
    · rintro (rfl | rfl)
      exacts [⟨Or.inr (Or.inl rfl), bD⟩, ⟨Or.inr (Or.inr rfl), cD⟩]

/-- Two bases with two common rays are equal. -/
theorem base_eq {t t' : Finset Ray} (h : t.card = 3) (h' : t'.card = 3) (o : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Orth rep a b) (o' : ∀ a ∈ t', ∀ b ∈ t', a ≠ b → Orth rep a b) {a b : Ray} (ab : a ≠ b)
    (ha : a ∈ t) (hb : b ∈ t) (ha' : a ∈ t') (hb' : b ∈ t') : t = t' := by
  have third : ∀ {s : Finset Ray}, s.card = 3 → a ∈ s → b ∈ s → ∃ c ∈ s, c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := fun {s} h ha hb => by
    obtain ⟨c, hc⟩ : ∃ c, c ∈ (s.erase a).erase b := by
      apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ab.symm, hb⟩), Finset.card_erase_of_mem ha, h]; norm_num
    obtain ⟨cb, hc⟩ := Finset.mem_erase.1 hc
    obtain ⟨ca, hc⟩ := Finset.mem_erase.1 hc
    exact ⟨c, hc, ca, cb, (Finset.eq_of_subset_of_card_le (fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption) (by rw [h, Finset.card_eq_three.2 ⟨a, b, c, ab, ca.symm, cb.symm, rfl⟩])).symm⟩
  obtain ⟨c, hc, ca, cb, e⟩ := third h ha hb
  obtain ⟨c', hc', ca', cb', e'⟩ := third h' ha' hb'
  rw [e, e', normal_eq ab (o _ hc _ ha ca) (o _ hc _ hb cb) (o' _ hc' _ ha' ca') (o' _ hc' _ hb' cb')]

theorem crossings : Crossings := fun U D dis => by
  constructor
  · intro t ht
    rcases shape dis ht with ⟨d, hd, p, hp, q, hq, -, e, B⟩ | ⟨d, hd, d', hd', y, hy, e, e', B⟩
    · exact Or.inl ⟨d, hd, e, two_old_C (fun k => Finset.disjoint_left.1 dis k hd) hp hq (perp_ne B.2.2) B.1 B.2.1⟩
    · exact Or.inr ⟨d, hd, d', hd', e', y, hy, e, B, fun k => Finset.disjoint_left.1 dis hy k, d, hd, d', hd', B⟩
  · intro t ht t' ht' ne
    rw [Finset.disjoint_left]
    intro r h h'
    obtain ⟨hr, rD⟩ := Finset.mem_inter.1 h
    obtain ⟨hr', -⟩ := Finset.mem_inter.1 h'
    obtain ⟨⟨sub, c3⟩, o, ⟨a, ha, aY⟩, -⟩ := mem_crossing.1 ht
    obtain ⟨⟨sub', c3'⟩, o', ⟨a', ha', aY'⟩, -⟩ := mem_crossing.1 ht'
    have rY : r ∉ copy U := fun k => Finset.disjoint_left.1 dis k rD
    have ra : r ≠ a := fun e => rY (e ▸ aY)
    have ra' : r ≠ a' := fun e => rY (e ▸ aY')
    by_cases k : a = a'
    · subst k; exact ne (base_eq c3 c3' o o' ra hr ha hr' ha')
    · -- two neighbours in the copy: `r` is in `C`, and its two neighbours are at a right angle
      have rC := two_old_C rY aY aY' k (o _ hr _ ha ra) (o' _ hr' _ ha' ra')
      obtain ⟨b, hb, f, hf, -, bf, two⟩ := C_two rC
      have h1 := (two a aY).1 (o _ hr _ ha ra)
      have h2 := (two a' aY').1 (o' _ hr' _ ha' ra')
      have bb := body_copy hb
      have rb := (two b bb).2 (Or.inl rfl)
      have rf := (two f hf).2 (Or.inr rfl)
      -- both bases are `r, b, f`
      have key : ∀ {s : Finset Ray} {a : Ray}, s.card = 3 → (∀ p ∈ s, ∀ q ∈ s, p ≠ q → Orth rep p q) → r ∈ s → a ∈ s → r ≠ a → (a = b ∨ a = f) → s = {r, b, f} := by
        intro s a c o hr ha ra h
        have B : Base rep r b f := ⟨rb, rf, bf⟩
        have o2 : ∀ p ∈ ({r, b, f} : Finset Ray), ∀ q ∈ ({r, b, f} : Finset Ray), p ≠ q → Orth rep p q := by
          intro p hp q hq pq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          exacts [absurd rfl pq, B.1, B.2.1, osymm B.1, absurd rfl pq, B.2.2, osymm B.2.1, osymm B.2.2, absurd rfl pq]
        exact base_eq c (Finset.card_eq_three.2 ⟨r, b, f, perp_ne rb, perp_ne rf, perp_ne bf, rfl⟩) o o2 ra hr ha (by simp) (by rcases h with rfl | rfl <;> simp)
      exact ne ((key c3 o hr ha ra h1).trans (key c3' o' hr' ha' ra' h2).symm)

/-! ### Angles -/

theorem cos_pt {v w : Vec} (hv : Good v) (hw : Good w) : cosSq (rep (pt U v)) (rep (pt U w)) = cosSq (vec v) (vec w) := by
  obtain ⟨r, r0, e⟩ := rep_pt (U := U) hv
  obtain ⟨s, s0, e'⟩ := rep_pt (U := U) hw
  rw [e, e', RigidFifteen.cosSq_copy U r0 s0]

theorem formal_rule : FormalRule := fun t d d' u B => by
  have n := rep_rays.ne_zero
  have := ThreeSquares.baseSum (rep t) (rep d) (rep d') (rep u) ⟨n t, n d, n d', B.1, B.2.1, B.2.2⟩ (n u)
  rw [ThreeSquares.cosSq_comm (rep t), ThreeSquares.cosSq_comm (rep d), ThreeSquares.cosSq_comm (rep d')]
  linarith

/-- `36 dot² = n |v|² |w|²`, in whole numbers. -/
def Has (n : ℕ) (v w : Vec) : Prop := (dot v w).b = 0 ∧ (dot v v).b = 0 ∧ (dot w w).b = 0 ∧ 36 * (dot v w).a ^ 2 = n * ((dot v v).a * (dot w w).a)
instance (n : ℕ) (v w : Vec) : Decidable (Has n v w) := by unfold Has; infer_instance

theorem Has.cos {n : ℕ} {v w : Vec} (gv : Good v) (gw : Good w) (h : Has n v w) : 36 * cosSq (vec v) (vec w) = n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have nv : (dot v v).val ≠ 0 := fun k => gv (Num.val_eq_zero.1 k)
  have nw : (dot w w).val ≠ 0 := fun k => gw (Num.val_eq_zero.1 k)
  rw [RigidFifteen.cosSq_inner, inner_vec, inner_vec, inner_vec]
  have a1 : (dot v w).val = (dot v w).a := by simp [Num.val, h1]
  have a2 : (dot v v).val = (dot v v).a := by simp [Num.val, h2]
  have a3 : (dot w w).val = (dot w w).a := by simp [Num.val, h3]
  have h5 : (36 : ℝ) * (dot v w).val ^ 2 = n * ((dot v v).val * (dot w w).val) := by rw [a1, a2, a3]; exact_mod_cast h4
  field_simp
  linarith

theorem menu_Z : ∀ b ∈ bodyV, ∀ v ∈ menu b, v ∈ YV ++ CV := by decide +kernel

theorem table : Table := fun b hb => by
  refine ⟨(by decide +kernel : ∀ b ∈ bodyV, (menu b).length = 4) b hb, fun b' hb' bb' u hu w hw => ?_⟩
  have zu := menu_Z b hb u hu
  have zw := menu_Z b' hb' w hw
  have gu := good_Z u zu
  have gw := good_Z w zw
  refine ⟨fun U e => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact (by decide +kernel : ∀ b ∈ bodyV, ∀ b' ∈ bodyV, b ≠ b' → ∀ u ∈ menu b, ∀ w ∈ menu b', u ≠ w) b hb b' hb' bb' u hu w hw (pt_inj zu zw e)
  · obtain ⟨n, hn, h⟩ := (by decide +kernel : ∀ b ∈ bodyV, ∀ b' ∈ bodyV, b ≠ b' → ∀ u ∈ menu b, ∀ w ∈ menu b', u ∈ CV → w ∈ CV → ∃ n ∈ ([1, 4, 16, 25] : List ℕ), Has n u w) b hb b' hb' bb' u hu w hw h1 h2
    exact ⟨n, hn, h.cos gu gw⟩
  · obtain ⟨n, hn, h⟩ := (by decide +kernel : ∀ b ∈ bodyV, ∀ b' ∈ bodyV, b ≠ b' → ∀ u ∈ menu b, u ∈ CV → ∃ n ∈ ([8, 32] : List ℕ), Has n u b') b hb b' hb' bb' u hu h1
    subst h2; exact ⟨n, hn, h.cos gu gw⟩
  · have h := (by decide +kernel : ∀ b ∈ bodyV, ∀ b' ∈ bodyV, b ≠ b' → Has 4 b b') b hb b' hb' bb'
    subst h1 h2; exact_mod_cast h.cos gu gw

/-! ### The assignment -/

/-- Position and coordinates of a part. -/
def At (U : E ≃ₗᵢ[ℝ] E) (D s : Finset Ray) (p : Ray) (w : Vec) : Prop := w ∈ YV ++ CV ∧ p = pt U w ∧
  ((∃ d ∈ D, s = {d} ∧ p = d ∧ w ∈ CV) ∨ ∃ d ∈ D, ∃ d' ∈ D, s = {d, d'} ∧ Base rep p d d' ∧ p ∉ D ∧ w ∈ YV)

theorem exists_at (dis : Disjoint (copy U) D) {t : Finset Ray} (ht : t ∈ crossingBases rep (copy U) D) : ∃ p w, At U D (t ∩ D) p w := by
  rcases (crossings U D dis).1 t ht with ⟨d, hd, e, hC⟩ | ⟨d, hd, d', hd', e, y, hy, -, B, k⟩
  · obtain ⟨w, hw, h⟩ := mem_rays.1 hC
    exact ⟨d, w, mem_C hw, h.symm, Or.inl ⟨d, hd, e, rfl, hw⟩⟩
  · obtain ⟨w, hw, h⟩ := mem_rays.1 hy
    exact ⟨y, w, mem_Y hw, h.symm, Or.inr ⟨d, hd, d', hd', e, B, k.1, hw⟩⟩

theorem assignment : Assignment := fun U D dis cov => by
  let K := (crossingBases rep (copy U) D).image (· ∩ D)
  have ex : ∀ s, ∃ p w, s ∈ K → At U D s p w := fun s => by
    by_cases h : s ∈ K
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨p, w, k⟩ := exists_at dis ht
      exact ⟨p, w, fun _ => k⟩
    · exact ⟨pt U (whole (1, 1, 1)), whole (1, 1, 1), fun k => absurd k h⟩
  choose pos im at_ using ex
  -- a covering base with rays on both sides
  have cr : ∀ {a}, a ∈ copy U ∪ D → (a ∈ copy U ∧ ¬Covered rep (copy U) a ∨ a ∈ D ∧ ¬Covered rep D a) → ∃ t ∈ crossingBases rep (copy U) D, a ∈ t := by
    intro a ha h
    obtain ⟨b, hb, c, hc, B⟩ := cov a ha
    refine ⟨{a, b, c}, crossing_of B ha hb hc ?_ ?_, by simp⟩
    · by_contra k
      push Not at k
      have k1 := k a (by simp); have k2 := k b (by simp); have k3 := k c (by simp)
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact k1 h
      · exact h ⟨b, (Finset.mem_union.1 hb).resolve_left k2, c, (Finset.mem_union.1 hc).resolve_left k3, B⟩
    · by_contra k
      push Not at k
      have k1 := k a (by simp); have k2 := k b (by simp); have k3 := k c (by simp)
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h ⟨b, (Finset.mem_union.1 hb).resolve_right k2, c, (Finset.mem_union.1 hc).resolve_right k3, B⟩
      · exact k1 h
  refine ⟨K, pos, im, ⟨fun s hs => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨-, -, h | h⟩ := at_ s hs
    exacts [Or.inl h, Or.inr h]
  · intro s hs s' hs' ne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hs'
    exact (crossings U D dis).2 t ht t' ht' fun e => ne (by rw [e])
  · intro b hb
    have bY : pt U b ∈ rays U bodyV := mem_rays.2 ⟨b, hb, rfl⟩
    obtain ⟨t, ht, bt⟩ := cr (Finset.mem_union_left _ (body_copy bY)) (Or.inl ⟨body_copy bY, fun k => (covered_iff (body_copy bY)).1 k bY⟩)
    have hs : t ∩ D ∈ K := Finset.mem_image_of_mem _ ht
    refine ⟨_, hs, ?_⟩
    have o := (mem_crossing.1 ht).2.1
    have bD : ∀ d ∈ D, pt U b ≠ d := fun d hd e => Finset.disjoint_left.1 dis (body_copy bY) (e ▸ hd)
    obtain ⟨hZ, e, h⟩ := at_ _ hs
    rcases h with ⟨d, hd, es, ed, hC⟩ | ⟨d, hd, d', hd', es, B, -, hY⟩
    · have dt : d ∈ t := (Finset.mem_inter.1 (es ▸ Finset.mem_singleton_self d : d ∈ t ∩ D)).1
      have := o _ bt _ dt (bD d hd)
      rw [← ed, e] at this
      exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hC, by simpa using (orth_pt (good_B b hb) (good_Z _ hZ)).1 this⟩)
    · have dt : d ∈ t := (Finset.mem_inter.1 (es ▸ (by simp : d ∈ ({d, d'} : Finset Ray)) : d ∈ t ∩ D)).1
      have dt' : d' ∈ t := (Finset.mem_inter.1 (es ▸ (by simp : d' ∈ ({d, d'} : Finset Ray)) : d' ∈ t ∩ D)).1
      have := normal_eq (perp_ne B.2.2) B.1 B.2.1 (o _ bt _ dt (bD d hd)) (o _ bt _ dt' (bD d' hd'))
      rw [e] at this
      rw [pt_inj hZ (mem_Y (body_YV hb)) this]
      exact List.mem_cons_self
  · intro d hd n
    obtain ⟨t, ht, dt⟩ := cr (Finset.mem_union_right _ hd) (Or.inr ⟨hd, n⟩)
    exact ⟨_, Finset.mem_image_of_mem _ ht, Finset.mem_inter.2 ⟨dt, hd⟩⟩
  · intro s hs s' hs'
    obtain ⟨z, e, -⟩ := at_ s hs
    obtain ⟨z', e', -⟩ := at_ s' hs'
    rw [e, e', cos_pt (good_Z _ z) (good_Z _ z')]
  · intro d d' h h' e
    have one : ∀ {d}, {d} ∈ K → d = pt U (im {d}) := by
      intro d h
      obtain ⟨-, e, k | k⟩ := at_ _ h
      · obtain ⟨a, -, ea, pa, -⟩ := k
        rw [← e, pa]; exact Finset.singleton_injective ea
      · obtain ⟨a, -, b, -, ea, B, -⟩ := k
        have c := congrArg Finset.card ea
        rw [Finset.card_singleton, Finset.card_pair (perp_ne B.2.2)] at c
        omega
    rw [one h, one h', e]
  · rintro s hs s' hs' ne y hy o1 o2 d hd ⟨h1, h2⟩
    obtain ⟨z, e, -⟩ := at_ s hs
    obtain ⟨z', e', -⟩ := at_ s' hs'
    have pp : pos s ≠ pos s' := fun k => ne (pt_inj z z' (by rw [← e, ← e', k]))
    have h3 : Orth rep (pt U y) (pos s) := by rw [e]; exact (orth_pt (good_Y hy) (good_Z _ z)).2 o1
    have h4 : Orth rep (pt U y) (pos s') := by rw [e']; exact (orth_pt (good_Y hy) (good_Z _ z')).2 o2
    have := normal_eq pp h1 h2 h3 h4
    exact Finset.disjoint_left.1 dis (mem_rays.2 ⟨y, hy, rfl⟩) (this ▸ hd)

end DisjointObstructions
