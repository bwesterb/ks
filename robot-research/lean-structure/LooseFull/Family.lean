import LooseFull.Statement
import SevenFrames.Contact

/-!
# The graph of the bases of a flat family
-/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul Together)
open CommonMate (Extra extraDeg)
open OneCut (RayCritical)
namespace LooseFull

variable {V : Type} [Fintype V] {x : V → E}

/-- Two different rays have at most one common perpendicular in the family. -/
theorem one_normal (h : IsKS x) {u v a b : V} (huv : u ≠ v) (ua : (orthGraph x).Adj u a)
    (ub : (orthGraph x).Adj u b) (va : (orthGraph x).Adj v a) (vb : (orthGraph x).Adj v b) : a = b := by
  by_contra hab
  rcases SevenFrames.no_quadrangle (h.ne_zero u) (h.ne_zero a) ua.2 va.symm.2 vb.2 ub.symm.2 with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact h.not_parallel u v huv r hr
  · exact h.not_parallel a b hab r hr

section
variable {G : SimpleGraph V}

/-- The property of the graph that is used: no four-cycle, also with a diagonal. -/
def Thin (G : SimpleGraph V) : Prop :=
  ∀ u v a b, u ≠ v → G.Adj u a → G.Adj u b → G.Adj v a → G.Adj v b → a = b

theorem base_adj {t : Finset V} (ht : t ∈ bases G) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) :
    G.Adj a b := (SimpleGraph.mem_cliqueFinset_iff.1 ht).1 ha hb h

theorem base_card {t : Finset V} (ht : t ∈ bases G) : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.1 ht).2

/-- A ray at a right angle to two rays of a base is in this base. -/
theorem mem_of_two (hG : Thin G) {t : Finset V} (ht : t ∈ bases G) {a b w : V} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (wa : G.Adj a w) (wb : G.Adj b w) : w ∈ t := by
  obtain ⟨c, hc, hne⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t)
    (by rw [card_pair hab, base_card ht]; norm_num)
  simp only [mem_insert, mem_singleton, not_or] at hne
  have := hG a b w c hab wa (base_adj ht ha hc (Ne.symm hne.1)) wb (base_adj ht hb hc (Ne.symm hne.2))
  exact this ▸ hc

/-- Two bases with two common rays are equal. -/
theorem base_eq (hG : Thin G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) {a b : V} (hab : a ≠ b)
    (as : a ∈ s) (bs : b ∈ s) (a' : a ∈ t) (b' : b ∈ t) : s = t := by
  refine eq_of_subset_of_card_le (fun w hw => ?_) (by rw [base_card hs, base_card ht])
  by_cases h1 : w = a
  · exact h1 ▸ a'
  by_cases h2 : w = b
  · exact h2 ▸ b'
  exact mem_of_two hG ht a' b' hab (base_adj hs as hw (Ne.symm h1)) (base_adj hs bs hw (Ne.symm h2))

theorem mul_eq (v : V) : mul G v = ((bases G).filter fun t => v ∈ t).card := rfl

/-- The other base through a ray in two bases. -/
theorem other {v : V} (h2 : mul G v = 2) {t : Finset V} (ht : t ∈ bases G) (hv : v ∈ t) :
    ∃ s ∈ bases G, v ∈ s ∧ s ≠ t ∧ ∀ u ∈ bases G, v ∈ u → u = t ∨ u = s := by
  rw [mul_eq] at h2
  obtain ⟨a, b, hab, e⟩ := card_eq_two.1 h2
  have ma : a ∈ bases G ∧ v ∈ a := mem_filter.1 (e ▸ mem_insert_self _ _)
  have mb : b ∈ bases G ∧ v ∈ b := mem_filter.1 (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have mm : ∀ u ∈ bases G, v ∈ u → u = a ∨ u = b := fun u h1 h2 => by
    have : u ∈ (bases G).filter fun t => v ∈ t := mem_filter.2 ⟨h1, h2⟩
    rw [e] at this; simpa using this
  rcases mm t ht hv with rfl | rfl
  · exact ⟨b, mb.1, mb.2, hab.symm, mm⟩
  · exact ⟨a, ma.1, ma.2, hab, fun u h1 h2 => (mm u h1 h2).symm⟩

/-- The degree of a base in the graph is its number of rays in two bases. -/
theorem degree_eq (hG : Thin G) (h12 : ∀ v, mul G v = 1 ∨ mul G v = 2) (t : Bas G) :
    (bg G).degree t = (t.1.filter fun v => mul G v = 2).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have ex : ∀ s ∈ (bg G).neighborFinset t, ∃ v, v ∈ t.1 ∧ v ∈ s.1 := fun s hs =>
    ((SimpleGraph.mem_neighborFinset _ _ _).1 hs).2
  choose f f1 f2 using ex
  refine card_bij f ?_ ?_ ?_
  · intro s hs
    refine mem_filter.2 ⟨f1 s hs, (h12 _).resolve_left fun h => ?_⟩
    rw [mul_eq] at h
    have := card_le_one.1 h.le t.1 (mem_filter.2 ⟨t.2, f1 s hs⟩) s.1 (mem_filter.2 ⟨s.2, f2 s hs⟩)
    exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hs).1 (Subtype.ext this)
  · intro s hs s' hs' e
    have a1 := f1 s hs; have a2 := f2 s hs; have b2 := f2 s' hs'
    rw [← e] at b2
    have h2 : mul G (f s hs) = 2 := (h12 _).resolve_left fun h => by
      rw [mul_eq] at h
      have := card_le_one.1 h.le t.1 (mem_filter.2 ⟨t.2, a1⟩) s.1 (mem_filter.2 ⟨s.2, a2⟩)
      exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hs).1 (Subtype.ext this)
    obtain ⟨u, -, -, -, hu⟩ := other h2 t.2 a1
    have n1 := ((SimpleGraph.mem_neighborFinset _ _ _).1 hs).1
    have n2 := ((SimpleGraph.mem_neighborFinset _ _ _).1 hs').1
    have e1 := (hu _ s.2 a2).resolve_left fun h => n1 (Subtype.ext h.symm)
    have e2 := (hu _ s'.2 b2).resolve_left fun h => n2 (Subtype.ext h.symm)
    exact Subtype.ext (e1.trans e2.symm)
  · intro v hv
    rw [mem_filter] at hv
    obtain ⟨s, hs, vs, ne, -⟩ := other hv.2 t.2 hv.1
    have hm : (⟨s, hs⟩ : Bas G) ∈ (bg G).neighborFinset t := by
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ne (congrArg Subtype.val h).symm, v, hv.1, vs⟩
    refine ⟨⟨s, hs⟩, hm, ?_⟩
    by_contra hne
    exact ne (base_eq hG hs t.2 hne (f2 _ hm) vs (f1 _ hm) hv.1)

theorem sum_mul (f : V → ℕ) : ∑ v, mul G v * f v = ∑ t ∈ bases G, ∑ v ∈ t, f v := by
  have : ∀ v, mul G v * f v = ∑ t ∈ bases G, if v ∈ t then f v else 0 := fun v => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_eq]
  simp only [this]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [← sum_filter]; congr 1; ext v; simp

/-- No triangle of bases. -/
theorem bg_triangle (hG : Thin G) (h12 : ∀ v, mul G v = 1 ∨ mul G v = 2) (a b c : Bas G) (h1 : (bg G).Adj a b)
    (h2 : (bg G).Adj b c) (h3 : (bg G).Adj a c) : False := by
  obtain ⟨ab, p, pa, pb⟩ := h1
  obtain ⟨bc, q, qb, qc⟩ := h2
  obtain ⟨ac, r, ra, rc⟩ := h3
  have nc : p ∉ c.1 := fun pc => by
    have h3 : 3 ≤ mul G p := by
      rw [mul_eq, ← card_eq_three.2 ⟨a.1, b.1, c.1, fun h => ab (Subtype.ext h), fun h => ac (Subtype.ext h),
        fun h => bc (Subtype.ext h), rfl⟩]
      refine card_le_card fun t ht => ?_
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.2 ⟨a.2, pa⟩
      · exact mem_filter.2 ⟨b.2, pb⟩
      · exact mem_filter.2 ⟨c.2, pc⟩
    have := h12 p; omega
  have pq : p ≠ q := fun h => nc (h ▸ qc)
  have pr : p ≠ r := fun h => nc (h ▸ rc)
  by_cases qr : q = r
  · subst qr; exact ab (Subtype.ext (base_eq hG a.2 b.2 pq pa ra pb qb))
  · have : q ∈ a.1 := mem_of_two hG a.2 pa ra pr (base_adj b.2 pb qb pq) (base_adj c.2 rc qc (Ne.symm qr))
    exact ab (Subtype.ext (base_eq hG a.2 b.2 pq pa this pb qb))

/-- No square of bases. -/
theorem bg_square (hG : Thin G) (h12 : ∀ v, mul G v = 1 ∨ mul G v = 2) (u v a b : Bas G) (huv : u ≠ v) (hab : a ≠ b)
    (h1 : (bg G).Adj u a) (h2 : (bg G).Adj u b) (h3 : (bg G).Adj v a) (h4 : (bg G).Adj v b) : False := by
  have three : ∀ (p : V) (a b c : Bas G), a ≠ b → a ≠ c → b ≠ c → p ∈ a.1 → p ∈ b.1 → p ∈ c.1 → False := by
    intro p a b c ab ac bc pa pb pc
    have h3 : 3 ≤ mul G p := by
      rw [mul_eq, ← card_eq_three.2 ⟨a.1, b.1, c.1, fun h => ab (Subtype.ext h), fun h => ac (Subtype.ext h),
        fun h => bc (Subtype.ext h), rfl⟩]
      refine card_le_card fun t ht => ?_
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.2 ⟨a.2, pa⟩
      · exact mem_filter.2 ⟨b.2, pb⟩
      · exact mem_filter.2 ⟨c.2, pc⟩
    have := h12 p; omega
  obtain ⟨ua, p, pu, pa⟩ := h1
  obtain ⟨ub, q, qu, qb⟩ := h2
  obtain ⟨va, r, rv, ra⟩ := h3
  obtain ⟨vb, s, sv, sb⟩ := h4
  have pq : p ≠ q := fun h => three p u a b ua ub hab pu pa (h ▸ qb)
  have pr : p ≠ r := fun h => three p u v a huv ua va pu (h ▸ rv) pa
  have qs : q ≠ s := fun h => three q u v b huv ub vb qu (h ▸ sv) qb
  have rs : r ≠ s := fun h => three r v a b va vb hab rv ra (h ▸ sb)
  have ps : p ≠ s := fun h => three p u v a huv ua va pu (h ▸ sv) pa
  have := hG p s q r ps (base_adj u.2 pu qu pq) (base_adj a.2 pa ra pr) (base_adj b.2 sb qb qs.symm)
    (base_adj v.2 sv rv rs.symm)
  exact three q u v b huv ub vb qu (this ▸ rv) qb

end

/-! ### Flat families -/

theorem Flat.thin (h : Flat x) : Thin (orthGraph x) := fun _ _ _ _ huv a b c d => one_normal h.ks huv a b c d

/-- There are ten rays in two bases. -/
theorem Flat.ten (h : Flat x) : (univ.filter fun v => mul (orthGraph x) v = 2).card = 10 := by
  have e1 : ∑ v, mul (orthGraph x) v = 39 := by
    have := sum_mul (G := orthGraph x) fun _ => 1
    simp only [mul_one] at this
    rw [this, sum_congr rfl fun t ht => (card_eq_sum_ones t).symm.trans (base_card ht), sum_const, h.thirteen]; rfl
  have e2 : ∑ v, mul (orthGraph x) v = ∑ v : V, (1 + if mul (orthGraph x) v = 2 then 1 else 0) := by
    refine sum_congr rfl fun v _ => ?_
    rcases h.once_or_twice v with h | h <;> simp [h]
  rw [sum_add_distrib, ← card_eq_sum_ones, card_univ, h.order, ← card_filter, e1] at e2
  omega

theorem Flat.degree (h : Flat x) (t : Bas (orthGraph x)) :
    (bg (orthGraph x)).degree t = (t.1.filter fun v => mul (orthGraph x) v = 2).card :=
  degree_eq h.thin h.once_or_twice t

theorem Flat.le_three (h : Flat x) (t : Bas (orthGraph x)) : (bg (orthGraph x)).degree t ≤ 3 := by
  rw [h.degree, ← base_card t.2]; exact card_filter_le _ _

theorem Flat.card_bas (h : Flat x) : Fintype.card (Bas (orthGraph x)) = 13 := by
  rw [Fintype.card_coe, h.thirteen]

/-- **The graph has ten edges.** -/
theorem Flat.sum_degree (h : Flat x) : ∑ t, (bg (orthGraph x)).degree t = 20 := by
  have e1 := sum_mul (G := orthGraph x) fun v => if mul (orthGraph x) v = 2 then 1 else 0
  have e2 : ∑ v, mul (orthGraph x) v * (if mul (orthGraph x) v = 2 then 1 else 0) = 20 := by
    have : ∀ v, mul (orthGraph x) v * (if mul (orthGraph x) v = 2 then 1 else 0) =
        2 * if mul (orthGraph x) v = 2 then 1 else 0 := fun v => by split_ifs with h <;> simp [h]
    rw [sum_congr rfl fun v _ => this v, ← mul_sum, ← card_filter, h.ten]; rfl
  rw [e2] at e1
  have e3 : ∀ t : Bas (orthGraph x), (bg (orthGraph x)).degree t =
      (fun s : Finset V => ∑ v ∈ s, if mul (orthGraph x) v = 2 then 1 else 0) t.1 := fun t => by
    rw [h.degree, card_filter]
  rw [e1]
  calc ∑ t, (bg (orthGraph x)).degree t = ∑ t : Bas (orthGraph x),
        (fun s : Finset V => ∑ v ∈ s, if mul (orthGraph x) v = 2 then 1 else 0) t.1 :=
        Fintype.sum_congr _ _ e3
    _ = _ := by
        have := sum_coe_sort (bases (orthGraph x))
          fun s : Finset V => ∑ v ∈ s, if mul (orthGraph x) v = 2 then 1 else 0
        convert this

theorem Flat.full_iff (h : Flat x) (t : Bas (orthGraph x)) :
    (bg (orthGraph x)).degree t = 3 ↔ Full (orthGraph x) t.1 := by
  rw [h.degree, ← base_card t.2, card_filter_eq_iff]; rfl

theorem Flat.loose_iff (h : Flat x) (t : Bas (orthGraph x)) :
    (bg (orthGraph x)).degree t = 0 ↔ Loose (orthGraph x) t.1 := by
  rw [h.degree, card_eq_zero, filter_eq_empty_iff]
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  have := h.once_or_twice v; omega

theorem Flat.numLoose (h : Flat x) : numLoose (bg (orthGraph x)) =
    ((bases (orthGraph x)).filter fun t => Loose (orthGraph x) t).card := by
  unfold LooseFull.numLoose
  refine card_bij (fun t _ => t.1) ?_ (fun _ _ _ _ => Subtype.ext) ?_
  · intro t ht
    exact mem_filter.2 ⟨t.2, (h.loose_iff t).1 (mem_filter.1 ht).2⟩
  · intro t ht
    rw [mem_filter] at ht
    exact ⟨⟨t, ht.1⟩, mem_filter.2 ⟨mem_univ _, (h.loose_iff ⟨t, ht.1⟩).2 ht.2⟩, rfl⟩

/-- **A flat family is ray-critical** (094b, from 087g): every ray deletion costs a base. -/
theorem Flat.critical (h : Flat x) (H : ThirteenBases) : RayCritical x := by
  refine ⟨h.ks, fun q => ?_⟩
  let y : {w // w ≠ q} → E := fun w => x w
  have hno : ¬IsKS y := by
    intro hy
    have h1 := H y hy ((Fintype.card_subtype_le _).trans h.order.le)
    have h2 : (bases (orthGraph y)).card ≤ ((bases (orthGraph x)).filter fun t => q ∉ t).card := by
      refine card_le_card_of_injOn (fun t => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_
      · intro t ht
        rw [mem_coe] at ht
        rw [mem_coe, mem_filter]
        refine ⟨SimpleGraph.mem_cliqueFinset_iff.2 ⟨?_, by rw [card_map, base_card ht]⟩, ?_⟩
        · intro a ha b hb hab
          rw [mem_coe, mem_map] at ha hb
          obtain ⟨a', ha, rfl⟩ := ha
          obtain ⟨b', hb, rfl⟩ := hb
          exact ⟨hab, (base_adj ht ha hb fun e => hab (congrArg _ e)).2⟩
        · rw [mem_map]; rintro ⟨a, -, e⟩; exact a.2 e
      · intro s _ t _ e; exact map_injective _ e
    have h3 := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => q ∈ t
    rw [h.thirteen, ← mul_eq] at h3
    have := h.once_or_twice q
    omega
  have : ∃ c : Set {w // w ≠ q}, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪y v, y w⟫_ℝ ≠ 0) ∧
      ¬∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪y u, y v⟫_ℝ = 0 ∧ ⟪y u, y w⟫_ℝ = 0 ∧ ⟪y v, y w⟫_ℝ = 0 ∧
        u ∉ c ∧ v ∉ c ∧ w ∉ c := by
    by_contra hc; push Not at hc
    refine hno ⟨fun v => h.ks.ne_zero v, fun v w hvw => h.ks.not_parallel v w fun e => hvw (Subtype.ext e), fun c h1 => ?_⟩
    obtain ⟨u, v, w, h⟩ := hc c h1
    exact ⟨u, v, w, h⟩
  obtain ⟨c, h1, h2⟩ := this
  refine ⟨Subtype.val '' c, ?_, ?_, ?_⟩
  · rintro ⟨w, -, e⟩; exact w.2 e
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact h1 v hv w hw (fun e => hvw.1 (congrArg _ e)) hvw.2
  · intro t ht hq
    by_contra hno
    push Not at hno
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 (base_card (G := orthGraph x) ht)
    have ma : a ∈ ({a, b, d} : Finset V) := by simp
    have mb : b ∈ ({a, b, d} : Finset V) := by simp
    have md : d ∈ ({a, b, d} : Finset V) := by simp
    refine h2 ⟨⟨a, fun e => hq (e ▸ ma)⟩, ⟨b, fun e => hq (e ▸ mb)⟩, ⟨d, fun e => hq (e ▸ md)⟩,
      fun e => ab (congrArg Subtype.val e), fun e => ad (congrArg Subtype.val e),
      fun e => bd (congrArg Subtype.val e), (base_adj ht ma mb ab).2, (base_adj ht ma md ad).2,
      (base_adj ht mb md bd).2, fun m => hno a ma ⟨_, m, rfl⟩, fun m => hno b mb ⟨_, m, rfl⟩,
      fun m => hno d md ⟨_, m, rfl⟩⟩

/-- **A private ray has an extra neighbour.** -/
theorem private_extra (h : RayCritical x) {z : V} (hz : mul (orthGraph x) z = 1) :
    1 ≤ extraDeg (orthGraph x) z := by
  by_contra h0
  have h0 : ∀ y, ¬Extra (orthGraph x) z y := by
    have : extraDeg (orthGraph x) z = 0 := by omega
    intro y hy
    exact filter_eq_empty_iff.1 (card_eq_zero.1 this) (mem_univ y) hy
  obtain ⟨c, hzc, hind, hcov⟩ := h.needed z
  rw [mul_eq] at hz
  obtain ⟨t, ht⟩ := card_eq_one.1 hz
  have mt : t ∈ bases (orthGraph x) ∧ z ∈ t := mem_filter.1 (ht ▸ mem_singleton_self _)
  have only : ∀ s ∈ bases (orthGraph x), z ∈ s → s = t := fun s h1 h2 => by
    have : s ∈ (bases (orthGraph x)).filter fun t => z ∈ t := mem_filter.2 ⟨h1, h2⟩
    rw [ht] at this; exact mem_singleton.1 this
  have fin : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj v w) →
      (∀ s ∈ bases (orthGraph x), ∃ v ∈ s, v ∈ c) → False := by
    intro c h1 h2
    obtain ⟨u, v, w, uv, uw, vw, a, b, d, hu, hv, hw⟩ := h.ks.uncolourable c fun v hv w hw hne h0 =>
      h1 v hv w hw ⟨hne, h0⟩
    obtain ⟨y, hy, hyc⟩ := h2 {u, v, w} (SimpleGraph.mem_cliqueFinset_iff.2
      (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, a⟩, ⟨uw, b⟩, ⟨vw, d⟩⟩))
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hu hyc
    · exact hv hyc
    · exact hw hyc
  by_cases hit : ∃ v ∈ t, v ∈ c
  · exact fin c hind fun s hs => by
      by_cases hzs : z ∈ s
      · rw [only s hs hzs]; exact hit
      · exact hcov s hs hzs
  · push Not at hit
    have nz : ∀ v ∈ c, ¬(orthGraph x).Adj z v := by
      intro v hv hzv
      refine h0 v ⟨hzv, ?_⟩
      rintro ⟨s, hs, z1, v1⟩
      exact hit v (only s hs z1 ▸ v1) hv
    refine fin (insert z c) ?_ fun s hs => ?_
    · rintro v (rfl | hv) w (rfl | hw)
      · exact fun h => h.1 rfl
      · exact nz w hw
      · exact fun h => nz v hv h.symm
      · exact hind v hv w hw
    · by_cases hzs : z ∈ s
      · exact ⟨z, hzs, Or.inl rfl⟩
      · obtain ⟨v, hv, hc⟩ := hcov s hs hzs; exact ⟨v, hv, Or.inr hc⟩

end LooseFull
