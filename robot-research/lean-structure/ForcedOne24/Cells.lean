import ForcedOne24.Perp

/-! # At most four intersections (math-model 057zzf, section 3)

These counts are not used in the proof of the theorem: they show that the starting graphs of `perpendicular_zeros.cpp` (its list of 47) cover every pattern
`Crossed`, so that `CrossedSearch` is what the program checks. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates ClosedNeighbourhood

namespace ForcedOne24

variable {V : Type} {x : V → E} {v w a b c d y z : V} {t : Finset V}

/-- The ends of the marks at `a` and `b`: the rays of these bases other than `a`, `b`. -/
def ends (x : V → E) (v a b : V) : Set V := {z | ∃ t, (t ∈ marks x v a ∨ t ∈ marks x v b) ∧ z ∈ t ∧ z ≠ a ∧ z ≠ b}

theorem Crossed.differ (hx : IsRays x) (C : Crossed x v w a b c d) : v ≠ w ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
    b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have n := fun {p q} => hx.ne_of_orth (v := p) (w := q)
  refine ⟨n C.vw, n C.va, n C.vb, ?_, ?_, ?_, ?_, n C.wc, n C.wd, n C.ab, ?_, ?_, ?_, ?_, n C.cd⟩
  · rintro rfl; exact C.new d ⟨C.cd, C.wd⟩
  · rintro rfl; exact C.new c ⟨orth_symm C.cd, C.wc⟩
  · rintro rfl; exact C.new b ⟨C.vb, C.ab⟩
  · rintro rfl; exact C.new a ⟨C.va, orth_symm C.ab⟩
  · rintro rfl; exact C.new _ ⟨C.va, C.wc⟩
  · rintro rfl; exact C.new _ ⟨C.va, C.wd⟩
  · rintro rfl; exact C.new _ ⟨C.vb, C.wc⟩
  · rintro rfl; exact C.new _ ⟨C.vb, C.wd⟩

/-- The label of an end. -/
theorem end_label (hz : z ∈ ends x v a b) : ∃ t h, (h = a ∨ h = b) ∧ Exchange.IsBase x t ∧ h ∈ t ∧ v ∉ t ∧ z ∈ t ∧ Orth x h z ∧ z ≠ a ∧ z ≠ b := by
  obtain ⟨t, ⟨ht, h1, h2⟩ | ⟨ht, h1, h2⟩, hz, za, zb⟩ := hz
  · exact ⟨t, a, Or.inl rfl, ht, h1, h2, hz, orth_in ht h1 hz (Ne.symm za), za, zb⟩
  · exact ⟨t, b, Or.inr rfl, ht, h1, h2, hz, orth_in ht h1 hz (Ne.symm zb), za, zb⟩

/-- No label of the first pair is at a right angle to a label of the second. -/
theorem Crossed.labels_apart (hx : IsRays x) (C : Crossed x v w a b c d) {h k : V} (hh : h = a ∨ h = b) (hk : k = c ∨ k = d) : ¬Orth x h k := by
  intro o
  have D := C.differ hx
  have vh : Orth x v h := by rcases hh with rfl | rfl; exacts [C.va, C.vb]
  have wk : Orth x w k := by rcases hk with rfl | rfl; exacts [C.wc, C.wd]
  have wh : w ≠ h := by rcases hh with rfl | rfl; exacts [D.2.2.2.2.2.1, D.2.2.2.2.2.2.1]
  have vk : v ≠ k := by rcases hk with rfl | rfl; exacts [D.2.2.2.1, D.2.2.2.2.1]
  exact vk (common_unique hx wh C.vw vh (orth_symm wk) (orth_symm o))

theorem Crossed.end_out (hx : IsRays x) (C : Crossed x v w a b c d) (hz : z ∈ ends x v a b) : z ≠ v ∧ z ≠ w ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
  obtain ⟨t, h, hh, ht, -, hv, hzt, o, za, zb⟩ := end_label hz
  have vh : Orth x v h := by rcases hh with rfl | rfl; exacts [C.va, C.vb]
  refine ⟨fun e => hv (e ▸ hzt), ?_, za, zb, ?_, ?_⟩
  · rintro rfl; exact C.new h ⟨vh, orth_symm o⟩
  · rintro rfl; exact C.labels_apart hx hh (Or.inl rfl) o
  · rintro rfl; exact C.labels_apart hx hh (Or.inr rfl) o

/-- **No mark contains two cell vertices.** -/
theorem Crossed.one_cell (hx : IsRays x) (C : Crossed x v w a b c d) (ht : t ∈ marks x v a ∨ t ∈ marks x v b) (hy : y ∈ t) (hz : z ∈ t)
    (y1 : y ∈ ends x v a b) (z1 : z ∈ ends x v a b) (y2 : y ∈ ends x w c d) (z2 : z ∈ ends x w c d) : y = z := by
  by_contra hyz
  obtain ⟨h, hh, hb, hht⟩ : ∃ h, (h = a ∨ h = b) ∧ Exchange.IsBase x t ∧ h ∈ t := by
    rcases ht with k | k; exacts [⟨a, Or.inl rfl, k.1, k.2.1⟩, ⟨b, Or.inr rfl, k.1, k.2.1⟩]
  have yh : h ≠ y := by have := C.end_out hx y1; rcases hh with rfl | rfl; exacts [this.2.2.1.symm, this.2.2.2.1.symm]
  have zh : h ≠ z := by have := C.end_out hx z1; rcases hh with rfl | rfl; exacts [this.2.2.1.symm, this.2.2.2.1.symm]
  have vh : Orth x v h := by rcases hh with rfl | rfl; exacts [C.va, C.vb]
  have hy' := orth_in hb hht hy yh
  have hz' := orth_in hb hht hz zh
  have yz := orth_in hb hy hz hyz
  obtain ⟨-, k, hk, -, -, -, -, ky, -, -⟩ := end_label y2
  obtain ⟨-, l, hl, -, -, -, -, lz, -, -⟩ := end_label z2
  have wk : ∀ {k}, k = c ∨ k = d → Orth x w k := by rintro k (rfl | rfl); exacts [C.wc, C.wd]
  have act : ∀ {y}, y ∈ ends x v a b → y ∈ active x w := by
    intro y hy
    have o := C.end_out hx hy
    refine ⟨o.2.1, fun k => ?_⟩
    rcases C.nbW y k with e | e | e
    exacts [o.1 e, o.2.2.2.2.1 e, o.2.2.2.2.2 e]
  by_cases kl : k = l
  · subst kl
    obtain rfl := third_unique hx yz hy' hz' ky lz
    exact C.new h ⟨vh, wk hk⟩
  · have okl : Orth x k l := by
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      exacts [absurd rfl kl, C.cd, orth_symm C.cd, absurd rfl kl]
    exact contacts_not_orth hx (wk hk) (wk hl) okl ⟨act y1, ky⟩ ⟨act z1, lz⟩ yz

/-- **At most four cell vertices**: at most one for each pair of labels. -/
theorem Crossed.cells [Finite V] (hx : IsRays x) (C : Crossed x v w a b c d) : (ends x v a b ∩ ends x w c d).ncard ≤ 4 := by
  classical
  have D := C.differ hx
  have row : ∀ {v a b z}, z ∈ ends x v a b → ((if Orth x a z then a else b) = a ∨ (if Orth x a z then a else b) = b) ∧ Orth x (if Orth x a z then a else b) z := by
    intro v a b z hz
    obtain ⟨-, h, hh, -, -, -, -, o, -, -⟩ := end_label hz
    split_ifs with k
    · exact ⟨Or.inl rfl, k⟩
    · rcases hh with rfl | rfl
      exacts [absurd o k, ⟨Or.inr rfl, o⟩]
  have k := Set.ncard_le_ncard_of_injOn (s := ends x v a b ∩ ends x w c d) (t := (({a, b} : Finset V) ×ˢ ({c, d} : Finset V) : Finset (V × V)))
    (fun z => (if Orth x a z then a else b, if Orth x c z then c else d)) (by
      rintro z ⟨h1, h2⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨(row h1).1, (row h2).1⟩) (by
      rintro y ⟨y1, y2⟩ z ⟨z1, z2⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨r1, r2⟩ := row y1; obtain ⟨-, r3⟩ := row z1
      obtain ⟨s1, s2⟩ := row y2; obtain ⟨-, s3⟩ := row z2
      rw [← e1] at r3; rw [← e2] at s3
      refine common_unique hx ?_ (orth_symm r2) (orth_symm s2) (orth_symm r3) (orth_symm s3)
      intro e
      have h1 : Orth x v (if Orth x a y then a else b) := by rcases r1 with k | k <;> rw [k]; exacts [C.va, C.vb]
      have h2 : Orth x w (if Orth x c y then c else d) := by rcases s1 with k | k <;> rw [k]; exacts [C.wc, C.wd]
      exact C.new _ ⟨h1, e ▸ h2⟩) (Set.toFinite _)
  refine k.trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_pair D.2.2.2.2.2.2.2.2.2.1, Finset.card_pair D.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- **The marks at `a`, `b` form a matching**: their ends are `2 L` different rays. -/
theorem Crossed.ends_card [Fintype V] (hx : IsRays x) (C : Crossed x v w a b c d) :
    (ends x v a b).ncard = 2 * ((marks x v a).ncard + (marks x v b).ncard) := by
  classical
  let L : Finset (Finset V) := Finset.univ.filter fun t => t ∈ marks x v a ∨ t ∈ marks x v b
  have mL : ∀ {t}, t ∈ L ↔ t ∈ marks x v a ∨ t ∈ marks x v b := fun {t} => by simp [L]
  have ab := hx.ne_of_orth C.ab
  have notboth : ∀ t, Exchange.IsBase x t → v ∉ t → a ∈ t → b ∉ t := by
    intro t ht hv ha hb
    obtain ⟨p, q, ap, aq, pq, hp, hq, all⟩ := base_at ht ha
    rcases (all b).1 hb with e | e | e
    · exact ab e.symm
    · subst e; exact hv (third_unique hx C.ab (orth_symm aq) (orth_symm pq) C.va C.vb ▸ hq)
    · subst e; exact hv (third_unique hx C.ab (orth_symm ap) pq C.va C.vb ▸ hp)
  have cL : L.card = (marks x v a).ncard + (marks x v b).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
    · congr 1; ext t; exact mL
    · exact Set.disjoint_left.2 fun t h1 h2 => notboth t h1.1 h1.2.2 h1.2.1 h2.2.1
  have e : ends x v a b = (L.biUnion fun t => (t.erase a).erase b : Finset V) := by
    ext z
    simp only [ends, Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, mL, exists_prop]
    exact ⟨fun ⟨t, h, h1, h2, h3⟩ => ⟨t, h, h3, h2, h1⟩, fun ⟨t, h, h3, h2, h1⟩ => ⟨t, h, h1, h2, h3⟩⟩
  rw [e, Set.ncard_coe_finset, Finset.card_biUnion, Finset.sum_const_nat (m := 2), cL, mul_comm]
  · intro t ht
    rcases mL.1 ht with k | k
    · rw [Finset.erase_eq_of_notMem (fun h => notboth t k.1 k.2.2 k.2.1 (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem k.2.1, k.1.card_eq]
    · rw [Finset.erase_eq_of_notMem (a := a) (fun h => notboth t k.1 k.2.2 h k.2.1), Finset.card_erase_of_mem k.2.1, k.1.card_eq]
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun z h1 h2 => hst ?_
    simp only [Finset.mem_erase] at h1 h2
    have lab : ∀ {t}, t ∈ L → z ∈ t → ∃ h, (h = a ∨ h = b) ∧ Exchange.IsBase x t ∧ h ∈ t ∧ v ∉ t ∧ Orth x h z ∧ h ≠ z := by
      intro t ht hz
      rcases mL.1 ht with k | k
      exacts [⟨a, Or.inl rfl, k.1, k.2.1, k.2.2, orth_in k.1 k.2.1 hz (Ne.symm h1.2.1), Ne.symm h1.2.1⟩,
        ⟨b, Or.inr rfl, k.1, k.2.1, k.2.2, orth_in k.1 k.2.1 hz (Ne.symm h1.1), Ne.symm h1.1⟩]
    obtain ⟨h, hh, sb, hhs, vs, o, hz⟩ := lab hs h1.2.2
    obtain ⟨k, hk, tb, hkt, vt, o', kz⟩ := lab ht h2.2.2
    have ohk : ∀ {h k}, h = a ∨ h = b → k = a ∨ k = b → h ≠ k → Orth x v h ∧ Orth x v k := by
      rintro h k (rfl | rfl) (rfl | rfl) -
      exacts [⟨C.va, C.va⟩, ⟨C.va, C.vb⟩, ⟨C.vb, C.va⟩, ⟨C.vb, C.vb⟩]
    by_cases hk' : h = k
    · subst hk'
      obtain ⟨p, q, hp, hq, pq, -, -, all⟩ := base_at sb hhs
      obtain ⟨p', q', hp', hq', pq', -, -, all'⟩ := base_at tb hkt
      have third : ∀ {p q p' q'}, Orth x h p → Orth x h q → Orth x p q → Orth x h p' → Orth x h q' → Orth x p' q' → z = p → z = p' → q = q' := by
        rintro p q p' q' a1 a2 a3 b1 b2 b3 rfl rfl
        exact third_unique hx a1 (orth_symm a2) (orth_symm a3) (orth_symm b2) (orth_symm b3)
      ext y
      rw [all, all']
      rcases ((all z).1 h1.2.2).resolve_left (Ne.symm hz) with e | e <;> rcases ((all' z).1 h2.2.2).resolve_left (Ne.symm hz) with e' | e'
      · have := third hp hq pq hp' hq' pq' e e'; subst e; subst this; rw [← e']
      · have := third hp hq pq hq' hp' (orth_symm pq') e e'; subst e; subst this; rw [← e']; tauto
      · have := third hq hp (orth_symm pq) hp' hq' pq' e e'; subst e; subst this; rw [← e']; tauto
      · have := third hq hp (orth_symm pq) hq' hp' (orth_symm pq') e e'; subst e; subst this; rw [← e']
    · obtain ⟨v1, v2⟩ := ohk hh hk hk'
      exact absurd (common_unique hx hk' v1 v2 (orth_symm o) (orth_symm o')) fun e => vs (e ▸ h1.2.2)

/-- **057zzf, section 3.**  With `L` marks at `a, b`, `R` marks at `c, d` and `I` rays that belong to both: `L, R ≥ 4`, `2 (L + R) - I ≤ 16`, `I ≤ 4`, and no
mark contains two of the `I` rays. -/
theorem Crossed.counts [Fintype V] (hx : IsRays x) (hn : Fintype.card V = 22) (C : Crossed x v w a b c d) :
    4 ≤ (marks x v a).ncard + (marks x v b).ncard ∧ 4 ≤ (marks x w c).ncard + (marks x w d).ncard ∧
      2 * (((marks x v a).ncard + (marks x v b).ncard) + ((marks x w c).ncard + (marks x w d).ncard)) ≤ 16 + (ends x v a b ∩ ends x w c d).ncard ∧
      (ends x v a b ∩ ends x w c d).ncard ≤ 4 ∧
      (∀ t, t ∈ marks x v a ∨ t ∈ marks x v b ∨ t ∈ marks x w c ∨ t ∈ marks x w d → ∀ y ∈ t, ∀ z ∈ t,
        y ∈ ends x v a b ∩ ends x w c d → z ∈ ends x v a b ∩ ends x w c d → y = z) := by
  classical
  refine ⟨C.four, C.four', ?_, C.cells hx, fun t ht y hy z hz h1 h2 => ?_⟩
  · have k := Set.ncard_union_add_ncard_inter (ends x v a b) (ends x w c d)
    rw [C.ends_card hx, C.symm.ends_card hx] at k
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := C.differ hx
    have sub : ends x v a b ∪ ends x w c d ⊆ ((({v, w, a, b, c, d} : Finset V)ᶜ : Finset V) : Set V) := by
      rintro z (hz | hz)
      · have := C.end_out hx hz
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto
      · have := C.symm.end_out hx hz
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; tauto
    have k2 := Set.ncard_le_ncard sub (Set.toFinite _)
    have c6 : ({v, w, a, b, c, d} : Finset V).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d15] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;> tauto
    rw [Set.ncard_coe_finset, Finset.card_compl, hn, c6] at k2
    omega
  · rcases ht with ht | ht | ht | ht
    exacts [C.one_cell hx (Or.inl ht) hy hz h1.1 h2.1 h1.2 h2.2, C.one_cell hx (Or.inr ht) hy hz h1.1 h2.1 h1.2 h2.2,
      C.symm.one_cell hx (Or.inl ht) hy hz h1.2 h2.2 h1.1 h2.1, C.symm.one_cell hx (Or.inr ht) hy hz h1.2 h2.2 h1.1 h2.1]

end ForcedOne24
