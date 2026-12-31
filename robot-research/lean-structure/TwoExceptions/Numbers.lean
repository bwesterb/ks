import TwoExceptions.Interface

/-! # The numbers of section 1: `2q = m - 3 + e`, `T = k + q + 1`, `2p ≤ m - 3`, `k ≥ 3`.  Graphs only, any finite size -/

open OneFailure

namespace TwoExceptions

open UnreachedComponent

variable {V : Type} {G : SimpleGraph V} {S O : Set V} {F : Fin 3 → V} {μ β : V → V}

/-- The bases inside `R` (`k` of them). -/
def basesR (G : SimpleGraph V) (O : Set V) : Set (Finset V) := {t | G.IsNClique 3 t ∧ ∀ a ∈ t, a ∉ O}

/-- The members of pairs (`2q` of them). -/
def paired (O : Set V) (μ : V → V) : Set V := {v | v ∈ O ∧ μ v ≠ v}

/-- The axes with a partner (`e` of them). -/
def pairedAxes (F : Fin 3 → V) (μ : V → V) : Set (Fin 3) := {i | μ (F i) ≠ F i}

/-- The rays of `R` in no base inside `R` (`p` of them). -/
def looseRays (G : SimpleGraph V) (O : Set V) : Set V := {r | r ∉ O ∧ ∀ y z, y ∉ O → z ∉ O → ¬Base G r y z}

section
variable (C : Sides G S O F μ β)
include C

theorem Sides.F_inj : Function.Injective F := fun i j e => by by_contra hij; exact (C.one.base i j hij).ne e

/-- Every base with a ray in `O` is `F` or a pair with its normal. -/
theorem Sides.base_out {v p q : V} (hv : v ∈ O) (hb : Base G v p q) : (∀ i, F i = v ∨ F i = p ∨ F i = q) ∨ (μ v ≠ v ∧ ((p = β v ∧ q = μ v) ∨ (q = β v ∧ p = μ v))) := by
  have key : ∀ {p q}, Base G v p q → p ∈ S → μ v ≠ v ∧ p = β v ∧ q = μ v := fun {p q} hb hp => by
    have e := (C.label v hv).2.2.2 p (C.sel p hp) hb.1
    have hq : q ∈ O := by
      by_contra hq
      exact hb.2.2.ne (e.trans ((C.label v hv).2.2.2 q hq hb.2.1).symm)
    have e' := (C.label q hq).2.2.2 p (C.sel p hp) hb.2.2.symm
    have := C.pair hv hq hb.2.1 (e.symm.trans e')
    exact ⟨this ▸ hb.2.1.ne', e, this.symm⟩
  rcases C.one.met v p q hb with m | m | m | m
  · exact absurd hv (C.sel v m)
  · obtain ⟨k1, k2, k3⟩ := key hb m; exact Or.inr ⟨k1, Or.inl ⟨k2, k3⟩⟩
  · obtain ⟨k1, k2, k3⟩ := key ⟨hb.2.1, hb.1, hb.2.2.symm⟩ m; exact Or.inr ⟨k1, Or.inr ⟨k2, k3⟩⟩
  · exact Or.inl m

/-- **Every repair is blocked exactly when the graph has no colouring.** -/
theorem Sides.blocked_iff : Blocked G O F μ β ↔ ¬∃ c, ColoursOn G Set.univ c := by
  have FO : ∀ i, F i ∈ O := fun i => C.outer.axes ⟨i, rfl⟩
  constructor
  · rintro B ⟨c, hc⟩
    have hR : ColoursOn G Oᶜ (c ∩ Oᶜ) := hc.mono (Set.subset_univ _)
    obtain ⟨v, hv, w, hw, a⟩ := B _ hR (c ∩ O) Set.inter_subset_right (fun t ht k => hc.indep _ ht.1 _ k.1 (C.label t ht.2).2.2.1) (by
        rcases hc.meets _ trivial _ trivial _ trivial ⟨C.one.base 0 1 (by decide), C.one.base 0 2 (by decide), C.one.base 1 2 (by decide)⟩ with k | k | k
        exacts [⟨0, k, FO 0⟩, ⟨1, k, FO 1⟩, ⟨2, k, FO 2⟩]) fun v hv n h0 => by
      have h1 := (C.label _ (C.outer.maps v hv)).2.2.1
      rw [C.mate v hv] at h1
      rcases hc.meets v trivial (μ v) trivial (β v) trivial ⟨C.outer.adj v hv n, (C.label v hv).2.2.1, h1⟩ with k | k | k
      exacts [Or.inl ⟨k, hv⟩, Or.inr ⟨k, C.outer.maps v hv⟩, absurd ⟨k, (C.label v hv).2.1⟩ h0]
    exact hc.indep v hv.1 w hw.1 a
  · intro hno c hc T hT h0 ⟨i, hi⟩ hp
    by_contra hn
    push Not at hn
    have cross : ∀ v ∈ c, ∀ w ∈ T, ¬G.Adj w v := fun v hv w hw a => h0 w hw ((C.label w (hT hw)).2.2.2 v (hc.sub hv) a ▸ hv)
    have key : ∀ {v p q}, v ∈ O → Base G v p q → v ∈ c ∪ T ∨ p ∈ c ∪ T ∨ q ∈ c ∪ T := fun {v p q} hv hb => by
      rcases C.base_out hv hb with m | ⟨m, k⟩
      · rcases m i with e | e | e <;> rw [e] at hi
        exacts [Or.inl (Or.inr hi), Or.inr (Or.inl (Or.inr hi)), Or.inr (Or.inr (Or.inr hi))]
      · by_cases b : β v ∈ c
        · rcases k with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [Or.inr (Or.inl (Or.inl b)), Or.inr (Or.inr (Or.inl b))]
        · rcases hp v hv m b with l | l
          · exact Or.inl (Or.inr l)
          · rcases k with ⟨-, rfl⟩ | ⟨-, rfl⟩
            exacts [Or.inr (Or.inr (Or.inr l)), Or.inr (Or.inl (Or.inr l))]
    refine hno ⟨c ∪ T, Set.subset_univ _, ?_, fun a _ b _ d _ hb => ?_⟩
    · rintro v (hv | hv) w (hw | hw) a
      exacts [hc.indep v hv w hw a, cross v hv w hw a.symm, cross w hw v hv a, hn v hv w hw a]
    · by_cases ha : a ∈ O
      · exact key ha hb
      by_cases hb' : b ∈ O
      · have := key hb' ⟨hb.1.symm, hb.2.2, hb.2.1⟩; tauto
      by_cases hd : d ∈ O
      · have := key hd ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩; tauto
      rcases hc.meets a ha b hb' d hd hb with k | k | k
      exacts [Or.inl (Or.inl k), Or.inr (Or.inl (Or.inl k)), Or.inr (Or.inr (Or.inl k))]

variable [Finite V]

/-- **`2q = m - 3 + e`**. -/
theorem Sides.count_pairs : (paired O μ).ncard + 3 = O.ncard + (pairedAxes F μ).ncard := by
  classical
  have e1 : O = paired O μ ∪ (F '' (pairedAxes F μ)ᶜ) := by
    ext v; constructor
    · intro hv
      by_cases n : μ v = v
      · right
        have : v ∈ Set.range F := by by_contra h; exact C.outer.mate v hv h n
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, fun k => k n, rfl⟩
      · exact Or.inl ⟨hv, n⟩
    · rintro (hv | ⟨i, -, rfl⟩)
      exacts [hv.1, C.outer.axes ⟨i, rfl⟩]
  have d : Disjoint (paired O μ) (F '' (pairedAxes F μ)ᶜ) := Set.disjoint_left.2 fun v hv ⟨i, hi, e⟩ => hi (by rw [pairedAxes, Set.mem_ofPred_eq, e]; exact hv.2)
  have h1 := congrArg Set.ncard e1
  rw [Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ C.F_inj] at h1
  have h2 := Set.ncard_add_ncard_compl (pairedAxes F μ)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

/-- **`T = k + q + 1`**: the bases are `F`, those inside `R`, and the pairs with their normals. -/
theorem Sides.count_bases : 2 * (triangles G).ncard = 2 * (basesR G O).ncard + (paired O μ).ncard + 2 := by
  classical
  let f : V → Finset V := fun v => {v, μ v, β v}
  have cl : ∀ {t : Finset V}, G.IsNClique 3 t ↔ ∃ a b c, Base G a b c ∧ t = {a, b, c} := fun {t} => by
    rw [SimpleGraph.is3Clique_iff]
    exact ⟨fun ⟨a, b, c, h1, h2, h3, e⟩ => ⟨a, b, c, ⟨h1, h2, h3⟩, e⟩, fun ⟨a, b, c, ⟨h1, h2, h3⟩, e⟩ => ⟨a, b, c, h1, h2, h3, e⟩⟩
  have bF : Base G (F 0) (F 1) (F 2) := ⟨C.one.base 0 1 (by decide), C.one.base 0 2 (by decide), C.one.base 1 2 (by decide)⟩
  have bf : ∀ v ∈ paired O μ, Base G v (μ v) (β v) := fun v hv => by
    have h1 := (C.label _ (C.outer.maps v hv.1)).2.2.1
    rw [C.mate v hv.1] at h1
    exact ⟨C.outer.adj v hv.1 hv.2, (C.label v hv.1).2.2.1, h1⟩
  have all : triangles G = insert {F 0, F 1, F 2} (basesR G O ∪ f '' paired O μ) := by
    ext t; constructor
    · intro ht
      by_cases hR : ∀ a ∈ t, a ∉ O
      · exact Or.inr (Or.inl ⟨ht, hR⟩)
      push Not at hR
      obtain ⟨v, hvt, hv⟩ := hR
      obtain ⟨p, q, h1, h2, h3, e⟩ := TriangleRules.tri_mem ht hvt
      rcases C.base_out hv ⟨h1, h2, h3⟩ with m | ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · left
        have sub : ({F 0, F 1, F 2} : Finset V) ⊆ t := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [e]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hw with rfl | rfl | rfl
          exacts [m 0, m 1, m 2]
        refine (Finset.eq_of_subset_of_card_le sub ?_).symm
        rw [show t.card = 3 from ht.card_eq, (cl.2 ⟨_, _, _, bF, rfl⟩ : G.IsNClique 3 _).card_eq]
      · exact Or.inr (Or.inr ⟨v, ⟨hv, n⟩, by rw [e]; ext w; simp [f]; tauto⟩)
      · exact Or.inr (Or.inr ⟨v, ⟨hv, n⟩, by rw [e]⟩)
    · rintro (rfl | h | ⟨v, hv, rfl⟩)
      exacts [cl.2 ⟨_, _, _, bF, rfl⟩, h.1, cl.2 ⟨_, _, _, bf v hv, rfl⟩]
  have n1 : ({F 0, F 1, F 2} : Finset V) ∉ basesR G O ∪ f '' paired O μ := by
    rintro (h | ⟨v, hv, e⟩)
    · exact h.2 (F 0) (by simp) (C.outer.axes ⟨0, rfl⟩)
    · have : β v ∈ ({F 0, F 1, F 2} : Finset V) := e ▸ (by simp [f])
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with k | k | k <;> exact (C.label v hv.1).2.1 (k ▸ C.outer.axes ⟨_, rfl⟩)
  have d : Disjoint (basesR G O) (f '' paired O μ) := Set.disjoint_left.2 fun t ht ⟨v, hv, e⟩ => ht.2 v (e ▸ (by simp [f])) hv.1
  have two : (paired O μ).ncard = 2 * (f '' paired O μ).ncard := by
    have fin := Set.toFinite (paired O μ)
    have e1 : paired O μ = ↑fin.toFinset := by simp
    have e2 : f '' paired O μ = ↑(fin.toFinset.image f) := by simp
    rw [e2, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ fin]
    have fib : ∀ v ∈ fin.toFinset, (fin.toFinset.filter fun w => f w = f v) = {v, μ v} := fun v hv => by
      have hv := (Set.Finite.mem_toFinset fin).1 hv
      ext w
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, e⟩
        have : w ∈ f v := e ▸ (by simp [f])
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with k | k | k
        exacts [Or.inl k, Or.inr k, absurd (k ▸ hw.1) (C.label v hv.1).2.1]
      · rintro (rfl | rfl)
        · exact ⟨hv, rfl⟩
        · refine ⟨⟨C.outer.maps v hv.1, by rw [C.outer.inv v hv.1]; exact hv.2.symm⟩, ?_⟩
          simp only [f]; rw [C.outer.inv v hv.1, C.mate v hv.1, Finset.insert_comm]
    refine le_antisymm (Finset.card_le_mul_card_image _ 2 fun t ht => ?_) (Finset.mul_card_image_le_card _ 2 fun t ht => ?_)
    all_goals
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      rw [fib v hv, Finset.card_pair ((Set.Finite.mem_toFinset fin).1 hv).2.symm]
  rw [all, Set.ncard_insert_of_notMem n1 (Set.toFinite _), Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), two]
  ring

/-- **`2p ≤ m - 3`**: the new selected rays are normals of different pairs without an axis. -/
theorem Sides.count_loose : 2 * (looseRays G O).ncard + 3 ≤ O.ncard := by
  classical
  have ch : ∀ r : looseRays G O, ∃ v ∈ O, v ∉ Set.range F ∧ μ v ∉ Set.range F ∧ β v = r := fun r => (C.loose r r.2.1 r.2.2).2
  choose g g1 g2 g3 g4 using ch
  let P : Set V := Set.range g ∪ Set.range (fun r => μ (g r))
  have gi : Function.Injective g := fun a b e => Subtype.ext (by rw [← g4 a, ← g4 b, e])
  have mi : Function.Injective fun r => μ (g r) := fun a b e => gi (by rw [← C.outer.inv _ (g1 a), ← C.outer.inv _ (g1 b)]; exact congrArg μ e)
  have d : Disjoint (Set.range g) (Set.range fun r => μ (g r)) := Set.disjoint_left.2 fun v ⟨a, ha⟩ ⟨b, hb⟩ => by
    have hb : μ (g b) = v := hb
    have : a = b := Subtype.ext (by rw [← g4 a, ← g4 b, ha, ← hb, C.mate _ (g1 b)])
    subst this
    exact C.outer.mate _ (g1 a) (g2 a) (hb.trans ha.symm)
  have dF : Disjoint P (Set.range F) := Set.disjoint_left.2 fun v hv hF => by
    rcases hv with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [g2 a hF, g3 a hF]
  have sub : P ∪ Set.range F ⊆ O := by
    rintro v ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hF)
    exacts [g1 a, C.outer.maps _ (g1 a), C.outer.axes hF]
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_union_eq dF (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), ← Set.image_univ, ← Set.image_univ, ← Set.image_univ,
    Set.ncard_image_of_injective _ gi, Set.ncard_image_of_injective _ mi, Set.ncard_image_of_injective _ C.F_inj, Set.ncard_univ, Set.ncard_univ, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-- **`k ≥ 3`**: the blockers of the axes lie in three different bases inside `R`. -/
theorem Sides.three_bases : 3 ≤ (basesR G O).ncard := by
  classical
  choose y z hy hz hb using C.axes_in
  let g : Fin 3 → Finset V := fun i => {β (F i), y i, z i}
  have cl : ∀ i, G.IsNClique 3 (g i) := fun i => SimpleGraph.is3Clique_iff.2 ⟨_, _, _, (hb i).1, (hb i).2.1, (hb i).2.2, rfl⟩
  have hF : ∀ i, F i ∈ O := fun i => C.outer.axes ⟨i, rfl⟩
  have gi : Function.Injective g := fun i j e => by
    by_contra n
    have m1 : β (F i) ∈ g i := by simp [g]
    have m2 : β (F j) ∈ g i := by rw [e]; simp [g]
    exact C.one.indep _ (C.label _ (hF i)).1 _ (C.label _ (hF j)).1 ((cl i).isClique m1 m2 (C.axes_ne i j n))
  have sub : Set.range g ⊆ basesR G O := by
    rintro _ ⟨i, rfl⟩
    refine ⟨cl i, fun a ha => ?_⟩
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [(C.label _ (hF i)).2.1, hy i, hz i]
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rwa [← Set.image_univ, Set.ncard_image_of_injective _ gi, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this

/-- **The bounds of section 1** for `m ≥ 15`, `n ≤ 30`, `T ≤ 14`, with `|R| ≥ 8`: `|R| ≤ 15`, `m ≤ 22`, `q ≥ 6`, `3 ≤ k ≤ 7`, `2p ≤ 27 - |R|`. -/
theorem Sides.bounds (hn : Nat.card V ≤ 30) (hT : (triangles G).ncard ≤ 14) (h8 : 8 ≤ Oᶜ.ncard) (hm : 15 ≤ O.ncard) :
    Oᶜ.ncard ≤ 15 ∧ O.ncard ≤ 22 ∧ 12 ≤ (paired O μ).ncard ∧ 3 ≤ (basesR G O).ncard ∧ (basesR G O).ncard ≤ 7 ∧ 2 * (looseRays G O).ncard ≤ 27 - Oᶜ.ncard := by
  have h1 := C.count_pairs; have h2 := C.count_bases; have h3 := C.count_loose; have h4 := C.three_bases
  have h5 := Set.ncard_add_ncard_compl O
  omega

end

end TwoExceptions
