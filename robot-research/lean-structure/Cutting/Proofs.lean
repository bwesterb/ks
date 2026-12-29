import Cutting.Statement
import Exchange.Main
import BowTies.Space

/-!
# Proofs

First for any graph `G` and any family `F` of finite sets ("bases", which need not be triangles),
then the translation to rays.
-/

open scoped InnerProductSpace
open TriangleRules Exchange

namespace Cutting

/-! ### Any family of sets, any notion of allowed assignment -/

section Graph
variable {V : Type*}

/-- No two members of `c` are joined. -/
def Free (G : SimpleGraph V) (c : Set V) : Prop := ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b

/-- Every allowed assignment with `v` misses some member of `F`. -/
def ForcesG (Ok : Set V → Prop) (F : Set (Finset V)) (v : V) : Prop :=
  ∀ c, Ok c → v ∈ c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

theorem forces_off {Ok : Set V → Prop} {T : Set (Finset V)}
    (h : ∀ c, Ok c → ∃ t ∈ T, ∀ a ∈ t, a ∉ c) (v : V) : ForcesG Ok {t ∈ T | v ∉ t} v := by
  intro c hc hv
  obtain ⟨t, ht, hm⟩ := h c hc
  exact ⟨t, ⟨ht, fun hvt => hm v hvt hv⟩, hm⟩

theorem uncolourable_iff {Ok : Set V → Prop} {T : Set (Finset V)} {t : Finset V} (ht : t ∈ T) :
    (∀ c, Ok c → ∃ s ∈ T, ∀ a ∈ s, a ∉ c) ↔ ∀ v ∈ t, ForcesG Ok {s ∈ T | v ∉ s} v := by
  refine ⟨fun h v _ => forces_off h v, fun h c hc => ?_⟩
  by_cases hm : ∀ a ∈ t, a ∉ c
  · exact ⟨t, ht, hm⟩
  · push Not at hm
    obtain ⟨a, hat, hac⟩ := hm
    obtain ⟨s, hs, hsm⟩ := h a hat c hc hac
    exact ⟨s, hs.1, hsm⟩

theorem closed_drop {G : SimpleGraph V} {F F' : Set (Finset V)} {v : V}
    (hF : ForcesG (Free G) F v) (y : Finset V → V)
    (mem : ∀ B ∈ F', y B ∈ B) (hv : ∀ B ∈ F', v ≠ y B ∧ ¬G.Adj v (y B))
    (only : ∀ B ∈ F', ∀ t ∈ F, y B ∈ t → t ∈ F')
    (apart : ∀ B ∈ F', ∀ B' ∈ F', ¬G.Adj (y B) (y B'))
    (nb : ∀ B ∈ F', ∀ z, z ∉ B → G.Adj (y B) z → G.Adj v z ∨ ∀ t ∈ F, z ∈ t → t ∈ F') :
    ForcesG (Free G) (F \ F') v := by
  intro c hc hvc
  -- the rays of `c` that stay
  let R : Set V := {u | u ∈ c ∧ ∀ B ∈ F', u ≠ y B ∧ (u ∉ B → ¬G.Adj (y B) u)}
  -- the selected rays of the bases that `R` does not meet
  let N : Set V := {u | ∃ B ∈ F', u = y B ∧ ∀ a ∈ B, a ∉ R}
  have hvR : v ∈ R := ⟨hvc, fun B hB => ⟨(hv B hB).1, fun _ h => (hv B hB).2 h.symm⟩⟩
  have hRN : ∀ u ∈ R, ∀ w ∈ N, ¬G.Adj w u := by
    rintro u hu w ⟨B, hB, rfl, hm⟩ h
    by_cases huB : u ∈ B
    · exact hm u huB hu
    · exact (hu.2 B hB).2 huB h
  have hfree : Free G (R ∪ N) := by
    rintro u (hu | hu) w (hw | hw) h
    · exact hc u hu.1 w hw.1 h
    · exact hRN u hu w hw h.symm
    · exact hRN w hw u hu h
    · obtain ⟨B, hB, rfl, -⟩ := hu
      obtain ⟨B', hB', rfl, -⟩ := hw
      exact apart B hB B' hB' h
  obtain ⟨t, ht, hm⟩ := hF _ hfree (Or.inl hvR)
  have htF' : t ∉ F' := fun h =>
    hm (y t) (mem t h) (Or.inr ⟨t, h, rfl, fun a ha haR => hm a ha (Or.inl haR)⟩)
  refine ⟨t, ⟨ht, htF'⟩, fun u hut huc => hm u hut (Or.inl ⟨huc, fun B hB => ⟨?_, ?_⟩⟩)⟩
  · rintro rfl; exact htF' (only B hB t ht hut)
  · intro huB h
    rcases nb B hB u huB h with h | h
    · exact hc v hvc u huc h
    · exact htF' (h t ht hut)

/-- An assignment that has a 1 in all sets but `B`: every ray of `B` has a neighbour with 1 outside
`B`. -/
theorem needed_nb {G : SimpleGraph V} {T : Set (Finset V)}
    (hT : ∀ c, Free G c → ∃ t ∈ T, ∀ a ∈ t, a ∉ c) {B : Finset V} {c : Set V} (hc : Free G c)
    (hcB : ∀ t ∈ T, t ≠ B → ∃ a ∈ t, a ∈ c) {a : V} (ha : a ∈ B) :
    ∃ w ∈ c, w ∉ B ∧ G.Adj a w := by
  have hB : ∀ u ∈ B, u ∉ c := by
    obtain ⟨t, ht, hm⟩ := hT c hc
    by_cases e : t = B
    · exact e ▸ hm
    · obtain ⟨u, hu, huc⟩ := hcB t ht e; exact absurd huc (hm u hu)
  by_contra hn
  push Not at hn
  have key : ∀ w ∈ c, ¬G.Adj a w := fun w hw h => hn w hw (fun hwB => hB w hwB hw) h
  obtain ⟨t, ht, hm⟩ := hT (insert a c) (by
    rintro u (rfl | hu) w (rfl | hw) h
    · exact h.ne rfl
    · exact key w hw h
    · exact key u hu h.symm
    · exact hc u hu w hw h)
  by_cases e : t = B
  · exact hm a (e ▸ ha) (Set.mem_insert _ _)
  · obtain ⟨u, hu, huc⟩ := hcB t ht e
    exact hm u hu (Set.mem_insert_of_mem _ huc)

end Graph

/-! ### Rays -/

variable {V : Type} {x : V → E}

theorem free_iff {c : Set V} : Free (orthGraph x) c ↔ NoRightAngle x c :=
  ⟨fun h a ha b hb hne ho => h a ha b hb ⟨hne, ho⟩, fun h a ha b hb hab => h a ha b hb hab.1 hab.2⟩

theorem forces_iff {F : Set (Finset V)} {v : V} :
    ForcesG (Free (orthGraph x)) F v ↔ Forces x F v :=
  forall_congr' fun _ => imp_congr_left free_iff

theorem base_orth {t : Finset V} (ht : IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) : ⟪x a, x b⟫_ℝ = 0 := (ht.isClique ha hb hab).2

/-- In a base, "at least one 1" is "exactly one 1". -/
theorem exactly_one {c : Set V} (hc : NoRightAngle x c) {t : Finset V} (ht : IsBase x t) :
    (∃ a ∈ t, a ∈ c) ↔ ∃! a, a ∈ t ∧ a ∈ c := by
  constructor
  · rintro ⟨a, ha, hac⟩
    refine ⟨a, ⟨ha, hac⟩, fun b hb => ?_⟩
    by_contra hne
    exact hc b hb.2 a hac hne (base_orth ht hb.1 ha hne)
  · rintro ⟨a, h, -⟩; exact ⟨a, h⟩

theorem NoRightAngle.mono {c d : Set V} (h : NoRightAngle x d) (hcd : c ⊆ d) : NoRightAngle x c :=
  fun a ha b hb => h a (hcd ha) b (hcd hb)

/-- Rays outside the set play no part. -/
theorem alwaysZero_iff_forces {S : Set V} {v : V} (hv : v ∈ S) :
    AlwaysZero x S v ↔ Forces x {t | IsBase x t ∧ (∀ a ∈ t, a ∈ S)} v := by
  constructor
  · intro h c hc hvc
    by_contra hn
    push Not at hn
    refine h (c ∩ S) ⟨Set.inter_subset_right, hc.mono Set.inter_subset_left, fun t ht hS => ?_⟩
      ⟨hvc, hv⟩
    obtain ⟨a, ha, hac⟩ := hn t ⟨ht, hS⟩
    exact (exactly_one (hc.mono Set.inter_subset_left) ht).1 ⟨a, ha, hac, hS a ha⟩
  · intro h c hc hvc
    obtain ⟨t, ⟨ht, hS⟩, hm⟩ := h c hc.noRightAngle hvc
    obtain ⟨a, ⟨ha, hac⟩, -⟩ := hc.base t ht hS
    exact hm a ha hac

theorem Forces.mono {F F' : Set (Finset V)} {v : V} (h : Forces x F v) (hF : F ⊆ F') :
    Forces x F' v := fun c hc hv => let ⟨t, ht, hm⟩ := h c hc hv; ⟨t, hF ht, hm⟩

/-- Bases through `v` are never missed when `v` is 1. -/
theorem Forces.off {F : Set (Finset V)} {v : V} (h : Forces x F v) :
    Forces x {t ∈ F | v ∉ t} v := fun c hc hv =>
  let ⟨t, ht, hm⟩ := h c hc hv; ⟨t, ⟨ht, fun hvt => hm v hvt hv⟩, hm⟩

theorem alwaysZero_off_iff {v : V} :
    AlwaysZero x (raysOff x v) v ↔ Forces x (basesOff x v) v := by
  rw [alwaysZero_iff_forces (S := raysOff x v) (Or.inl rfl)]
  constructor
  · exact fun h => h.off.mono fun t ht => ⟨ht.1.1, ht.2⟩
  · exact fun h => h.mono fun t ht => ⟨ht.1, fun a ha => Or.inr ⟨t, ht, ha⟩⟩

theorem noColouring_iff : (¬∃ c, IsColouring x Set.univ c) ↔
    ∀ c, NoRightAngle x c → ∃ t, IsBase x t ∧ ∀ a ∈ t, a ∉ c := by
  constructor
  · intro h c hc
    by_contra hn
    push Not at hn
    exact h ⟨c, Set.subset_univ _, hc, fun t ht _ => (exactly_one hc ht).1 (hn t ht)⟩
  · rintro h ⟨c, hc⟩
    obtain ⟨t, ht, hm⟩ := h c hc.noRightAngle
    obtain ⟨a, ⟨ha, hac⟩, -⟩ := hc.base t ht fun _ _ => trivial
    exact hm a ha hac

theorem ks_miss' (h : IsKS x) (c : Set V) (hc : Free (orthGraph x) c) :
    ∃ t ∈ {t | IsBase x t}, ∀ a ∈ t, a ∉ c := ks_miss h c (free_iff.1 hc)

theorem forces_basesOff (h : IsKS x) (v : V) : Forces x (basesOff x v) v :=
  forces_iff.1 (forces_off (ks_miss' h) v)

/-! ### Circles of 45 degrees, border included -/

/-- `v` at 45 degrees or less from `p`, `w` at less than 45 degrees: not orthogonal. -/
theorem near_not_orth_closed {p v w : E} (hv0 : v ≠ 0) (hv : ‖p‖ ^ 2 * ‖v‖ ^ 2 ≤ 2 * ⟪p, v⟫_ℝ ^ 2)
    (hw : Near p w) : ⟪v, w⟫_ℝ ≠ 0 := by
  intro h
  unfold Near at hw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have b := BowTies.bessel (v := p) hv0 hw0 h
  simp only [real_inner_self_eq_norm_sq] at b
  have h1 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv0; positivity
  have h2 : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw0; positivity
  nlinarith [mul_le_mul_of_nonneg_right hv h2.le, mul_lt_mul_of_pos_right hw h1]

/-- For **every** direction `p` and every forced `v ≠ 0`: some base of the list has all its rays at 45
degrees or more from `p`, or orthogonal to `v`. -/
theorem forced_general {F : Set (Finset V)} {v : V} (h : Forces x F v) (p : E) :
    ∃ t ∈ F, v ∉ t ∧ ∀ a ∈ t, Near p (x a) → ⟪x v, x a⟫_ℝ = 0 := by
  obtain ⟨t, ht, hm⟩ := h {w | w = v ∨ (Near p (x w) ∧ ⟪x v, x w⟫_ℝ ≠ 0)} (by
    rintro a (rfl | ha) b (rfl | hb) hne
    · exact absurd rfl hne
    · exact hb.2
    · rw [real_inner_comm]; exact ha.2
    · exact near_not_orth ha.1 hb.1) (Or.inl rfl)
  refine ⟨t, ht, fun hv => hm v hv (Or.inl rfl), fun a ha hn => ?_⟩
  by_contra ho
  exact hm a ha (Or.inr ⟨hn, ho⟩)

theorem forced_cover {F : Set (Finset V)} {v : V} (h : Forces x F v) (hv : x v ≠ 0) {p : E}
    (hp : ‖p‖ ^ 2 * ‖x v‖ ^ 2 ≤ 2 * ⟪p, x v⟫_ℝ ^ 2) : ∃ t ∈ F, v ∉ t ∧ InGap x t p := by
  obtain ⟨t, ht, hvt, h⟩ := forced_general h p
  exact ⟨t, ht, hvt, fun a ha hn => near_not_orth_closed hv hp hn (h a ha hn)⟩

/-- 45 degrees or less, with angles. -/
theorem closed_iff_angle {p v : E} (hp : p ≠ 0) (hv : v ≠ 0) :
    ‖p‖ ^ 2 * ‖v‖ ^ 2 ≤ 2 * ⟪p, v⟫_ℝ ^ 2 ↔ InnerProductGeometry.angle p v ≤ Real.pi / 4 ∨
      3 * (Real.pi / 4) ≤ InnerProductGeometry.angle p v := by
  have h := far_iff_angle hp hv
  unfold Far at h
  rw [← not_lt, h, not_and_or, not_lt, not_lt]

/-! ### Counting -/

section Count
open Classical
variable [Fintype V]

theorem mem_bases {t : Finset V} : t ∈ bases x ↔ IsBase x t := by simp [bases]

theorem mem_through {v : V} {t : Finset V} : t ∈ through x v ↔ IsBase x t ∧ v ∈ t := by
  simp [through, mem_bases]

omit [Fintype V] in
theorem IsKS.isRays' (h : IsKS x) : IsRays x := ⟨h.ne_zero, h.not_parallel⟩

theorem drop_count {k : ℕ} (hk : BasePrice k) (hx : IsRays x) {v : V} (D : Finset (Finset V))
    (hD : ∀ t ∈ D, IsBase x t ∧ v ∉ t) (h : Forces x (basesOff x v \ (D : Set (Finset V))) v) :
    D.card + (through x v).card + k ≤ (bases x).card := by
  have hF := hk x v ((bases x \ through x v) \ D) hx
    (fun t ht => by
      simp only [Finset.mem_sdiff, mem_bases, mem_through] at ht
      exact ⟨ht.1.1, fun hv => ht.1.2 ⟨ht.1.1, hv⟩⟩)
    (h.mono fun t ht => by
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_bases, mem_through]
      exact ⟨⟨ht.1.1, fun h => ht.1.2 h.2⟩, ht.2⟩)
  have h1 : through x v ⊆ bases x := Finset.filter_subset _ _
  have h2 : D ⊆ bases x \ through x v := fun t ht => by
    simp only [Finset.mem_sdiff, mem_bases, mem_through]
    exact ⟨(hD t ht).1, fun h => (hD t ht).2 h.2⟩
  have e1 := Finset.card_sdiff_add_card_eq_card h1
  have e2 := Finset.card_sdiff_add_card_eq_card h2
  omega

end Count

/-! ### Right angles in a base -/

/-- Another ray of the base. -/
theorem exists_mates {t : Finset V} (ht : IsBase x t) {a : V} (ha : a ∈ t) :
    ∃ b ∈ t, ∃ d ∈ t, b ≠ a ∧ d ≠ a ∧ b ≠ d := by
  classical
  have hc : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, ht.card_eq]
  obtain ⟨b, d, hbd, e⟩ := Finset.card_eq_two.1 hc
  have hb : b ∈ t.erase a := by rw [e]; simp
  have hd : d ∈ t.erase a := by rw [e]; simp
  exact ⟨b, Finset.mem_of_mem_erase hb, d, Finset.mem_of_mem_erase hd, Finset.ne_of_mem_erase hb,
    Finset.ne_of_mem_erase hd, hbd⟩

/-- Two bases with two common rays are equal. -/
theorem base_eq (hx : IsRays x) {B t : Finset V} (hB : IsBase x B) (ht : IsBase x t) {a b : V}
    (hab : a ≠ b) (haB : a ∈ B) (hbB : b ∈ B) (hat : a ∈ t) (hbt : b ∈ t) : t = B := by
  classical
  -- a ray orthogonal to `a` and `b` is the third ray of `B`
  have key : ∀ {s : Finset V}, IsBase x s → a ∈ s → b ∈ s → ∃ d, d ≠ a ∧ d ≠ b ∧ s = {a, b, d} := by
    intro s hs ha hb
    have h2 : ({a, b} : Finset V) ⊆ s := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hc : (s \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset h2, hs.card_eq, Finset.card_pair hab]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.1 hc
    have hd' : d ∈ s \ {a, b} := by rw [hd]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
    refine ⟨d, hd'.2.1, hd'.2.2, ?_⟩
    rw [← Finset.sdiff_union_of_subset h2, hd]
    ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨d, da, db, rfl⟩ := key hB haB hbB
  obtain ⟨e, ea, eb, rfl⟩ := key ht hat hbt
  have o : ∀ {s : Finset V}, IsBase x s → ∀ {u w : V}, u ∈ s → w ∈ s → u ≠ w → ⟪x u, x w⟫_ℝ = 0 :=
    fun hs => base_orth hs
  obtain ⟨r, hr⟩ := BowTies.third (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero d) (o hB haB hbB hab)
    (o hB (by simp) (by simp) da.symm) (o hB (by simp) (by simp) db.symm)
    (v := x e) (o ht (by simp) (by simp) ea) (o ht (by simp) (by simp) eb)
  by_cases hde : d = e
  · rw [hde]
  · exact absurd hr (hx.not_parallel d e hde r)

end Cutting
