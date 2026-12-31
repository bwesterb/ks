import ThreeCuts.Frame
import NineTransfer.Main
import NineCover.Consequences

/-!
# Section 1 of 056as: a ray in all bases but nine, and the ray `W`

* `two_horizontal`, `count_general`: any number `T = r(X) + 9` of bases, any multiplicities.
* `Few x a`: thirteen bases, `a` in four of them, at most two cuts (what is to be refuted).  `Few.two_eq`, `Few.once`, `Few.order_cases`, `Few.exists_high`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away mem_away
open TwoThreefold CommonMate HeightSupports
open ActiveProblem (mem_away)
open NineTransfer (contexts inactiveRays activeRays mem_contexts away_card one_inactive ExternalNine)

namespace ThreeCuts

variable {V : Type} [Fintype V] {x : V → E} {a b h u v w : V}

local notation "𝔾" => orthGraph x

lemma mem_cuts {t : Finset V} : t ∈ cuts 𝔾 a ↔ t ∈ bases 𝔾 ∧ a ∉ t ∧ ∃ h ∈ t, (𝔾).Adj a h := Finset.mem_filter

/-- The cuts are the pair contexts of 056ar. -/
lemma cuts_eq : cuts 𝔾 a = contexts 𝔾 a := by
  ext t; rw [mem_cuts, mem_contexts, mem_away, and_assoc]

/-- **"The number `t(v)` of bases avoiding `v` and every neighbour is `T - r(v) - k(v)`"**; at `X` the number `k(X)` is the number of cuts. -/
theorem load_cuts (hK : IsKS x) (a : V) : load 𝔾 a = (cuts 𝔾 a).card := by
  rw [load_eq (noSquare hK)]
  congr 1; ext t
  rw [Finset.mem_filter, mem_touched, mem_cuts]; tauto

lemma mem_inactive : v ∈ inactiveRays 𝔾 a ↔ (𝔾).Adj a v ∧ ∃ t ∈ cuts 𝔾 a, v ∈ t := by
  unfold inactiveRays mulAway
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun o => ⟨fun h => ?_, fun ⟨t, ht, k⟩ => ?_⟩
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨t, mem_cuts.2 ⟨(mem_away.1 h1).1, (mem_away.1 h1).2, v, h2, o⟩, h2⟩
  · exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨mem_away.2 ⟨(mem_cuts.1 ht).1, (mem_cuts.1 ht).2.1⟩, k⟩⟩

/-- A cut has only one ray at a right angle to `X`. -/
lemma one_horizontal (hK : IsKS x) {t : Finset V} (ht : t ∈ cuts 𝔾 a) (hu : u ∈ t) (hv : v ∈ t) (ou : (𝔾).Adj a u) (ov : (𝔾).Adj a v) : u = v :=
  one_inactive hK (mem_away.2 ⟨(mem_cuts.1 ht).1, (mem_cuts.1 ht).2.1⟩) hu hv ou ov

theorem inactive_le (hK : IsKS x) : (inactiveRays 𝔾 a).card ≤ (cuts 𝔾 a).card := by
  have ex : ∀ h ∈ inactiveRays 𝔾 a, ∃ t ∈ cuts 𝔾 a, h ∈ t := fun h hh => (mem_inactive.1 hh).2
  choose! f f1 f2 using ex
  refine Finset.card_le_card_of_injOn f (fun h hh => f1 h hh) fun u hu v hv e => ?_
  exact one_horizontal hK (f1 u hu) (f2 u hu) (by rw [e]; exact f2 v hv) (mem_inactive.1 hu).1 (mem_inactive.1 hv).1

/-- **"There must be two cuts with different `h`"** (057c), whatever the multiplicities of the other rays: at least two different rays at a right angle to `X` are in
the nine bases that miss `X`.  No search.  (`NineTransfer.two_inactive` is the case without active rays in three bases.) -/
theorem two_horizontal (hK : IsKS x) (h9 : (bases 𝔾).card = mul 𝔾 a + 9) : 2 ≤ (inactiveRays 𝔾 a).card := by
  have hx : Cutting.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have hF : ∀ t ∈ away 𝔾 a, Exchange.IsBase x t := fun t ht => by
    have h := mem_bases.1 (mem_away.1 ht).1
    exact ⟨fun a ha b hb n => ⟨n, (h.1 a ha b hb n).2⟩, h.2⟩
  have c9 : (away 𝔾 a).card = 9 := by have := away_card (x := x) (o := a); omega
  have mem : ∀ {h}, h ∈ inactiveRays 𝔾 a ↔ (𝔾).Adj a h ∧ ∃ t ∈ away 𝔾 a, h ∈ t := fun {h} => by
    rw [mem_inactive]
    refine and_congr_right fun o => exists_congr fun t => ?_
    rw [mem_cuts, mem_away]
    exact ⟨fun k => ⟨⟨k.1.1, k.1.2.1⟩, k.2⟩, fun k => ⟨⟨k.1.1, k.1.2, h, k.2, o⟩, k.2⟩⟩
  have some_col : ∃ c, TypeCosts.Colours 𝔾 (away 𝔾 a) c := by
    by_contra hno
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (away 𝔾 a).card)
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [(hF t ht).2]; norm_num : 0 < t.card)
    have := TypeCosts.zero_nine hx hF (u := u) fun c hc => absurd ⟨c, hc⟩ hno
    have : 0 < ((away 𝔾 a).filter fun t => u ∈ t).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hu⟩⟩
    omega
  by_contra hcon
  have one := Finset.card_le_one.1 (by omega : (inactiveRays 𝔾 a).card ≤ 1)
  obtain ⟨c, hc, hz⟩ : ∃ c, TypeCosts.Colours 𝔾 (away 𝔾 a) c ∧ ∀ h ∈ inactiveRays 𝔾 a, h ∉ c := by
    by_cases he : ∃ h, h ∈ inactiveRays 𝔾 a
    · obtain ⟨h, hh⟩ := he
      by_contra hno
      push Not at hno
      have := (TypeCosts.one_ten hx hF (u := h) ⟨some_col, fun c hc => by
        obtain ⟨h', h1, h2⟩ := hno c hc; rwa [one h hh h' h1]⟩).2.2.1
      omega
    · obtain ⟨c, hc⟩ := some_col
      exact ⟨c, hc, fun h hh => absurd ⟨h, hh⟩ he⟩
  obtain ⟨t, ht, miss⟩ := unc hK (insert a {v | v ∈ c ∧ ¬(𝔾).Adj a v}) (by
    rintro u (rfl | hu) v (rfl | hv) h
    exacts [h.ne rfl, hv.2 h, hu.2 h.symm, hc.indep u hu.1 v hv.1 h])
  by_cases ho : a ∈ t
  · exact miss a ho (Or.inl rfl)
  · have ht' := mem_away.2 ⟨ht, ho⟩
    obtain ⟨u, a1, a2⟩ := hc.meets t ht'
    exact miss u a1 (Or.inr ⟨a2, fun h => hz u (mem.2 ⟨h, t, ht', a1⟩) a2⟩)

/-- The shared mates and the extra neighbours of `X` are among the rays at a right angle to `X` in the cuts. -/
lemma shared_extra_le (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) : (NineCover.sharedMates x a).card + extraDeg 𝔾 a ≤ (inactiveRays 𝔾 a).card := by
  unfold NineCover.sharedMates extraDeg
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.1.2)]
  refine Finset.card_le_card fun y hy => ?_
  rcases Finset.mem_union.1 hy with k | k
  · obtain ⟨⟨o, t, ht, t1, t2⟩, k2⟩ := (Finset.mem_filter.1 k).2
    obtain ⟨s, hs, n⟩ := Finset.exists_mem_ne k2 t
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    exact mem_inactive.2 ⟨o, s, mem_cuts.2 ⟨s1, fun q => n (base_eq (noSquare hK) s1 ht o.ne q s2 t1 t2), y, s2, o⟩, s2⟩
  · obtain ⟨o, n⟩ := (Finset.mem_filter.1 k).2
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (hc y)
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact mem_inactive.2 ⟨o, t, mem_cuts.2 ⟨t1, fun q => n ⟨t, t1, q, t2⟩, y, t2, o⟩, t2⟩

/-- **The counts of section 1 for any number of bases**: `X` in all bases but nine, every ray in a base.  The number `N` of rays, the multiplicity `r` of `X`, the number `e` of its extra
neighbours and the number `c` of cuts satisfy `23 + 2 r + e ≤ N + c`.  Only 056bm is used. -/
theorem count_general (H : ExternalNine) (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) (h9 : (bases 𝔾).card = mul 𝔾 a + 9) :
    23 + 2 * mul 𝔾 a + extraDeg 𝔾 a ≤ Fintype.card V + (cuts 𝔾 a).card := by
  have k1 := (NineCover.multiplicity H hK (v := a) (by rw [NineCover.cut_bases]; exact h9)).1
  have k2 := shared_extra_le (a := a) hK hc
  have k3 := inactive_le (a := a) hK
  omega

/-- **More bases**: with at most thirty rays, `T = r(X) + 9` and `T ≥ 14` there are at least three cuts; no criticality beyond "every ray is in a base", no search besides 056bm. -/
theorem fourteen_or_more (H : ExternalNine) (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) (h30 : Fintype.card V ≤ 30) (h9 : (bases 𝔾).card = mul 𝔾 a + 9)
    (h14 : 14 ≤ (bases 𝔾).card) : 3 ≤ (cuts 𝔾 a).card := by
  have := count_general H hK hc h9; omega

/-! ### At most two cuts -/

/-- What section 1 starts from: thirteen bases, `a` (the text's `X`) in four of them, at most two cuts. -/
structure Few (x : V → E) (a : V) : Prop where
  sys : Thirteen x
  four : mul (orthGraph x) a = 4
  few : (cuts (orthGraph x) a).card ≤ 2

lemma Thirteen.one_le (S : Thirteen x) (v : V) : 1 ≤ mul 𝔾 v := by
  have C : Critical (orthGraph x) := ⟨bases_clique (G := orthGraph x) ▸ unc S.ks, S.critical⟩
  obtain ⟨a, b, h1, h2, h3⟩ := C.in_triangle v
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨triangle h1 h2 h3, by simp⟩⟩

lemma Thirteen.base_of (S : Thirteen x) (v : V) : ∃ t ∈ bases 𝔾, v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (S.one_le v); exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

namespace Few
variable (S : Few x a)
include S

lemma ks : IsKS x := S.sys.ks
lemma nine : (bases 𝔾).card = mul 𝔾 a + 9 := by rw [S.sys.thirteen, S.four]

/-- `k(X) = 2`, and the two cuts have different horizontal rays. -/
theorem two_eq : (cuts 𝔾 a).card = 2 ∧ (inactiveRays 𝔾 a).card = 2 := by
  have h1 := two_horizontal S.ks S.nine
  have h2 := inactive_le (a := a) S.ks
  have h3 := S.few
  omega

theorem load_a : load 𝔾 a = 2 := by rw [load_cuts S.ks]; exact S.two_eq.1

/-- **"Each `h` occurs once among the nine."** -/
theorem once (o : (𝔾).Adj a h) : ((cuts 𝔾 a).filter fun t => h ∈ t).card ≤ 1 := by
  by_contra hlt
  have e : (cuts 𝔾 a).filter (fun t => h ∈ t) = cuts 𝔾 a := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [S.two_eq.1]; omega)
  have : (inactiveRays 𝔾 a).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
    have key : ∀ {w}, w ∈ inactiveRays 𝔾 a → w = h := fun {w} hw => by
      obtain ⟨o', t, ht, k⟩ := mem_inactive.1 hw
      rw [← e] at ht
      obtain ⟨ht, k'⟩ := Finset.mem_filter.1 ht
      exact one_horizontal S.ks ht k k' o' o
    rw [key hu, key hv]
  have := S.two_eq.2
  omega

/-- "… and possibly once as a mate of `X`." -/
theorem nbr_le (o : (𝔾).Adj a h) : mul 𝔾 h ≤ 2 := by
  have k := S.once o
  have split := Finset.card_filter_add_card_filter_not (s := (bases 𝔾).filter fun t => h ∈ t) fun t => a ∈ t
  have c1 : (((bases 𝔾).filter fun t => h ∈ t).filter fun t => a ∈ t).card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
    simp only [Finset.mem_filter] at hs ht
    exact base_eq (noSquare S.ks) hs.1.1 ht.1.1 o.ne hs.2 hs.1.2 ht.2 ht.1.2
  have c2 : (((bases 𝔾).filter fun t => h ∈ t).filter fun t => a ∉ t).card ≤ 1 := by
    refine le_trans (Finset.card_le_card fun t ht => ?_) k
    simp only [Finset.mem_filter] at ht
    exact Finset.mem_filter.2 ⟨mem_cuts.2 ⟨ht.1.1, ht.2, h, ht.1.2, o⟩, ht.1.2⟩
  have : mul 𝔾 h = ((bases 𝔾).filter fun t => h ∈ t).card := rfl
  omega

/-- **"Thus `(N, e)` is one of (29,0), (30,0), (30,1)."** -/
theorem order_cases (H : ExternalNine) : Fintype.card V = 29 ∧ extraDeg 𝔾 a = 0 ∨ Fintype.card V = 30 ∧ extraDeg 𝔾 a ≤ 1 := by
  have := count_general (a := a) H S.ks S.sys.one_le S.nine
  have := S.few; have := S.sys.order; have := S.four
  omega

/-- **"Some active `W` has multiplicity at least three."** (056ar) -/
theorem exists_high (H : ExternalNine) (H' : NineTransfer.Searches) : ∃ b, Act 𝔾 a b ∧ 3 ≤ mul 𝔾 b := by
  by_contra hno
  push Not at hno
  have N : NineTransfer.Nine x a := ⟨S.ks, S.nine, fun v hv => by have := hno v hv; omega⟩
  have := NineTransfer.equality_profile N H' H (by rw [← cuts_eq]; have := S.few; omega) S.four.ge S.sys.order
  rw [← cuts_eq] at this
  have := S.few; omega

end Few
end ThreeCuts
