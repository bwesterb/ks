import SharedDegree.Fit
import SevenCaps.Main
import Partial.TenList
import BowTies.Main

/-!
# A shared ray of degree at least five: main theorems

Math-model 041.  `reduction`: section 2, no size bound.  `shared_five`: at most 31 rays, with math-model 036 as the hypothesis
`ColourPrice 11`.  `shared_five_29`: at most 29 rays, no hypothesis.
-/

open Classical
open TriangleRules Exchange Cutting
open scoped InnerProductSpace

namespace SharedDegree

/-- **The matching decomposition of section 1**, for every finite set of vertices of every graph. -/
theorem decomposition {W : Type*} [DecidableEq W] (H : SimpleGraph W) (U : Finset W) : ∃ S P, Decomposition H U S P :=
  exists_decomposition H U

/-- **The reduction of section 2.** -/
theorem reduction : Reduction := fun {V} _ G T hT => by
  obtain ⟨S, P, hP⟩ := exists_decomposition (baseGraph V) T
  exact ⟨S, P, hP, colourable_iff hT hP⟩

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem square (hx : IsRays x) : NoFourfold.NoSquare (orthGraph x) := fun a b c d ab bc cd da => by
  by_contra h
  push Not at h
  obtain ⟨r, hr⟩ := BowTies.perp_unique (b := x b) (d := x d) (a := x a) (c := x c)
    (hx.ne_zero b) (hx.ne_zero a) (hx.not_parallel b d h.2) ab.2 (by rw [real_inner_comm]; exact da.2)
    (by rw [real_inner_comm]; exact bc.2) cd.2
  exact hx.not_parallel a c h.1 r hr

/-- Without a ray as in `HasExtra` every shared ray lies in exactly two bases and has no other neighbour. -/
theorem setting (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (h : ¬HasExtra x T) : Setting (orthGraph x) T := by
  have hc : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → (orthGraph x).Adj a b := fun t ht a ha b hb hab => (hT t ht).1 ha hb hab
  have only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, (orthGraph x).Adj v w → w ∈ A ∨ w ∈ B := by
    intro A hA B hB hne v hvA hvB C hC w hw hvw
    by_contra! hcon
    exact h ⟨A, hA, B, hB, hne, v, hvA, hvB, C, hC, w, hw, hvw.1.symm, hvw.2, hcon.1, hcon.2⟩
  have same : ∀ A ∈ T, ∀ B ∈ T, ∀ v w, v ≠ w → v ∈ A → w ∈ A → v ∈ B → w ∈ B → A = B := by
    intro A hA B hB v w hvw h1 h2 h3 h4
    obtain ⟨u, hu, huv, huw, hall⟩ := third (hT A hA).2 h1 h2 hvw
    by_cases huB : u ∈ B
    · refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [(hT A hA).2, (hT B hB).2])
      rcases hall z hz with rfl | rfl | rfl <;> assumption
    · exact absurd (hit_le (square hx) (hT B hB).2 (hc B hB) huB h3 h4 (hc A hA u hu v h1 huv) (hc A hA u hu w h2 huw)) hvw
  refine ⟨square hx, fun t ht => (hT t ht).2, hc, fun A hA B hB C hC v h1 h2 h3 => ?_, only⟩
  by_contra! hcon
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ C, w ≠ v := Finset.exists_mem_ne (by rw [(hT C hC).2]; norm_num) v
  rcases only A hA B hB hcon.1 v h1 h2 C hC w hw (hc C hC v h3 w hw hwv.symm) with h | h
  · exact hcon.2.1 (same A hA C hC v w hwv.symm h1 h h3 hw)
  · exact hcon.2.2 (same B hB C hC v w hwv.symm h2 h h3 hw)

theorem colourable_of {F : Finset (Finset V)} {c : Set V} (hc : NoRightAngle x c) (h : ∀ t ∈ F, ∃ a ∈ t, a ∈ c) :
    Colourable (orthGraph x) F := ⟨c, fun a ha b hb e => hc a ha b hb e.1 e.2, h⟩

/-- Math-model 025b: at most seven bases. -/
theorem fixed (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) : Fixed (orthGraph x) T := fun F hF v hv h7 => by
  have : ¬Forces x F v := fun h => by
    have := SevenCaps.basePrice_eight x v F hx (fun t ht => ⟨hT t (hF ht), hv t ht⟩) h
    omega
  unfold Forces at this
  push Not at this
  obtain ⟨c, hc, hvc, hm⟩ := this
  exact ⟨c, fun a ha b hb e => hc a ha b hb e.1 e.2, hvc, hm⟩

theorem small_29 (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) : Small (orthGraph x) T 29 := fun F hF _ hn => by
  obtain ⟨c, hc, h⟩ := Partial.colourPrice10 x F hx (fun t ht => hT t (hF ht)) (by omega)
  exact colourable_of hc h

theorem small_31 (h10 : TenLoose) (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) : Small (orthGraph x) T 31 := fun F hF hd hn => by
  by_cases e : F.card = 10
  · obtain ⟨c, hc, h⟩ := h10 x F hx (fun t ht => hT t (hF ht)) hd e
    exact colourable_of hc h
  · obtain ⟨c, hc, h⟩ := Partial.colourPrice10 x F hx (fun t ht => hT t (hF ht)) (by omega)
    exact colourable_of hc h

theorem shared_of {n : ℕ} (hn : n ≤ 31) (hs : ∀ {V : Type} {x : V → E} {T : Finset (Finset V)}, IsRays x → (∀ t ∈ T, IsBase x t) →
    Small (orthGraph x) T n) : SharedFive n := fun {V} x T hx hT hc hu => by
  by_contra hno
  obtain ⟨t, ht, -⟩ := hu ∅ (fun a ha => absurd ha (by simp))
  obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(hT t ht).2]; norm_num : 0 < t.card)
  have : Nonempty V := ⟨v⟩
  have h := setting hx hT hno
  obtain ⟨S, P, hP⟩ := exists_decomposition (baseGraph V) T
  have hc' : (T.biUnion id).card ≤ n := by unfold Partial.raysOf at hc; convert hc
  obtain ⟨c, h1, h2⟩ := h.colourable hP hn hc' (hs hx hT) (fixed hx hT)
  obtain ⟨t, ht, h3⟩ := hu c fun a ha b hb hab e => h1 a ha b hb ⟨hab, e⟩
  obtain ⟨a, ha, hac⟩ := h2 t ht
  exact h3 a ha hac

/-- **At most 29 rays, no hypothesis**: an uncolourable list of bases has a ray `v` in two bases with a further ray at a right
angle to `v`. -/
theorem shared_five_29 : SharedFive 29 := shared_of (by norm_num) small_29

/-- **At most 31 rays**, if ten bases without a common ray always have a colouring. -/
theorem shared_five_loose (h : TenLoose) : SharedFive 31 := shared_of le_rfl (small_31 h)

theorem tenLoose_of (h : Partial.ColourPrice 11) : TenLoose := fun x F hx hF _ hc => h x F hx hF (by omega)

/-- **Math-model 041.**  At most 31 rays; `ColourPrice 11` is the theorem of math-model 036 (every list of at most ten bases
has a colouring). -/
theorem shared_five (h036 : Partial.ColourPrice 11) : SharedFive 31 := shared_five_loose (tenLoose_of h036)

/-! ### The other forms -/

/-- A ray as in `HasExtra` has degree at least five. -/
theorem five_le_degree [Fintype V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (h : HasExtra x T) :
    ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ ∃ v, v ∈ A ∧ v ∈ B ∧ 5 ≤ degree x v := by
  obtain ⟨A, hA, B, hB, hne, v, hvA, hvB, C, hC, w, hw, hwv, hvw, hwA, hwB⟩ := h
  refine ⟨A, hA, B, hB, hne, v, hvA, hvB, ?_⟩
  have hd : Disjoint (A.erase v) (B.erase v) := Finset.disjoint_left.2 fun u h1 h2 => by
    obtain ⟨h1, h1'⟩ := Finset.mem_erase.1 h1
    exact hne (Cutting.base_eq hx (hT B hB) (hT A hA) h1.symm hvB (Finset.mem_erase.1 h2).2 hvA h1')
  have e : (insert w (A.erase v ∪ B.erase v)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hwA, hwB]), Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hvA,
      Finset.card_erase_of_mem hvB, (hT A hA).2, (hT B hB).2]
  rw [← e]
  refine Finset.card_le_card fun u hu => ?_
  rw [Set.mem_toFinset]
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact ⟨hwv, hvw⟩
  rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hu
  · exact ⟨h1, ((hT A hA).1 hvA h2 h1.symm).2⟩
  · exact ⟨h1, ((hT B hB).1 hvB h2 h1.symm).2⟩

theorem textForm_of {n : ℕ} (h : SharedFive n) : TextForm n := fun {V} _ x T hx hT hn h4 => by
  by_contra hno
  have hu : SevenCaps.Uncolourable x T := fun c hc => by
    by_contra! hcon
    exact hno ⟨c, hc, fun t ht => (exactly_one hc (hT t ht)).1 (hcon t ht)⟩
  obtain ⟨A, hA, B, hB, hne, v, h1, h2, h5⟩ := five_le_degree hx hT (h x T hx hT ((Finset.card_le_univ _).trans hn) hu)
  have := h4 A hA B hB hne v h1 h2
  omega

theorem systemForm_of {n : ℕ} (h : SharedFive n) : SystemForm n := fun {V} _ x hx hn => by
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have hT : ∀ t ∈ bases x, IsBase x t := fun t ht => mem_bases.1 ht
  obtain ⟨A, hA, B, hB, hne, v, h1, h2, h5⟩ := five_le_degree hr hT (h x (bases x) hr hT ((Finset.card_le_univ _).trans hn)
    fun c hc => by
      obtain ⟨u, v, w, n1, n2, n3, o1, o2, o3, u1, u2, u3⟩ := hx.uncolourable c hc
      refine ⟨{u, v, w}, mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨n1, o1⟩, ⟨n2, o2⟩, ⟨n3, o3⟩⟩), fun a ha => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
  exact ⟨v, ⟨A, B, hT A hA, hT B hB, hne, h1, h2⟩, h5⟩

/-- **The theorem in the words of the text**, 31 rays, from math-model 036. -/
theorem text_31 (h036 : Partial.ColourPrice 11) : TextForm 31 := textForm_of (shared_five h036)

theorem text_29 : TextForm 29 := textForm_of shared_five_29

/-- **Kochen-Specker systems on at most 31 rays**, from math-model 036. -/
theorem system_31 (h036 : Partial.ColourPrice 11) : SystemForm 31 := systemForm_of (shared_five h036)

/-- **Kochen-Specker systems on at most 29 rays**: some ray in two bases has degree at least five.  No hypothesis. -/
theorem system_29 : SystemForm 29 := systemForm_of shared_five_29

end SharedDegree
