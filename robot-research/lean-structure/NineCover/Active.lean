import NineCover.FormOf
import EighteenActive.Graphs
import SeventeenActive.Main

/-!
# Section 1 of 056bm: at least eighteen active rays, if three rays are horizontal

* `Blocks.ghz`, `Blocks.minimal`: the active rays with the nine contexts are a minimal proof in the sense of 028 to 030c; no ray can be left out (027c).
* With 15 or 16 active rays there are seven full triples, so at most two pairs, so at most two horizontal rays.
* With 17 active rays: `ten_contexts`: each of the 57 graphs has ten or more contexts (kernel); this is what `three_cost.py` counts.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open Exchange HeightSupports
open TwoThreefold (bases NoSquare)
open EighteenActive (Case graphs17)
open SeventeenActive (bit OnlyOne16)
open FifteenActive (Active IsGHZ Enumeration)

set_option linter.unusedSectionVars false

namespace NineCover

/-! ### The contexts of the 57 graphs, in the kernel -/

/-- `f 0 + ... + f (n-1)`, for the kernel. -/
def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k s => s + f k) n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The number of triangles `i < j < m`. -/
def triCount (g : Case) : ℕ := sumTo 17 fun m => sumTo m fun j => cond (bit g.rows m j) (sumTo j fun i => cond (bit g.rows m i && bit g.rows j i) 1 0) 0

/-- **The count of `three_cost.py` with the order-17 log**: triangles and retained pairs together are at least ten, for each of the 57 graphs. -/
theorem ten_contexts : ∀ g ∈ graphs17, 10 ≤ triCount g + g.k ∧ g.k ≤ 8 := by decide +kernel

/-- The whole table of the text: 1, 16, 31, 9 graphs with 10, 11, 12, 13 contexts. -/
theorem table17 : (graphs17.map fun g => triCount g + g.k).count 10 = 1 ∧ (graphs17.map fun g => triCount g + g.k).count 11 = 16 ∧
    (graphs17.map fun g => triCount g + g.k).count 12 = 31 ∧ (graphs17.map fun g => triCount g + g.k).count 13 = 9 ∧ graphs17.length = 57 := by decide +kernel

/-- The triangles, as sorted triples. -/
def triS (g : Case) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.range 17).sigma fun m => (Finset.range m).sigma fun j =>
  (Finset.range j).filter fun i => (bit g.rows m j && (bit g.rows m i && bit g.rows j i)) = true

theorem triS_card (g : Case) : (triS g).card = triCount g := by
  unfold triS triCount
  rw [Finset.card_sigma, sumTo_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.card_sigma, sumTo_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter, sumTo_eq]
  rcases bit g.rows m j with _ | _
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases (bit g.rows m i && bit g.rows j i) with _ | _ <;> rfl

/-- The triangles, as sets of labels. -/
noncomputable def tri (g : Case) : Finset (Finset ℕ) := (triS g).image fun p => {p.1, p.2.1, p.2.2}

theorem tri_card (g : Case) : (tri g).card = triCount g := by
  rw [← triS_card]
  refine Finset.card_image_of_injOn ?_
  rintro ⟨m, j, i⟩ h ⟨m', j', i'⟩ h' e
  simp only [triS, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at h h'
  have e : ({m, j, i} : Finset ℕ) = {m', j', i'} := e
  have k1 : ∀ z, z ∈ ({m, j, i} : Finset ℕ) ↔ z ∈ ({m', j', i'} : Finset ℕ) := fun z => by rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton] at k1
  have a1 := (k1 m).1 (by simp); have a2 := (k1 j).1 (by simp); have a3 := (k1 i).1 (by simp)
  have b1 := (k1 m').2 (by simp); have b2 := (k1 j').2 (by simp); have b3 := (k1 i').2 (by simp)
  obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ j = j' ∧ i = i' := by omega
  rfl

theorem mem_tri {g : Case} {s : Finset ℕ} (h : s ∈ tri g) : s ⊆ Finset.range 17 ∧ s.card = 3 ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → bit g.rows i j = true ∨ bit g.rows j i = true := by
  unfold tri at h
  rw [Finset.mem_image] at h
  obtain ⟨⟨m, j, i⟩, h, rfl⟩ := h
  simp only [triS, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun z hz => ?_, Finset.card_eq_three.2 ⟨m, j, i, by omega, by omega, by omega, rfl⟩, fun a ha b hb n => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_range]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | exact absurd rfl n | tauto

variable {Y : Type} [Fintype Y] {y : Y → E} {X : E}

local notation "𝔹" => bases (orthGraph y)
local notation "ℙ" => flat y X

/-- The active rays. -/
abbrev Act (y : Y → E) (X : E) : Type := {a : Y // a ∉ flat y X}

/-- What a base leaves of the active rays. -/
noncomputable def cut (y : Y → E) (X : E) (t : Finset Y) : Finset (Act y X) := t.subtype fun a => a ∉ flat y X

/-- The nine contexts. -/
noncomputable def ctx (y : Y → E) (X : E) : Finset (Finset (Act y X)) := (bases (orthGraph y)).image (cut y X)

theorem mem_cut {t : Finset Y} {a : Act y X} : a ∈ cut y X t ↔ a.1 ∈ t := by simp [cut]

namespace Blocks
variable (S : Blocks y X)
include S

theorem active (w : Act y X) : Active (fun w : Act y X => y w.1) X w :=
  ⟨by rw [real_inner_comm]; exact not_flat.1 w.2, fun r e => S.not_line w.1 r⁻¹ (by
    have r0 : r ≠ 0 := by rintro rfl; exact S.rays.ne_zero w.1 (by simpa using e)
    simp only at e
    rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])⟩

theorem ghz : IsGHZ (fun w : Act y X => y w.1) X (ctx y X : Set (Finset (Act y X))) where
  state := S.pole
  ne_zero w := S.rays.ne_zero _
  not_parallel v w n := S.rays.not_parallel _ _ fun e => n (Subtype.ext e)
  orth := by
    intro t' ht' a ha b hb n
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht')
    exact (adj_in ht (mem_cut.1 ha) (mem_cut.1 hb) fun e => n (Subtype.ext e)).2
  spans := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht')
    have hb : t ∈ FifteenActive.bases y := ⟨(mem_bases'.1 ht).card_eq, fun a ha b hb n => (adj_in ht ha hb n).2⟩
    refine Submodule.span_mono ?_ (FifteenActive.span_active S.rays.ne_zero hb.2 (FifteenActive.mem_span_base S.rays.ne_zero hb X))
    rintro _ ⟨w, ⟨hw, hwp⟩, rfl⟩
    exact ⟨⟨w, not_flat.2 (by rw [real_inner_comm]; exact hwp)⟩, Finset.mem_coe.2 (mem_cut.2 hw), rfl⟩
  «no_choice» := by
    intro c hc
    obtain ⟨t, ht, h⟩ := S.blocks {a | ∃ h : a ∉ ℙ, (⟨a, h⟩ : Act y X) ∈ c} (fun a ⟨h, _⟩ => not_flat.1 h)
      fun a ⟨h, h1⟩ b ⟨h', h2⟩ k => hc _ h1 _ h2 (fun e => k.1 (congrArg Subtype.val e)) k.2
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht), fun a ha hac => h a.1 (mem_cut.1 ha) ⟨a.2, hac⟩⟩

theorem triple_ctx {t' : Finset (Act y X)} (h3 : t'.card = 3) (ho : ∀ a ∈ t', ∀ b ∈ t', a ≠ b → ⟪y a.1, y b.1⟫_ℝ = 0) : t' ∈ ctx y X := by
  refine Finset.mem_image.2 ⟨t'.map (Function.Embedding.subtype _), mem_bases'.2 ⟨?_, by rw [Finset.card_map, h3]⟩, ?_⟩
  · intro a ha b hb n
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact ⟨n, ho a' ha' b' hb' fun e => n (by rw [e])⟩
  · ext a; rw [mem_cut]; simpa using fun _ => a.2

/-- **"Each active ray is also necessary since dropping it drops at least one context"**, with 027c. -/
theorem least (w : Act y X) : ¬IsGHZ (fun u : {u // u ≠ w} => y u.1.1) X (SeventeenActive.without (ctx y X : Set (Finset (Act y X))) w) := by
  intro h
  have R : Realises (orthGraph (pt y X)) {p | ⟪X, pt y X p⟫_ℝ ≠ 0} (up y) (pt y X) X :=
    ⟨S.with_pole, S.pole, fun t ht => (S.up_base t ht).1, fun _ _ h => h.2, fun _ h => h⟩
  obtain ⟨t0, h0, hw⟩ := S.covered w.1
  obtain ⟨c, ⟨c1, c2⟩, c3⟩ := can_meet R (G := (up y).filter fun t => some w.1 ∉ t) (Finset.filter_subset _ _) (by
    have := Finset.card_lt_card (Finset.filter_ssubset (s := up y) (p := fun t => some w.1 ∉ t) |>.2 ⟨_, mem_up.2 ⟨t0, mem_bases'.1 h0, rfl⟩, fun h => h (some_mem.2 hw)⟩)
    have := S.up_card
    omega)
  obtain ⟨t2, ⟨t1, h1, w1, h2⟩, h3⟩ := h.no_choice {u | some u.1.1 ∈ c} fun a ha b hb n k => c2 _ ha _ hb
    ⟨fun e => n (Subtype.ext (Subtype.ext (Option.some.inj e))), k⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h1)
  obtain ⟨p, p1, p2⟩ := c3 _ (Finset.mem_filter.2 ⟨mem_up.2 ⟨t, mem_bases'.1 ht, rfl⟩, fun h => w1 (mem_cut.2 (some_mem.1 h))⟩)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 p1
  have na : a ∉ ℙ := (not_flat (y := y) (X := X)).2 (c1 p2)
  exact h3 ⟨⟨a, na⟩, fun e => w1 (e ▸ mem_cut.2 ha)⟩ ((h2 _).2 (mem_cut.2 ha)) p2

theorem bases_sub : FifteenActive.bases (fun w : Act y X => y w.1) ⊆ (ctx y X : Set (Finset (Act y X))) := fun _ h => Finset.mem_coe.2 (S.triple_ctx h.1 h.2)

theorem ctx_card : (ctx y X).card ≤ 9 := Finset.card_image_le.trans S.nine.le

/-- A context with three rays comes from a full base. -/
theorem full_add : ((ctx y X).filter fun t => t.card = 3).card + (pairsOf 𝔹 ℙ).card ≤ 9 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := 𝔹) (fun t => ∃ p ∈ t, p ∈ ℙ)
  have h2 : ((ctx y X).filter fun t => t.card = 3).card ≤ ((𝔹).filter fun t => ¬∃ p ∈ t, p ∈ ℙ).card := by
    refine (Finset.card_le_card fun t' ht' => ?_).trans (Finset.card_image_le (f := cut y X))
    obtain ⟨h, h3⟩ := Finset.mem_filter.1 ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, fun ⟨p, hp, hP⟩ => ?_⟩)
    unfold cut at h3
    rw [Finset.card_subtype] at h3
    have := Finset.card_lt_card (Finset.filter_ssubset (s := t) (p := fun a => a ∉ ℙ) |>.2 ⟨p, hp, fun h => h hP⟩)
    rw [(mem_bases'.1 ht).card_eq] at this
    omega
  have := S.nine
  unfold pairsOf
  omega

/-- Seven triples of labels that become full contexts leave at most two horizontal rays. -/
theorem flat_two {T : Finset (Finset ℕ)} {A : Finset ℕ} {l : ℕ → Act y X} (hl : Set.InjOn l A) (hT : ∀ t ∈ T, t ⊆ A ∧ t.card = 3) (h7 : T.card = 7)
    (ho : ∀ t ∈ T, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪y (l i).1, y (l j).1⟫_ℝ = 0) : (ℙ).card ≤ 2 := by
  have h : T.card ≤ ((ctx y X).filter fun t => t.card = 3).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.image l) (fun t ht => ?_) fun s hs t ht e => ?_
    · have hc : (t.image l).card = 3 := by rw [Finset.card_image_of_injOn (hl.mono (Finset.coe_subset.2 (hT t ht).1)), (hT t ht).2]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨S.triple_ctx hc fun a ha b hb n => ?_, hc⟩)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      exact ho t ht i hi j hj fun e => n (by rw [e])
    · have := (hl.image_eq_image_iff (Finset.coe_subset.2 (hT s hs).1) (Finset.coe_subset.2 (hT t ht).1)).1 (by simpa using congrArg (fun u : Finset (Act y X) => (u : Set (Act y X))) e)
      exact_mod_cast this
  have := S.full_add
  have := S.flat_le_pairs
  omega

/-- **"At least eighteen active rays are needed"**, from the searches at 15, 16 and 17, if three rays are horizontal. -/
theorem eighteen (h15 : Enumeration) (h16 : OnlyOne16) (h17 : TwoZeros.Search17With graphs17) (h3 : 3 ≤ (ℙ).card) : 18 ≤ Fintype.card (Act y X) := by
  have a := h15.1 _ _ _ _ S.ghz S.active
  by_contra hlt
  obtain h | h | h : Fintype.card (Act y X) = 15 ∨ Fintype.card (Act y X) = 16 ∨ Fintype.card (Act y X) = 17 := by omega
  · obtain ⟨l, hl, hP⟩ := h15.2 _ _ _ _ S.ghz S.active h
    have := S.flat_two hl.injOn (T := FifteenActive.triples) (by decide) (by decide) hP.triple
    omega
  · obtain ⟨l, hl, hP⟩ := h16 _ _ _ _ S.ghz S.active h S.bases_sub S.least
    have := S.flat_two hl.injOn (T := SeventeenActive.triples16) (by decide) (by decide) hP.triple
    omega
  · obtain ⟨g, hg, l, hl, hP, hC⟩ := h17 _ _ _ _ ⟨S.ghz, S.active, h, S.bases_sub, S.least⟩
    obtain ⟨g10, g8⟩ := ten_contexts g hg
    have hl' : Set.InjOn l (Finset.range 17 : Finset ℕ) := by rw [Finset.coe_range]; exact hl.injOn
    let D : Finset (Finset ℕ) := tri g ∪ (Finset.range g.k).image fun i => {2 * i, 2 * i + 1}
    have two : ∀ i, ({2 * i, 2 * i + 1} : Finset ℕ).card = 2 := fun i => Finset.card_pair (by omega)
    have hD : D.card = triCount g + g.k := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_range, tri_card]
      · intro i j e
        have e : ({2 * i, 2 * i + 1} : Finset ℕ) = {2 * j, 2 * j + 1} := e
        have h1 : 2 * i ∈ ({2 * j, 2 * j + 1} : Finset ℕ) := e ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        omega
      · refine Finset.disjoint_left.2 fun s h1 h2 => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
        have := (mem_tri h1).2.1
        rw [two] at this; omega
    have sub : ∀ s ∈ D, s ⊆ Finset.range 17 := by
      intro s hs
      rcases Finset.mem_union.1 hs with h | h
      · exact (mem_tri h).1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have := Finset.mem_range.1 hi
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
    have : D.card ≤ (ctx y X).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.image l) (fun t ht => ?_) fun s hs t ht e => ?_
      · rcases Finset.mem_union.1 (Finset.mem_coe.1 ht) with h | h
        · obtain ⟨p1, p2, p3⟩ := mem_tri h
          refine Finset.mem_coe.2 (S.triple_ctx (by rw [Finset.card_image_of_injOn (hl'.mono (Finset.coe_subset.2 p1)), p2]) fun a ha b hb n => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
          have i1 := Finset.mem_range.1 (p1 hi)
          have j1 := Finset.mem_range.1 (p1 hj)
          rcases p3 i hi j hj fun e => n (by rw [e]) with k | k
          · exact hP.orth i i1 j j1 k
          · rw [real_inner_comm]; exact hP.orth j j1 i i1 k
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
          have : ({l (2 * i), l (2 * i + 1)} : Finset (Act y X)) ∈ (ctx y X : Set (Finset (Act y X))) := by
            obtain ⟨t, ht, h⟩ := hC i (Finset.mem_range.1 hi)
            convert ht; ext w; rw [h w]; simp
          have e : ({2 * i, 2 * i + 1} : Finset ℕ).image l = {l (2 * i), l (2 * i + 1)} := by ext; simp
          simp only [e]; convert this
      · have := (hl'.image_eq_image_iff (Finset.coe_subset.2 (sub s hs)) (Finset.coe_subset.2 (sub t ht))).1 (by simpa using congrArg (fun u : Finset (Act y X) => (u : Set (Act y X))) e)
        exact_mod_cast this
    have := S.ctx_card
    omega

theorem act_card : Fintype.card (Act y X) + (ℙ).card = Fintype.card Y := by
  rw [Fintype.card_subtype_compl (fun a => a ∈ ℙ), Fintype.card_coe]
  have := Finset.card_le_univ ℙ
  omega

end Blocks
end NineCover
