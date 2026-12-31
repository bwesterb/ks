import OneLowPair.Count
import SevenFrames.Main
import TwelveThroughThirty.Eight

/-!
# Seven and eight of the nine bases (math-model 056ab, sections 2 and 3)

* `no_transverse`: with at most two active ordinary rays no three disjoint bases of the nine supply an orthogonal triple;
* `seven`: seven of the nine bases, at most one sharing pair, every disjoint pair in contact, at most one active extra neighbour at each active
  ordinary ray: impossible (057e, a theorem of the library `SevenFrames`);
* `eight`: eight pairwise disjoint ones of the nine miss at least four contacts (057k, hypothesis `LastPattern.EightBound`).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate ActivePairs
open BowTies (IsRays)

namespace OneLowPair

variable {V : Type} [Fintype V] {x : V → E} {o u v s h z : V} {F t : Finset V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma onRay_iff (hx : IsRays x) : SevenFrames.OnRay (x u) (x v) ↔ u = v := by
  constructor
  · rintro ⟨r, hr⟩
    by_contra n
    exact hx.not_parallel v u (Ne.symm n) r hr
  · rintro rfl; exact ⟨1, (one_smul ℝ _).symm⟩

namespace Setting
variable (S : Setting x o)
include S

/-- **No orthogonal triple across three disjoint bases** of the nine, if `q ≤ 2`. -/
lemma no_transverse (q2 : (active2 x o).card ≤ 2) {A B C : Finset V} (hA : A ∈ off x o) (hB : B ∈ off x o) (hC : C ∈ off x o)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C) {a b c : V} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (ab : (G).Adj a b) (ac : (G).Adj a c) (bc : (G).Adj b c) : False := by
  have T := triangle ab ac bc
  have To : ({a, b, c} : Finset V) ∈ off x o := mem_off.2 ⟨T, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(ne_of_off hA ha).symm, (ne_of_off hB hb).symm, (ne_of_off hC hc).symm⟩⟩
  have aQ := S.crossing To hA (by rintro rfl; exact Finset.disjoint_left.1 dAB (by simp : b ∈ _) hb) (by simp) ha
  have bQ := S.crossing To hB (by rintro rfl; exact Finset.disjoint_left.1 dAB ha (by simp : a ∈ _)) (by simp) hb
  have cQ := S.crossing To hC (by rintro rfl; exact Finset.disjoint_left.1 dAC ha (by simp : a ∈ _)) (by simp) hc
  have : ({a, b, c} : Finset V) ⊆ active2 x o := by simp [Finset.insert_subset_iff, *]
  have := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨a, b, c, ab.ne, ac.ne, bc.ne, rfl⟩] at this
  omega

/-- **Eight disjoint ones of the nine bases miss at least four contacts** (057k). -/
theorem eight (H : LastPattern.EightBound) (q2 : (active2 x o).card ≤ 2) {R : Finset (Finset V)} (hR : R ⊆ off x o) (c : R.card = 8)
    (hd : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) : 4 ≤ (geo x R).card := by
  rw [geo_card]
  refine TwelveThroughThirty.eight_untouched H S.ks (show (bases G).card ≤ 12 from S.twelve.le)
    (hR.trans (Finset.filter_subset _ _)) c hd ?_
  intro s hs t ht r hr d1 d2 d3 a ha b hb c hc k
  exact S.no_transverse q2 (hR hs) (hR ht) (hR hr) d1 d2 d3 ha hb hc ((adj_iff S.hx).2 k.1) ((adj_iff S.hx).2 k.2.1) ((adj_iff S.hx).2 k.2.2)

/-- **Seven of the nine bases cannot have all contacts** (from 057e): at most one pair of them has a common ray, `q ≤ 2`, and every active ordinary ray
has at most one active extra neighbour. -/
theorem seven (q2 : (active2 x o).card ≤ 2) (e1 : ∀ s ∈ active2 x o, (activeExtra x o s).card ≤ 1) {R : Finset (Finset V)} (hR : R ⊆ off x o)
    (c : R.card = 7) (hone : ∀ A ∈ R, ∀ B ∈ R, ∀ C ∈ R, ∀ D ∈ R, A ≠ B → C ≠ D → ¬Disjoint A B → ¬Disjoint C D →
      ({A, B} : Finset (Finset V)) = {C, D}) (hcon : ∀ A ∈ R, ∀ B ∈ R, Disjoint A B → ∃ a ∈ A, ∃ b ∈ B, (G).Adj a b) : False := by
  have hx := S.hx
  have hb : ∀ {t}, t ∈ R → t ∈ bases G := fun ht => (mem_off.1 (hR ht)).1
  -- names for the bases and their rays
  let P : Fin 7 → Finset V := fun i => ((Finset.equivFinOfCardEq c).symm i : Finset V)
  have Pm : ∀ i, P i ∈ R := fun i => ((Finset.equivFinOfCardEq c).symm i).2
  have Pi : Function.Injective P := fun i j e => (Finset.equivFinOfCardEq c).symm.injective (Subtype.ext e)
  have c3 : ∀ i, (P i).card = 3 := fun i => (mem_bases.1 (hb (Pm i))).2
  let f : Fin 7 → Fin 3 → V := fun i a => ((Finset.equivFinOfCardEq (c3 i)).symm a : V)
  have fm : ∀ i a, f i a ∈ P i := fun i a => ((Finset.equivFinOfCardEq (c3 i)).symm a).2
  have fi : ∀ i, Function.Injective (f i) := fun i a b e => (Finset.equivFinOfCardEq (c3 i)).symm.injective (Subtype.ext e)
  have fs : ∀ i, ∀ v ∈ P i, ∃ a, f i a = v := fun i v hv => ⟨Finset.equivFinOfCardEq (c3 i) ⟨v, hv⟩, by simp [f]⟩
  have apart : ∀ i j, SevenFrames.Apart (fun a => x (f i a)) (fun a => x (f j a)) ↔ Disjoint (P i) (P j) := by
    intro i j
    rw [Finset.disjoint_left]
    constructor
    · intro h v h1 h2
      obtain ⟨a, rfl⟩ := fs i v h1
      obtain ⟨b, hb⟩ := fs j _ h2
      exact h a b ((onRay_iff hx).2 hb.symm)
    · intro h a b k
      have k := (onRay_iff hx).1 k
      exact h (fm i a) (k ▸ fm j b)
  obtain ⟨-, σ, τ, hs, hd⟩ := SevenFrames.sevenBases (fun i a => x (f i a))
    (fun i => ⟨fun a => hx.ne_zero _, fun a b n => (adj_in (hb (Pm i)) (fm i a) (fm i b) fun e => n (fi i e)).2⟩)
    (fun i j n h => by
      have : P i = P j := Finset.eq_of_subset_of_card_le (fun v hv => by
        obtain ⟨a, rfl⟩ := fs i v hv
        obtain ⟨b, hb⟩ := h a
        rw [(onRay_iff hx).1 hb]; exact fm j b) (by rw [c3, c3])
      exact n (Pi this))
    (fun i j k l ij kl h1 h2 => by
      rw [apart] at h1 h2
      have e := hone _ (Pm i) _ (Pm j) _ (Pm k) _ (Pm l) (fun e => ij.ne (Pi e)) (fun e => kl.ne (Pi e)) h1 h2
      have m1 : P i ∈ ({P k, P l} : Finset (Finset V)) := e ▸ by simp
      have m2 : P j ∈ ({P k, P l} : Finset (Finset V)) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> have m1 := Pi m1 <;> have m2 := Pi m2 <;> subst m1 <;> subst m2
      exacts [absurd ij (lt_irrefl _), ⟨rfl, rfl⟩, absurd (ij.trans kl) (lt_irrefl _), absurd ij (lt_irrefl _)])
    (fun i j h => by
      obtain ⟨a, ha, b, hb, k⟩ := hcon _ (Pm i) _ (Pm j) ((apart i j).1 h)
      obtain ⟨a, rfl⟩ := fs i a ha
      obtain ⟨b, rfl⟩ := fs j b hb
      exact ⟨a, b, k.2⟩)
    (fun i j k h1 h2 h3 a b c h => by
      exact S.no_transverse q2 (hR (Pm i)) (hR (Pm j)) (hR (Pm k)) ((apart i j).1 h1) ((apart i k).1 h2) ((apart j k).1 h3) (fm i a) (fm j b) (fm k c)
        ((adj_iff hx).2 h.1) ((adj_iff hx).2 h.2.1) ((adj_iff hx).2 h.2.2))
  -- the shared ray `z` and its contacts with three further bases
  have n56 : P (σ 5) ≠ P (σ 6) := fun e => absurd (σ.injective (Pi e)) (by decide)
  have es : f (σ 5) (τ 5 0) = f (σ 6) (τ 6 0) := (onRay_iff hx).1 hs
  set z := f (σ 5) (τ 5 0) with hz
  have z5 : z ∈ P (σ 5) := fm _ _
  have z6 : z ∈ P (σ 6) := es ▸ fm _ _
  have zQ := S.crossing (hR (Pm _)) (hR (Pm _)) n56 z5 z6
  have share56 : ¬Disjoint (P (σ 5)) (P (σ 6)) := fun d => Finset.disjoint_left.1 d z5 z6
  let g : Fin 3 → Fin 7 := ![0, 1, 2]
  have g1 : ∀ i, g i ≠ 5 ∧ g i ≠ 6 ∧ SevenFrames.shown 5 (g i) = 0 := by decide
  have g2 : Function.Injective g := by decide
  let y : Fin 3 → V := fun i => f (σ (g i)) (τ (g i) (SevenFrames.shown (g i) 5))
  have ym : ∀ i, y i ∈ P (σ (g i)) := fun i => fm _ _
  have zy : ∀ i, (G).Adj z (y i) := fun i => by
    obtain ⟨h1, h2, h3⟩ := g1 i
    have := hd 5 (g i) h1.symm (fun k => h2 k.2) (fun k => absurd k.1 (by decide))
    rw [h3] at this
    exact (adj_iff hx).2 this
  have dis : ∀ i j : Fin 7, i ≠ j → ¬(i ∈ ({5, 6} : Finset (Fin 7)) ∧ j ∈ ({5, 6} : Finset (Fin 7))) → Disjoint (P (σ i)) (P (σ j)) := by
    intro i j n h
    by_contra hc
    have e := hone _ (Pm (σ i)) _ (Pm (σ j)) _ (Pm (σ 5)) _ (Pm (σ 6)) (fun e => n (σ.injective (Pi e))) n56 hc share56
    have mm : ∀ k, P (σ k) ∈ ({P (σ 5), P (σ 6)} : Finset (Finset V)) → k ∈ ({5, 6} : Finset (Fin 7)) := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      exact hk.imp (fun e => σ.injective (Pi e)) (fun e => σ.injective (Pi e))
    exact h ⟨mm i (e ▸ by simp), mm j (e ▸ by simp)⟩
  have yi : Function.Injective y := by
    intro i j e
    by_contra n
    refine Finset.disjoint_left.1 (dis (g i) (g j) (fun e => n (g2 e)) fun h => ?_) (ym i) (e ▸ ym j)
    have := h.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim (g1 i).1 (g1 i).2.1
  obtain ⟨A, B, nAB, hA, hB, zA, zB, all⟩ := S.two_bases zQ
  have only : ∀ t ∈ bases G, z ∈ t → t = P (σ 5) ∨ t = P (σ 6) := by
    intro t ht zt
    have a5 := all _ (hb (Pm (σ 5))) z5
    have a6 := all _ (hb (Pm (σ 6))) z6
    rcases all t ht zt with rfl | rfl <;> rcases a5 with a5 | a5 <;> rcases a6 with a6 | a6
    exacts [Or.inl a5.symm, Or.inl a5.symm, Or.inr a6.symm, absurd (a5.trans a6.symm) n56, absurd (a5.trans a6.symm) n56, Or.inr a6.symm,
      Or.inl a5.symm, Or.inl a5.symm]
  have ex : ∀ i, Extra G (y i) z := by
    intro i
    refine ⟨(zy i).symm, ?_⟩
    rintro ⟨t, ht, yt, zt⟩
    have g5 : ∀ k ∈ ({5, 6} : Finset (Fin 7)), g i ≠ k := fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      exacts [(g1 i).1, (g1 i).2.1]
    have ng : g i ∉ ({5, 6} : Finset (Fin 7)) := fun h => g5 _ h rfl
    rcases only t ht zt with rfl | rfl
    · exact Finset.disjoint_left.1 (dis (g i) 5 (g1 i).1 fun h => ng h.1) (ym i) yt
    · exact Finset.disjoint_left.1 (dis (g i) 6 (g1 i).2.1 fun h => ng h.1) (ym i) yt
  -- at most one of the three is active and at most one is not
  have za := (mem_active2.1 zQ).1
  have a1 : (Finset.univ.filter fun i => Act G o (y i)).card ≤ 1 := by
    refine le_trans ?_ (e1 z zQ)
    rw [← Finset.card_image_of_injective _ yi]
    refine Finset.card_le_card (Finset.image_subset_iff.2 fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2, ex i⟩)
  have a2 : (Finset.univ.filter fun i => ¬Act G o (y i)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => yi ?_
    have foot : ∀ i, ¬Act G o (y i) → (G).Adj o (y i) := fun i h => by
      by_contra k
      exact h ⟨ne_of_off (hR (Pm _)) (ym i), k⟩
    exact normal_unique hx za.1 (foot j (Finset.mem_filter.1 hj).2) (zy j) (foot i (Finset.mem_filter.1 hi).2) (zy i)
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) (fun i => Act G o (y i))
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end Setting

end OneLowPair
