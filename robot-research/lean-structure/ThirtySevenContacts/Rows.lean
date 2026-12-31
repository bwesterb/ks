import ThirtySevenContacts.Bins
import ThirtySevenContacts.Joint

/-! # Section 2: the contacts of a row, and the table -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtySevenContacts
open ThirtyFiveContacts hiding InBin
open Polygon (Frame)
open TwoWinners (Winner Separate numContacts contacts mem_contacts contact_unique flip_mem)
open Turns (nx nx_norm nx_zero)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma pair_eq {P : Finset (Finset V)} {A B : Finset V} (hP : P.card = 2) (hA : A ∈ P) (hB : B ∈ P) (n : A ≠ B) : P = {A, B} :=
  (Finset.eq_of_subset_of_card_le (by
    intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact hA
    · rw [Finset.mem_singleton.1 hC]; exact hB) (by rw [hP, Finset.card_pair n])).symm

lemma ne_of_disj {A B : Finset V} {a : V} (d : Disjoint A B) (ha : a ∈ A) : A ≠ B := fun e =>
  Finset.disjoint_left.1 d ha (e ▸ ha)

lemma pair_cases {A B A' B' : Finset V} (h : ({A, B} : Finset (Finset V)) = {A', B'}) : (A = A' ∧ B = B') ∨ (A = B' ∧ B = A') := by
  have : ({A, B} : Set (Finset V)) = {A', B'} := by
    have := congrArg (fun F : Finset (Finset V) => (F : Set (Finset V))) h; simpa using this
  exact Set.pair_eq_pair_iff.1 this

/-- Two bases of a contact determine the edge. -/
lemma edge_unique (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A B A' B' : Finset V} {a b a' b' : V}
    (h : ((A, B), a, b) ∈ contacts x T) (h' : ((A', B'), a', b') ∈ contacts x T) (e : ({A, B} : Finset (Finset V)) = {A', B'}) :
    (A = A' ∧ B = B' ∧ a = a' ∧ b = b') ∨ (A = B' ∧ B = A' ∧ a = b' ∧ b = a') := by
  rcases pair_cases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := contact_unique hx hT h h' rfl
    simp only [Prod.mk.injEq] at this; exact .inl ⟨rfl, rfl, this.2⟩
  · have := contact_unique hx hT h (flip_mem h') rfl
    simp only [TwoWinners.flip, Prod.mk.injEq] at this; exact .inr ⟨rfl, rfl, congrArg Prod.fst this.2, congrArg Prod.snd this.2⟩

lemma IsRow.disj (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b : V} {A : Finset V} {ℬ : Finset (Finset V)} (h : IsRow x T a b A ℬ)
    {B : Finset V} (hB : B ∈ ℬ) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro u hA hB'
  have ub : b ≠ u := fun e => h.hb (e ▸ hA)
  have := TwoWinners.separate_of_rays hx hT A h.hA b h.hb a h.ha u hA h.adj.symm ((hT B (h.sub hB)).isClique (h.mem B hB) hB' ub)
  exact h.nmem B hB (this ▸ hB')

lemma IsRow.contact (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b : V} {A : Finset V} {ℬ : Finset (Finset V)} (h : IsRow x T a b A ℬ)
    {B : Finset V} (hB : B ∈ ℬ) : ((A, B), a, b) ∈ contacts x T :=
  mem_contacts.2 ⟨h.hA, h.sub hB, h.disj hx hT hB, h.ha, h.mem B hB, h.adj⟩

/-- A clash of a contact is a win of the two ends of its edge. -/
lemma clash_win (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A B : Finset V} {a b : V} (h : ((A, B), a, b) ∈ contacts x T) {f : V → ℝ}
    (hc : Clash (orthGraph x) f {A, B}) : Winner f A a ∧ Winner f B b := by
  obtain ⟨A', hA', B', hB', a', b', d, wa, wb, ab⟩ := hc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := mem_contacts.1 h
  dsimp only at h1 h2 h3 h4 h5
  have mT : ∀ {C}, C ∈ ({A, B} : Finset (Finset V)) → C ∈ T := fun {C} hC => by
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact h1
    · rw [Finset.mem_singleton.1 hC]; exact h2
  have e := pair_eq (Finset.card_pair (ne_of_disj h3 h4)) hA' hB' (ne_of_disj d wa.1)
  rcases edge_unique hx hT h (mem_contacts.2 ⟨mT hA', mT hB', d, wa.1, wb.1, ab⟩) e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨wa, wb⟩
  · exact ⟨wb, wa⟩

theorem row_contacts : RowContacts := by
  intro V x T hx hT a b A ℬ h
  refine ⟨fun P hP => ?_, Finset.card_image_of_injOn fun B hB B' hB' e => ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hP
    exact clash_mem h.hA (h.sub hB) (h.disj hx hT hB) h.ha (h.mem B hB) h.adj
  · rcases pair_cases e with ⟨-, q⟩ | ⟨q, -⟩
    · exact q
    · exact absurd (h.mem B' hB') (q ▸ h.hb)
  · rintro f ⟨P, hP, hc⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hP
    have := clash_win hx hT (h.contact hx hT hB) hc
    exact ⟨this.1, B, hB, this.2⟩

/-- Rows of different edges have no contact in common. -/
lemma row_disj (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b a' b' : V} {A A' : Finset V} {ℬ ℬ' : Finset (Finset V)}
    (h : IsRow x T a b A ℬ) (h' : IsRow x T a' b' A' ℬ') (n : s(a, b) ≠ s(a', b')) : Disjoint (row A ℬ) (row A' ℬ') := by
  rw [Finset.disjoint_left]
  intro P hP hP'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hP
  obtain ⟨B', hB', e⟩ := Finset.mem_image.1 hP'
  rcases edge_unique hx hT (h.contact hx hT hB) (h'.contact hx hT hB') e.symm with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
  · exact n rfl
  · exact n Sym2.eq_swap

theorem rectangle : Rectangle := by
  intro V x T hx hT a b hab
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_product, Finset.mem_filter] at h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    have R : IsRow x T a b A {B} := ⟨hab, h1, h2, h3, by simpa using h4, by simpa using h5, by simpa using h6⟩
    have d := R.disj hx hT (Finset.mem_singleton_self B)
    exact Finset.mem_filter.2 ⟨clash_mem h1 h4 d h2 h5 hab, A, by simp, B, by simp, d, a, h2, b, h5, hab, rfl⟩
  · rintro ⟨A, B⟩ h ⟨A', B'⟩ h' e
    simp only [Finset.mem_product, Finset.mem_filter] at h h'
    rcases pair_cases e with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd h.1.2.1 h'.2.2.2
  · intro P hP
    obtain ⟨hP, A, hA, B, hB, d, c, hc, e, he, -, q⟩ := Finset.mem_filter.1 hP
    obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hP).1
    have eP := pair_eq h2 hA hB (ne_of_disj d hc)
    have nA : e ∉ A := fun k => Finset.disjoint_left.1 d k he
    have nB : c ∉ B := Finset.disjoint_left.1 d hc
    rcases Sym2.eq_iff.1 q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(A, B), by simp only [Finset.mem_product, Finset.mem_filter]; exact ⟨⟨hs hA, hc, nA⟩, hs hB, he, nB⟩, eP.symm⟩
    · exact ⟨(B, A), by simp only [Finset.mem_product, Finset.mem_filter]; exact ⟨⟨hs hB, he, nB⟩, hs hA, hc, nA⟩,
        by rw [eP]; exact Finset.pair_comm _ _⟩

/-! ### Chances -/

/-- A win in a base, in the coordinates of a contact. -/
lemma win_angle (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A : Finset V} (hA : A ∈ T) {a : V} (ha : a ∈ A) {y z : E}
    (h : Frame (nx x a) y z) : ∃ α : ℝ, ∀ f : E × E, Winner (fun u => score f.1 f.2 (x u)) A a → f ∈ won (nx x a) y z α := by
  obtain ⟨m, n, -, e, fr⟩ := TwoWinners.mates hT hA ha hx
  have hm : m ∈ A.erase a := by rw [e]; simp
  have hn : n ∈ A.erase a := by rw [e]; simp
  rw [Finset.mem_erase] at hm hn
  have c1 : |⟪y, nx x m⟫_ℝ| ≤ 1 := by have := abs_real_inner_le_norm y (nx x m); rwa [h.nb, fr.nb, one_mul] at this
  obtain ⟨α, -, a1, a2⟩ := mates_at h fr (α := Real.arccos |⟪y, nx x m⟫_ℝ|) (by
    rw [Real.cos_arccos (by linarith [abs_nonneg ⟪y, nx x m⟫_ℝ]) c1, sq_abs])
  refine ⟨α, fun f w => ?_⟩
  have k : ∀ {u w : E}, u = w ∨ u = -w → score f.1 f.2 u = score f.1 f.2 w := by
    rintro u w (rfl | rfl)
    exacts [rfl, score_neg _ _ w]
  show _ < _ ∧ _ < _
  rw [← k a1, ← k a2, score_nx hx, score_nx hx, score_nx hx]
  exact ⟨w.2 m hm.2 hm.1, w.2 n hn.2 hn.1⟩

/-- A row in the coordinates of its edge. -/
lemma row_sub (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b : V} {A : Finset V} {ℬ : Finset (Finset V)} (R : IsRow x T a b A ℬ) :
    ∃ (z : E) (α : ℝ) (β : Finset V → ℝ), Frame (nx x a) (nx x b) z ∧
      {f : E × E | SomeClash (orthGraph x) (fun u => score f.1 f.2 (x u)) (row A ℬ)} ⊆
        won (nx x a) (nx x b) z α ∩ ⋃ B ∈ ℬ, won (nx x b) (nx x a) z (β B) := by
  obtain ⟨z, h⟩ := exists_axis (nx_norm hx.ne_zero a) (nx_norm hx.ne_zero b) (nx_zero R.adj.2)
  have h' : Frame (nx x b) (nx x a) z := ⟨h.nb, h.na, h.nc, (real_inner_comm _ _).trans h.ab, h.bc, h.ac⟩
  obtain ⟨α, hα⟩ := win_angle hx hT R.hA R.ha h
  choose! β hβ using fun B (hB : B ∈ ℬ) => win_angle hx hT (R.sub hB) (R.mem B hB) h'
  refine ⟨z, α, β, h, fun f hf => ?_⟩
  obtain ⟨w, B, hB, w'⟩ := (row_contacts x T hx hT a b A ℬ R).2.2 _ hf
  exact ⟨hα f w, mem_iUnion₂.2 ⟨B, hB, hβ B hB f w'⟩⟩

theorem row_two {c : ℝ} (H : TwoBound c) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b : V} {A : Finset V} {ℬ : Finset (Finset V)}
    (R : IsRow x T a b A ℬ) (k : ℬ.card = 2) : chance x (row A ℬ) ≤ c := by
  obtain ⟨z, α, β, h, sub⟩ := row_sub hx hT R
  obtain ⟨B, B', -, rfl⟩ := Finset.card_eq_two.1 k
  exact (measureReal_mono sub).trans (row_all h (M := 512) _ (fun a b ha hb => by rw [probU_pair]; exact two_off H ha (hb _) (hb _)) α β)

/-- A row of any number `k ≥ 1` of bases, from the bound for `k`. -/
theorem row_many {k : ℕ} {c : ℝ} (k0 : 0 < k) (H : HeightBound k c) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b : V} {A : Finset V}
    {ℬ : Finset (Finset V)} (R : IsRow x T a b A ℬ) (hk : ℬ.card = k) : chance x (row A ℬ) ≤ c := by
  obtain ⟨z, α, β, h, sub⟩ := row_sub hx hT R
  exact (measureReal_mono sub).trans (row_all h (M := 128) ℬ (fun a b ha hb => height_off H (Finset.card_pos.1 (by omega)) hk ha hb) α β)

theorem row_any {c : ℝ} (H : AnyBound c) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {a b : V} {A : Finset V} {ℬ : Finset (Finset V)}
    (R : IsRow x T a b A ℬ) : chance x (row A ℬ) ≤ c := by
  obtain ⟨z, α, β, h, sub⟩ := row_sub hx hT R
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (any_all h H α)
  have : ∀ᵐ f ∂frames, ∀ B ∈ ℬ, f ∈ won (nx x b) (nx x a) z (β B) → f ∈ high (nx x b) :=
    (ae_ball_iff ℬ.countable_toSet).2 fun B _ => won_high h _
  filter_upwards [this] with f hf q
  obtain ⟨q1, q2⟩ := sub q
  obtain ⟨B, hB, q2⟩ := mem_iUnion₂.1 q2
  exact ⟨q1, hf B hB q2⟩

theorem row_table {c₂ c₃ cₐ : ℝ} (H : RectBounds c₂ c₃ cₐ) : RowTable c₂ c₃ cₐ := fun _ _ hx hT _ _ _ _ R =>
  ⟨row_two H.1 hx hT R, row_many (by norm_num) H.2.1 hx hT R, row_any H.2.2 hx hT R⟩

/-- One contact: 063b. -/
lemma clash_one {c : ℝ} (H : ClashBound c) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {P : Finset (Finset V)}
    (hP : P ∈ pairs (orthGraph x) T) : frames.real {f | Clash (orthGraph x) (fun u => score f.1 f.2 (x u)) P} ≤ c := by
  obtain ⟨hP, A, hA, B, hB, d, a, ha, b, hb, ab⟩ := Finset.mem_filter.1 hP
  obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 hP
  have hq : ((A, B), a, b) ∈ contacts x T := mem_contacts.2 ⟨hs hA, hs hB, d, ha, hb, ab⟩
  have := both_end (price_zero H) hx hT hq
  rw [zero_mul, sub_zero] at this
  refine (measureReal_mono fun f hf => ?_).trans this
  rw [mem_setOf_eq, pair_eq h2 hA hB (ne_of_disj d ha)] at hf
  exact clash_win hx hT hq hf

/-- **Pieces and single contacts in the random frame.** -/
theorem budget {c : ℝ} (H : ClashBound c) [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (hG : GraphUncolourable (orthGraph x) T) {k : ℕ} (C : Fin k → Finset (Finset (Finset V))) (hs : ∀ i, C i ⊆ pairs (orthGraph x) T)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    1 ≤ ∑ i, chance x (C i) + c * (numContacts x T - ∑ i, ((C i).card : ℝ)) :=
  joint_count frames (orthGraph x) T (fun f u => score f.1 f.2 (x u)) c (nonempty_bases hT) (TwoWinners.separate_of_rays hx hT)
    (by filter_upwards [no_ties hx] with f hf v u h using hf v u h.ne) hG (fun _ hP => clash_one H hx hT hP) Finset.univ C
    (fun i _ => hs i) fun i _ j _ n => hd i j n

end ThirtySevenContacts
