import NineTransfer.FormOf
import ActiveProblem.Classify

/-!
# Section 2 of 056ar: the shapes

* `Slot x o`: the labels: one for each active ray of the bases that miss `X`, one for each pair context (its inactive slot).
* `thin`: "join two bases sharing an active ray: a simple subcubic graph with `q` edges and girth at least five".
* `exists_split`: with four or five active rays in two bases the labelled bases are one of the shapes listed in `ActiveProblem`, and the number of inactive labels is `b`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away mem_away
open TwoThreefold CommonMate HeightSupports
open ActiveProblem
open ActiveProblem.Names (slots mem_slots)

set_option linter.unusedSectionVars false

namespace NineTransfer

/-! ### Lists of triples, without geometry -/

section
variable {W : Type} [Fintype W] {γ : Fin 9 → Finset W}

/-- Two triples have a common label. -/
def common (γ : Fin 9 → Finset W) : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧ ∃ v, v ∈ γ i ∧ v ∈ γ j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma two_only (h : Linear γ) {v : W} {i j k : Fin 9} (ij : i ≠ j) (hi : v ∈ γ i) (hj : v ∈ γ j) (hk : v ∈ γ k) : k = i ∨ k = j := by
  by_contra c
  push Not at c
  have s : ({i, j, k} : Finset (Fin 9)) ⊆ Finset.univ.filter fun i => v ∈ γ i := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simpa
  have := Finset.card_le_card s
  have := h.two v
  rw [Finset.card_eq_three.2 ⟨i, j, k, ij, c.1.symm, c.2.symm, rfl⟩] at *
  omega

/-- The labels in two triples are the edges. -/
lemma common_card (h : Linear γ) : (common γ).edgeFinset.card = (Finset.univ.filter fun v => (Finset.univ.filter fun i => v ∈ γ i).card = 2).card := by
  symm
  have ex : ∀ v ∈ Finset.univ.filter (fun v => (Finset.univ.filter fun i => v ∈ γ i).card = 2), ∃ e : Sym2 (Fin 9), e ∈ (common γ).edgeSet ∧ ∀ i ∈ e, v ∈ γ i := by
    intro v hv
    obtain ⟨i, j, n, e⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 hv).2
    have h1 : v ∈ γ i := (Finset.mem_filter.1 (by rw [e]; simp : i ∈ Finset.univ.filter fun i => v ∈ γ i)).2
    have h2 : v ∈ γ j := (Finset.mem_filter.1 (by rw [e]; simp : j ∈ Finset.univ.filter fun i => v ∈ γ i)).2
    refine ⟨s(i, j), ⟨n, v, h1, h2⟩, fun k hk => ?_⟩
    rcases Sym2.mem_iff.1 hk with rfl | rfl <;> assumption
  choose! f f1 f2 using ex
  refine Finset.card_bij (fun v _ => f v) (fun v hv => SimpleGraph.mem_edgeFinset.2 (f1 v hv)) (fun u hu v hv e => ?_) fun e he => ?_
  · have a := f1 u hu
    have b := f2 u hu
    have c := f2 v hv
    rw [← e] at c
    revert a b c
    generalize f u = q
    induction q using Sym2.ind with
    | _ i j => exact fun a b c => h.line i j a.1 _ _ (b i (by simp)) (b j (by simp)) (c i (by simp)) (c j (by simp))
  · have he := SimpleGraph.mem_edgeFinset.1 he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨n, v, h1, h2⟩ := he
      have hv : v ∈ Finset.univ.filter (fun v => (Finset.univ.filter fun i => v ∈ γ i).card = 2) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, le_antisymm (h.two v) ?_⟩
        rw [← Finset.card_pair n]
        exact Finset.card_le_card fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simpa
      refine ⟨v, hv, ?_⟩
      have a := f1 v hv
      have b := f2 v hv
      revert a b
      generalize f v = q
      induction q using Sym2.ind with
      | _ k l =>
        intro a b
        have a1 : k ≠ l := a.1
        have c1 := two_only h n h1 h2 (b k (by simp))
        have c2 := two_only h n h1 h2 (b l (by simp))
        rw [Sym2.eq_iff]
        rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> simp_all

/-- **Any nine such triples with `n` common labels are one of the tables**, up to the order of the triples and the names of the labels. -/
theorem exists_table (h : Linear γ) (ht : Thin (common γ)) {n m : ℕ} (hn : n ≤ 5)
    (hc : (Finset.univ.filter fun v => (Finset.univ.filter fun i => v ∈ γ i).card = 2).card = n) {l : List (Fin 9 → Fin 3 → Fin m)}
    (hl : ∀ g ∈ gr n, ∃ T ∈ l, tableOK T g = true) :
    ∃ T ∈ l, ∃ (σ : Equiv.Perm (Fin 9)) (f : Fin m ≃ W), ∀ a i, a ∈ Finset.univ.image (T i) ↔ f a ∈ γ (σ i) := by
  obtain ⟨g, hg, σ, hσ⟩ := shapes_complete ht n hn (common γ).edgeFinset (fun e he => SimpleGraph.mem_edgeFinset.1 he) (by rw [common_card h, hc])
  obtain ⟨T, hT, ok⟩ := hl g hg
  obtain ⟨t1, t2, t3, t4, t5⟩ := table_spec ok
  have L1 : Linear fun i => Finset.univ.image (T i) := by
    refine ⟨fun i => by convert t1 i, fun a => ?_, fun a => ?_, fun i j n a b h1 h2 h3 h4 => ?_⟩
    · obtain ⟨i, hi⟩ := t2 a; exact ⟨i, by convert hi⟩
    · convert t3 a
    · refine Finset.card_le_one.1 (t4 i j n) a (Finset.mem_inter.2 ⟨?_, ?_⟩) b (Finset.mem_inter.2 ⟨?_, ?_⟩)
      exacts [by convert h1, by convert h2, by convert h3, by convert h4]
  have L2 : Linear fun i => γ (σ.symm i) := by
    refine ⟨fun i => h.three _, fun v => ?_, fun v => ?_, fun i j n a b => h.line _ _ (σ.symm.injective.ne n) a b⟩
    · obtain ⟨i, hi⟩ := h.cover v; exact ⟨σ i, by simpa using hi⟩
    · refine le_trans (le_of_eq ?_) (h.two v)
      exact Finset.card_bij (fun i _ => σ.symm i) (fun i h => by simpa using h) (fun _ _ _ _ e => σ.symm.injective e) fun i h => ⟨σ i, by simpa using h, by simp⟩
  obtain ⟨f, hf⟩ := lists_iso L1 L2 (fun i j n => by
    have b := hσ (σ.symm i) (σ.symm j)
    rw [σ.apply_symm_apply, σ.apply_symm_apply, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at b
    have c : (∃ v, v ∈ γ (σ.symm i) ∧ v ∈ γ (σ.symm j)) ↔ (common γ).Adj (σ.symm i) (σ.symm j) := ⟨fun h => ⟨σ.symm.injective.ne n, h⟩, fun h => h.2⟩
    rw [c, b, ← t5 i j n])
  exact ⟨T, hT, σ.symm, f, fun a i => by convert hf a i⟩

end

/-! ### The labels of a system -/

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-- **The labels**: the active rays of the bases that miss `X`, and "a separate formal label for each inactive slot": one for each pair context. -/
inductive Slot (x : V → E) (o : V) : Type
  /-- an active ray of the bases that miss `X` -/
  | active (v : {v : V // v ∈ activeRays (orthGraph x) o})
  /-- the inactive slot of a pair context -/
  | slot (t : {t : Finset V // t ∈ contexts (orthGraph x) o})

noncomputable instance : Fintype (Slot x o) := Fintype.ofSurjective (Sum.elim Slot.active Slot.slot) fun a => by
  rcases a with v | s
  exacts [⟨Sum.inl v, rfl⟩, ⟨Sum.inr s, rfl⟩]

lemma mem_contexts {t : Finset V} : t ∈ contexts 𝔾 o ↔ t ∈ away 𝔾 o ∧ ∃ h ∈ t, (𝔾).Adj o h := by unfold contexts; simp

lemma mem_activeRays {v : V} : v ∈ activeRays 𝔾 o ↔ Act 𝔾 o v ∧ 1 ≤ mul 𝔾 v := by
  unfold activeRays
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun h => by rw [mulAway_act h]

/-- The inactive ray of a pair context. -/
noncomputable def inactive (t : {t : Finset V // t ∈ contexts (orthGraph x) o}) : V := (mem_contexts.1 t.2).2.choose

lemma inactive_spec (t : {t : Finset V // t ∈ contexts (orthGraph x) o}) : inactive t ∈ t.1 ∧ (𝔾).Adj o (inactive t) := (mem_contexts.1 t.2).2.choose_spec

/-- The ray of a label. -/
noncomputable def rayOf : Slot x o → V
  | Slot.active v => v.1
  | Slot.slot t => inactive t

/-- The label occurs in the base `t`. -/
def InBase (t : Finset V) : Slot x o → Prop
  | Slot.active v => v.1 ∈ t
  | Slot.slot s => s.1 = t

lemma inBase_mem {t : Finset V} {a : Slot x o} (h : InBase t a) : rayOf a ∈ t := by
  rcases a with v | s
  · exact h
  · exact h ▸ (inactive_spec s).1

lemma rayOf_inl (v : {v : V // v ∈ activeRays (orthGraph x) o}) : ¬(𝔾).Adj o v.1 := (mem_activeRays.1 v.2).1.2

lemma inBase_inj {t : Finset V} {a b : Slot x o} (ha : InBase t a) (hb : InBase t b) (e : rayOf a = rayOf b) : a = b := by
  rcases a with v | s <;> rcases b with w | s'
  · exact congrArg Slot.active (Subtype.ext e)
  · exact absurd (by rw [show v.1 = inactive s' from e]; exact (inactive_spec s').2) (rayOf_inl v)
  · exact absurd (by rw [show w.1 = inactive s from e.symm]; exact (inactive_spec s).2) (rayOf_inl w)
  · exact congrArg Slot.slot (Subtype.ext (Eq.trans ha (Eq.symm hb)))

lemma inBase_surj (hK : IsKS x) {t : Finset V} (ht : t ∈ away 𝔾 o) {v : V} (hv : v ∈ t) : ∃ a : Slot x o, InBase t a ∧ rayOf a = v := by
  obtain ⟨hb, ot⟩ := mem_away.1 ht
  by_cases h : (𝔾).Adj o v
  · let s : {t : Finset V // t ∈ contexts (orthGraph x) o} := ⟨t, mem_contexts.2 ⟨ht, v, hv, h⟩⟩
    exact ⟨Slot.slot s, rfl, one_inactive hK ht (inactive_spec s).1 hv (inactive_spec s).2 h⟩
  · exact ⟨Slot.active ⟨v, mem_activeRays.2 ⟨⟨fun e => ot (e ▸ hv), h⟩, Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨hb, hv⟩⟩⟩⟩, hv, rfl⟩

section
variable (S : Nine x o) (β : Fin 9 ≃ {t // t ∈ away (orthGraph x) o})
include S

omit S in
/-- The labels of the base number `i`. -/
noncomputable def lab (β : Fin 9 ≃ {t // t ∈ away (orthGraph x) o}) (i : Fin 9) : Finset (Slot x o) := Finset.univ.filter fun a => InBase (β i).1 a

omit S in
lemma mem_lab {i : Fin 9} {a : Slot x o} : a ∈ lab β i ↔ InBase (β i).1 a := by unfold lab; simp

omit S in
lemma lab_base (i : Fin 9) : (β i).1 ∈ bases 𝔾 := (mem_away.1 (β i).2).1

lemma lab_image (i : Fin 9) : (lab β i).image rayOf = (β i).1 := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact inBase_mem ((mem_lab β).1 ha)
  · intro h; obtain ⟨a, h1, h2⟩ := inBase_surj S.ks (β i).2 h; exact ⟨a, (mem_lab β).2 h1, h2⟩

omit S in
/-- The number of bases with an active ray. -/
lemma lab_mul (v : {v : V // v ∈ activeRays (orthGraph x) o}) : (Finset.univ.filter fun i => Slot.active v ∈ lab β i).card = mul 𝔾 v.1 := by
  have a := (mem_activeRays.1 v.2).1
  unfold mul SixResidual.times
  refine Finset.card_bij (fun i _ => (β i).1) (fun i hi => Finset.mem_filter.2 ⟨lab_base β i, (mem_lab β).1 (Finset.mem_filter.1 hi).2⟩)
    (fun i _ j _ e => β.injective (Subtype.ext e)) fun t ht => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  exact ⟨β.symm ⟨t, act_away a h1 h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_lab β).2 (by rw [β.apply_symm_apply]; exact h2)⟩, by simp⟩

omit S in
lemma lab_one (s : {t : Finset V // t ∈ contexts (orthGraph x) o}) : (Finset.univ.filter fun i => Slot.slot s ∈ lab β i).card = 1 := by
  refine Finset.card_eq_one.2 ⟨β.symm ⟨s.1, (mem_contexts.1 s.2).1⟩, Finset.ext fun i => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton, mem_lab, Equiv.eq_symm_apply, Subtype.ext_iff]
  exact ⟨fun h => Eq.symm h.2, fun h => ⟨Finset.mem_univ _, Eq.symm h⟩⟩

theorem lab_linear : Linear (lab β) where
  three i := by
    rw [← (mem_bases.1 (lab_base β i)).2, ← lab_image S β i]
    exact (Finset.card_image_of_injOn fun a ha b hb e => inBase_inj ((mem_lab β).1 ha) ((mem_lab β).1 hb) e).symm
  cover a := by
    have : 0 < (Finset.univ.filter fun i => a ∈ lab β i).card := by
      rcases a with v | s
      · rw [lab_mul]; exact (mem_activeRays.1 v.2).2
      · rw [lab_one]; norm_num
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  two a := by
    rcases a with v | s
    · rw [lab_mul]; exact S.low _ (mem_activeRays.1 v.2).1
    · rw [lab_one]; norm_num
  line i j n a b h1 h2 h3 h4 := by
    simp only [mem_lab] at h1 h2 h3 h4
    by_contra hab
    exact n (β.injective (Subtype.ext (base_eq (noSquare S.ks) (lab_base β i) (lab_base β j) (fun e => hab (inBase_inj h1 h3 e))
      (inBase_mem h1) (inBase_mem h3) (inBase_mem h2) (inBase_mem h4))))

/-- **"A simple subcubic graph on nine bases with girth at least five."**  "A triangle with three distinct joining rays would identify the bases and a square gives one on
active rays." -/
theorem thin : Thin (common (lab β)) := by
  have L := lab_linear S β
  have adj : ∀ {i : Fin 9} {a b : Slot x o}, a ≠ b → a ∈ lab β i → b ∈ lab β i → (𝔾).Adj (rayOf a) (rayOf b) := fun {i a b} n h1 h2 => by
    have h1 := (mem_lab β).1 h1
    have h2 := (mem_lab β).1 h2
    exact (mem_bases.1 (lab_base β i)).1 _ (inBase_mem h1) _ (inBase_mem h2) fun e => n (inBase_inj h1 h2 e)
  -- a label in two bases is an active ray, so it is determined by its ray
  have act : ∀ {i j : Fin 9} {a : Slot x o}, i ≠ j → a ∈ lab β i → a ∈ lab β j → ∃ v, a = Slot.active v := fun {i j a} n h1 h2 => by
    rcases a with v | s
    · exact ⟨v, rfl⟩
    · exact absurd (β.injective (Subtype.ext (Eq.trans (Eq.symm ((mem_lab β).1 h1)) ((mem_lab β).1 h2)))) n
  have ne : ∀ {a b : Slot x o}, (∃ v, a = Slot.active v) → (∃ v, b = Slot.active v) → a ≠ b → rayOf a ≠ rayOf b := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩ h e; exact h (congrArg Slot.active (Subtype.ext e))
  refine ⟨fun i K hK => ?_, fun i j k => ?_, fun i j k l => ?_⟩
  · have h : ∀ j ∈ K, ∃ v, v ∈ lab β i ∧ v ∈ lab β j := fun j hj => (hK j hj).2
    have : Nonempty (Slot x o) := by
      obtain ⟨a, -⟩ := Finset.card_pos.1 (by rw [L.three i]; norm_num : 0 < (lab β i).card); exact ⟨a⟩
    choose! f f1 f2 using h
    rw [← L.three i]
    refine Finset.card_le_card_of_injOn f f1 fun j hj k hk e => ?_
    rcases two_only L (hK j hj).1 (f1 j hj) (f2 j hj) (by rw [e]; exact f2 k hk) with h | h
    exacts [absurd h.symm (hK k hk).1, h.symm]
  · rintro ⟨n1, u, u1, u2⟩ ⟨n2, v, v1, v2⟩ ⟨n3, w, w1, w2⟩
    have no : ∀ {a : Slot x o}, a ∈ lab β i → a ∈ lab β j → a ∉ lab β k := fun h1 h2 h3 => (two_only L n1 h1 h2 h3).elim n3 n2.symm
    have uv : u ≠ v := by rintro rfl; exact no u1 u2 v2
    have vw : v ≠ w := by rintro rfl; exact no w2 v1 v2
    have uw : u ≠ w := by rintro rfl; exact no u1 u2 w1
    have t := triangle (adj uv u2 v1) (adj uw u1 w2) (adj vw v2 w1)
    have hu := (mem_lab β).1 u2
    have hv := (mem_lab β).1 v1
    have e := base_eq (noSquare S.ks) t (lab_base β j) (fun e => uv (inBase_inj hu hv e)) (by simp) (by simp) (inBase_mem hu) (inBase_mem hv)
    obtain ⟨w', rfl⟩ := act n3 w1 w2
    exact no w2 ((mem_lab β).2 (show w'.1 ∈ (β j).1 by rw [← e]; simp [rayOf])) w1
  · rintro ik jl ⟨n1, u, u1, u2⟩ ⟨n2, v, v1, v2⟩ ⟨n3, w, w1, w2⟩ ⟨n4, z, z1, z2⟩
    have uv : u ≠ v := by rintro rfl; exact (two_only L n1 u1 u2 v2).elim ik.symm n2.symm
    have vw : v ≠ w := by rintro rfl; exact (two_only L n2 v1 v2 w2).elim jl.symm n3.symm
    have wz : w ≠ z := by rintro rfl; exact (two_only L n3 w1 w2 z2).elim ik n4.symm
    have zu : z ≠ u := by rintro rfl; exact (two_only L n4 z1 z2 u2).elim jl n1.symm
    have uw : u ≠ w := by rintro rfl; exact (two_only L n1 u1 u2 w1).elim ik.symm n2.symm
    have vz : v ≠ z := by rintro rfl; exact (two_only L n2 v1 v2 z1).elim jl.symm n3.symm
    exact noSquare S.ks _ _ _ _ (ne (act n1 u1 u2) (act n3 w1 w2) uw) (ne (act n2 v1 v2) (act n4 z1 z2) vz) (adj uv u2 v1) (adj vw v2 w1) (adj wz w2 z1) (adj zu z2 u1)

/-- "... with `q` edges." -/
lemma lab_twofold : (Finset.univ.filter fun a => (Finset.univ.filter fun i => a ∈ lab β i).card = 2).card = (twofold 𝔾 o).card := by
  symm
  refine Finset.card_bij (fun v hv => Slot.active ⟨v, mem_activeRays.2 ⟨(Finset.mem_filter.1 hv).2.1, by rw [(Finset.mem_filter.1 hv).2.2]; norm_num⟩⟩) (fun v hv => ?_)
    (fun v _ w _ e => congrArg Subtype.val (Slot.active.inj e)) fun a ha => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [lab_mul]; exact (Finset.mem_filter.1 hv).2.2⟩
  · have h := (Finset.mem_filter.1 ha).2
    rcases a with v | s
    · rw [lab_mul] at h
      exact ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_activeRays.1 v.2).1, h⟩, rfl⟩
    · rw [lab_one] at h; omega

end

/-- **Labels from a table**, with `b` inactive labels. -/
theorem exists_split (S : Nine x o) {n m : ℕ} (hn : n ≤ 5) (hq : (twofold 𝔾 o).card = n) {l : List (Fin 9 → Fin 3 → Fin m)}
    (hl : ∀ g ∈ gr n, ∃ T ∈ l, tableOK T g = true) :
    ∃ T ∈ l, ∃ ι : Fin m → V, Split x o (triples T) ι ∧ (slots x o ι).card = (contexts 𝔾 o).card := by
  have c9 : (away 𝔾 o).card = 9 := by have := away_card (x := x) (o := o); have := S.nine; omega
  obtain ⟨β⟩ : Nonempty (Fin 9 ≃ {t // t ∈ away 𝔾 o}) := ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact c9)).symm⟩
  obtain ⟨T, hT, σ, f, hf⟩ := exists_table (lab_linear S β) (thin S β) hn (by rw [lab_twofold S β, hq]) hl
  have im : ∀ i, (Finset.univ.image (T i)).image (fun a => rayOf (f a)) = (β (σ i)).1 := fun i => by
    rw [← lab_image S β (σ i)]
    ext v
    simp only [Finset.mem_image (s := Finset.univ.image (T i)), Finset.mem_image (s := lab β (σ i))]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨f a, (hf a i).1 h1, h2⟩, fun ⟨b, h1, h2⟩ => ⟨f.symm b, (hf _ i).2 (by simpa using h1), by simpa using h2⟩⟩
  have row : ∀ s ∈ triples T, ∃ i, s = Finset.univ.image (T i) := fun s hs => by
    unfold triples at hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨i, by congr!⟩
  have mem : ∀ i, Finset.univ.image (T i) ∈ triples T := fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ _, by congr!⟩
  refine ⟨T, hT, fun a => rayOf (f a), ⟨fun a b h e => ?_, fun a h s hs s' hs' h1 h2 => ?_, fun s hs a ha b hb e => ?_, fun s hs s' hs' e => ?_, fun t => ⟨fun h => ?_, ?_⟩,
    fun a => ?_⟩, ?_⟩
  · refine f.injective ?_
    rcases ea : f a with v | s
    · rcases eb : f b with w | s'
      · simp only [ea, eb] at e; exact congrArg Slot.active (Subtype.ext e)
      · refine absurd ?_ h; rw [e, eb]; exact (inactive_spec s').2
    · refine absurd ?_ h; rw [ea]; exact (inactive_spec s).2
  · obtain ⟨i, rfl⟩ := row s hs
    obtain ⟨j, rfl⟩ := row s' hs'
    have h1 := (mem_lab β).1 ((hf a i).1 h1)
    have h2 := (mem_lab β).1 ((hf a j).1 h2)
    rcases ea : f a with v | s
    · rw [ea] at h; exact absurd h (rayOf_inl v)
    · rw [ea] at h1 h2
      rw [σ.injective (β.injective (Subtype.ext (Eq.trans (Eq.symm h1) h2)))]
  · obtain ⟨i, rfl⟩ := row s hs
    exact f.injective (inBase_inj ((mem_lab β).1 ((hf a i).1 ha)) ((mem_lab β).1 ((hf b i).1 hb)) e)
  · obtain ⟨i, rfl⟩ := row s hs
    obtain ⟨j, rfl⟩ := row s' hs'
    rw [im, im] at e
    rw [σ.injective (β.injective (Subtype.ext e))]
  · exact ⟨_, mem (σ.symm (β.symm ⟨t, h⟩)), by rw [im]; simp⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, rfl⟩ := row s hs
    rw [im]; exact (β (σ i)).2
  · obtain ⟨i, hi⟩ := (lab_linear S β).cover (f a)
    exact ⟨_, mem (σ.symm i), (hf a _).2 (by simpa using hi)⟩
  · symm
    refine Finset.card_bij (fun t ht => f.symm (Slot.slot ⟨t, ht⟩)) (fun t ht => ?_) (fun t _ t' _ e => congrArg Subtype.val (Slot.slot.inj (f.symm.injective e))) fun a ha => ?_
    · rw [mem_slots, f.apply_symm_apply]; exact (inactive_spec ⟨t, ht⟩).2
    · have h := mem_slots.1 ha
      rcases ea : f a with v | s
      · rw [ea] at h; exact absurd h (rayOf_inl v)
      · exact ⟨s.1, s.2, by rw [← ea]; simp⟩

end NineTransfer
