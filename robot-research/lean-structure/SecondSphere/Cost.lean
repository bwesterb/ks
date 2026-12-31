import SecondSphere.Basic

/-! # What `W = 1` means (052h, section 1): the two cases -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V}

/-- The untouched bases with the mark `m`. -/
noncomputable def at' (G : SimpleGraph V) (x m : V) : Finset (Finset V) := {t ∈ unt G x | m ∈ t}

/-- A mark on an edge of the second sphere marks `r - 1` bases. -/
lemma Sys.r_mark (H : Sys G) {m m' : V} (hm : m ∈ second G x) (hm' : m' ∈ second G x) (e : G.Adj m m') : r G m = (at' G x m).card + 1 := by
  obtain ⟨p, xp, pm, pm'⟩ := parent H.nr hm hm' e
  have hb := base_of pm pm' e
  have : ({t ∈ bases G | m ∈ t} : Finset (Finset V)) = insert {p, m, m'} (at' G x m) := by
    ext t
    simp only [at', Finset.mem_filter, Finset.mem_insert, mem_unt]
    constructor
    · rintro ⟨ht, mt⟩
      by_cases h : ∃ q ∈ t, G.Adj x q
      · left
        obtain ⟨q, qt, xq⟩ := h
        have qm : q ≠ m := fun e => (mem_second.1 hm).2.1 (e ▸ xq)
        obtain rfl := H.sq xq (adj_of ht mt qt qm.symm) xp pm.symm (mem_second.1 hm).1.symm
        exact base_unique H.h4 ht hb qm qt mt (by simp) (by simp)
      · push Not at h
        refine .inr ⟨⟨ht, fun u hu => ⟨fun e => ?_, h u hu⟩⟩, mt⟩
        exact h m mt (e ▸ adj_of ht hu mt (e ▸ (mem_second.1 hm).1.symm))
    · rintro (rfl | h)
      · exact ⟨hb, by simp⟩
      · exact ⟨h.1.1, h.2⟩
  rw [r, mult, this, Finset.card_insert_of_notMem]
  intro h
  exact ((mem_unt.1 (Finset.mem_filter.1 h).1).2 p (by simp)).2 xp

lemma mark_at {m : V} (hm : m ∈ second G x) {t : Finset V} : t ∈ at' G x m ↔ Mark G x m t := by
  simp only [at', Finset.mem_filter]; exact ⟨fun h => ⟨h.1, hm, h.2⟩, fun h => ⟨h.un, h.mem⟩⟩

/-- The edges of the second sphere. -/
noncomputable def se (G : SimpleGraph V) (x : V) : Finset (Sym2 V) := {e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ second G x}

lemma mem_se {m m' : V} : s(m, m') ∈ se G x ↔ m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' := by
  simp only [se, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]; tauto

lemma W_eq : W G x = far G x + ∑ e ∈ se G x, cost G e := by unfold W se; congr!

lemma Sys.cost_eq (H : Sys G) {m m' : V} (hm : m ∈ second G x) (hm' : m' ∈ second G x) (e : G.Adj m m') :
    cost G s(m, m') = min (at' G x m).card (at' G x m').card := by
  simp only [cost, Sym2.lift_mk]; rw [H.r_mark hm hm' e, H.r_mark hm' hm e.symm]; rfl

/-- The bases counted by `U` are the untouched ones without a mark. -/
lemma far_eq : far G x = ({t ∈ unt G x | ∀ m ∈ t, m ∉ second G x} : Finset (Finset V)).card := by
  unfold far; congr 1; ext t
  simp only [Finset.mem_filter, mem_unt]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨⟨h, fun u hu => ⟨(k u hu).1, (k u hu).2.1⟩⟩, fun m hm hs => by obtain ⟨-, -, p, a, b⟩ := mem_second.1 hs; exact (k m hm).2.2 p a b⟩
  · rintro ⟨⟨h, k⟩, s⟩
    exact ⟨h, fun u hu => ⟨(k u hu).1, (k u hu).2, fun p a b => s u hu (mem_second.2 ⟨(k u hu).1, (k u hu).2, p, a, b⟩)⟩⟩

/-- What fails for a selection: both ends of an edge are blocked, or a base loses its mark. -/
def Fails (G : SimpleGraph V) (x : V) (Y : Finset V) : Prop :=
  (∃ m m', m ∈ second G x ∧ m' ∈ second G x ∧ G.Adj m m' ∧ (∃ y ∈ Y, G.Adj y m) ∧ ∃ y ∈ Y, G.Adj y m') ∨
    ∃ t m, Mark G x m t ∧ (∀ y ∈ Y, y ∉ t) ∧ ∃ y ∈ Y, G.Adj y m

/-- **The one missed base `B`** when `W = 1`.  Case 1 of the text: `B` has no mark.  Case 2: `B` is the only base with the mark `h'`, and the partner `h` of `h'` is a mark
too.  `rep`: every set of farther vertices without edges that meets `B` fails; in case 2 also every such set that meets all bases with the mark `h`. -/
structure Spec (G : SimpleGraph V) (x : V) (B : Finset V) : Prop where
  un : B ∈ unt G x
  mkd : ∀ t ∈ unt G x, t ≠ B → ∃ m, Mark G x m t
  uni : ∀ h' t, h' ∈ B → Mark G x h' t → t = B
  par : ∀ h', Mark G x h' B → ∃ h t, Mark G x h t ∧ G.Adj h h'
  rep : ∀ Y : Finset V, (∀ y ∈ Y, y ∈ fr G x) → (∀ y ∈ Y, ∀ y' ∈ Y, ¬G.Adj y y') →
    ((∃ y ∈ Y, y ∈ B) ∨ ∃ h', Mark G x h' B ∧ ∀ h t, Mark G x h t → G.Adj h h' → ∃ y ∈ Y, y ∈ t) → Fails G x Y

/-- **`W ≥ 1`** (052e), again. -/
theorem Sys.W_pos (H : Sys G) (un : GraphUncolourable G (bases G)) : 1 ≤ W G x := by
  rw [W_eq]
  rcases H.repair (x := x) un ∅ (by simp) (by simp) with ⟨m, m', -, -, -, ⟨y, hy, -⟩, -⟩ | ⟨t, ht, -, h⟩ | ⟨m, m', t, t', h1, h2, a, -⟩
  · simp at hy
  · have : 1 ≤ far G x := by
      rw [far_eq]; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, fun m hm hs => by obtain ⟨y, hy, -⟩ := h m hm hs; simp at hy⟩⟩
    omega
  · have : cost G s(m, m') ≤ ∑ e ∈ se G x, cost G e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_se.2 ⟨h1.s, h2.s, a⟩)
    rw [H.cost_eq h1.s h2.s a] at this
    have p1 : 0 < (at' G x m).card := Finset.card_pos.2 ⟨t, (mark_at h1.s).2 h1⟩
    have p2 : 0 < (at' G x m').card := Finset.card_pos.2 ⟨t', (mark_at h2.s).2 h2⟩
    have := lt_min p1 p2
    omega

/-- **The two cases** of section 1.  In case 2, if `h` marks only one base `B'`, the two directions can be exchanged. -/
theorem Sys.cases (H : Sys G) (un : GraphUncolourable G (bases G)) (hW : W G x ≤ 1) :
    ∃ B, Spec G x B ∧ ((∀ b ∈ B, b ∈ fr G x) ∨ ∃ h h', Mark G x h' B ∧ G.Adj h h' ∧ h ∈ second G x ∧
      ∀ B', Mark G x h B' → (∀ t, Mark G x h t → t = B') → Spec G x B') := by
  have h1 := H.W_pos (x := x) un
  rw [W_eq] at h1 hW
  by_cases hf : far G x = 0
  · -- case 2
    have nomark : ∀ t ∈ unt G x, ∃ m, Mark G x m t := fun t ht => by
      rw [far_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hf
      have := hf ht; push Not at this
      obtain ⟨m, a, b⟩ := this
      exact ⟨m, ht, b, a⟩
    obtain ⟨e, he, ce⟩ : ∃ e ∈ se G x, cost G e ≠ 0 := by
      by_contra hn; push Not at hn; rw [Finset.sum_eq_zero hn] at h1; omega
    have c1 : cost G e ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he).trans (by omega : ∑ e ∈ se G x, cost G e ≤ 1)
    have only : ∀ e' ∈ se G x, cost G e' ≠ 0 → e' = e := fun e' he' ce' => by
      by_contra ne
      have := Finset.sum_le_sum_of_subset (f := cost G) (show {e', e} ⊆ se G x by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      rw [Finset.sum_pair ne] at this; omega
    obtain ⟨h, h', rfl, hc⟩ : ∃ h h', e = s(h, h') ∧ (at' G x h').card ≤ (at' G x h).card := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases le_total (at' G x a).card (at' G x b).card with l | l
        · exact ⟨b, a, Sym2.eq_swap, l⟩
        · exact ⟨a, b, rfl, l⟩
    obtain ⟨sh, sh', a⟩ := mem_se.1 he
    rw [H.cost_eq sh sh' a, min_eq_right hc] at c1 ce
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 (show (at' G x h').card = 1 by omega)
    have mB : ∀ t, Mark G x h' t ↔ t = B := fun t => by rw [← mark_at sh', hB, Finset.mem_singleton]
    obtain ⟨T, hT⟩ := Finset.card_pos.1 (show 0 < (at' G x h).card by omega)
    have mT := (mark_at sh).1 hT
    -- the same for both directions
    have gen : ∀ h h' B, h ∈ second G x → h' ∈ second G x → G.Adj h h' → s(h, h') ∈ se G x → (∀ e' ∈ se G x, cost G e' ≠ 0 → e' = s(h, h')) →
        (∀ t, Mark G x h' t ↔ t = B) → (∃ T, Mark G x h T) → Spec G x B := by
      intro h h' B sh sh' a he only mB ⟨T, mT⟩
      have mBB := (mB B).2 rfl
      refine ⟨mBB.un, fun t ht _ => nomark t ht, fun b t hb hm => ?_, fun b hb => ?_, fun Y hY ind hit => ?_⟩
      · obtain rfl := H.mark ⟨mBB.un, hm.s, hb⟩ mBB
        exact (mB t).1 hm
      · obtain rfl := H.mark hb mBB
        exact ⟨h, T, mT, a⟩
      · rcases H.repair un Y hY ind with h1 | ⟨t, ht, d, h1⟩ | ⟨m, m', t, t', h1, h2, a', hn⟩
        · exact .inl h1
        · obtain ⟨m, hm⟩ := nomark t ht
          exact .inr ⟨t, m, hm, d, h1 m hm.mem hm.s⟩
        · exfalso
          have ne : cost G s(m, m') ≠ 0 := by
            rw [H.cost_eq h1.s h2.s a']
            exact (lt_min (Finset.card_pos.2 ⟨t, (mark_at h1.s).2 h1⟩) (Finset.card_pos.2 ⟨t', (mark_at h2.s).2 h2⟩)).ne'
          have eq := only _ (mem_se.2 ⟨h1.s, h2.s, a'⟩) ne
          rw [Sym2.eq_iff] at eq
          have key : ∃ tB th, tB = B ∧ Mark G x h th ∧ ∀ y ∈ Y, y ∉ tB ∧ y ∉ th := by
            rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨t', t, (mB _).1 h2, h1, fun y hy => ⟨(hn y hy).2.1, (hn y hy).1⟩⟩
            · exact ⟨t, t', (mB _).1 h1, h2, fun y hy => ⟨(hn y hy).1, (hn y hy).2.1⟩⟩
          obtain ⟨tB, th, rfl, mh, k⟩ := key
          rcases hit with ⟨y, hy, yB⟩ | ⟨b, hb, hall⟩
          · exact (k y hy).1 yB
          · obtain rfl := H.mark hb mBB
            obtain ⟨y, hy, yt⟩ := hall h th mh a
            exact (k y hy).2 yt
    refine ⟨B, gen h h' B sh sh' a he only mB ⟨T, mT⟩, .inr ⟨h, h', (mB B).2 rfl, a, sh, fun B' hB' u => ?_⟩⟩
    refine gen h' h B' sh' sh a.symm (Sym2.eq_swap ▸ he) (fun e' he' c => (only e' he' c).trans Sym2.eq_swap) (fun t => ⟨u t, fun e => e ▸ hB'⟩) ⟨B, (mB B).2 rfl⟩
  · -- case 1
    have f1 : far G x = 1 := by omega
    have c0 : ∑ e ∈ se G x, cost G e = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at c0
    rw [far_eq] at f1
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 f1
    have mB : ∀ t, (t ∈ unt G x ∧ ∀ m ∈ t, m ∉ second G x) ↔ t = B := fun t => by rw [← Finset.mem_singleton, ← hB, Finset.mem_filter]
    obtain ⟨uB, nB⟩ := (mB B).2 rfl
    refine ⟨B, ⟨uB, fun t ht ne => ?_, fun b t hb hm => absurd hm.s (nB b hb), fun b hb => absurd hb.s (nB b hb.mem), fun Y hY ind hit => ?_⟩,
      .inl fun b hb => (s_or_f uB hb).resolve_left (nB b hb)⟩
    · by_contra h
      push Not at h
      exact ne ((mB t).1 ⟨ht, fun m hm hs => h m ⟨ht, hs, hm⟩⟩)
    · have hit : ∃ y ∈ Y, y ∈ B := hit.resolve_right fun ⟨b, hb, _⟩ => nB b hb.mem hb.s
      rcases H.repair un Y hY ind with h1 | ⟨t, ht, d, h1⟩ | ⟨m, m', t, t', h1, h2, a', hn⟩
      · exact .inl h1
      · by_cases e : t = B
        · obtain ⟨y, hy, yB⟩ := hit; exact absurd (e ▸ yB) (d y hy)
        · have : ∃ m, Mark G x m t := by
            by_contra h; push Not at h
            exact e ((mB t).1 ⟨ht, fun m hm hs => h m ⟨ht, hs, hm⟩⟩)
          obtain ⟨m, hm⟩ := this
          exact .inr ⟨t, m, hm, d, h1 m hm.mem hm.s⟩
      · exfalso
        have := c0 _ (mem_se.2 ⟨h1.s, h2.s, a'⟩)
        rw [H.cost_eq h1.s h2.s a'] at this
        exact (lt_min (Finset.card_pos.2 ⟨t, (mark_at h1.s).2 h1⟩) (Finset.card_pos.2 ⟨t', (mark_at h2.s).2 h2⟩)).ne' this

end SecondSphere
