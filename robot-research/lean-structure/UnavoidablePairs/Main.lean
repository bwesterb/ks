import UnavoidablePairs.Roots
import UnavoidablePairs.Trees7
import UnavoidablePairs.Trees8
import UnavoidablePairs.Fields

/-! # Main theorems: six, seven and eight outsiders (049zi) -/

open Classical TriangleRules EightOutsiders

namespace UnavoidablePairs

variable {V : Type} {G : SimpleGraph V} {Q : Set V}

lemma notq (u : ↥Qᶜ) : (u : V) ∉ Q := u.2

lemma mem7 : ∀ i, i ∈ [0, 1, 2, 3, 4, 5, 6] ↔ i < 7 := by intro i; simp; omega
lemma mem6 : ∀ i, i ∈ [0, 1, 2, 3, 4, 5] ↔ i < 6 := by intro i; simp; omega
lemma mem8 : ∀ i, i ∈ [0, 1, 2, 3, 4, 5, 6, 7] ↔ i < 8 := by intro i; simp; omega

/-- A family with single omissions and at most eight outsiders: two different triangles. -/
theorem two_of_family [Fintype ↥Qᶜ] (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {F : Set (Set V)} (hF : Family G Q 1 F) (h8 : Fintype.card ↥Qᶜ ≤ 8) :
    ∃ a b c p q r, Tri G Q a b c ∧ Tri G Q p q r ∧ ¬((p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ (r = a ∨ r = b ∨ r = c)) := by
  by_cases h0 : ∃ a b c, Tri G Q a b c
  · obtain ⟨a, b, c, t⟩ := h0
    by_cases h : ∀ u v w, Tri G Q u v w → u = a ∨ u = b ∨ u = c
    · exact (no_suffice hF (one_triangle h4 h1 h8 t h)).elim
    · push Not at h
      obtain ⟨u, v, w, t', h⟩ := h
      exact ⟨a, b, c, u, v, w, t, t', fun h' => h'.1.elim h.1 fun h' => h'.elim h.2.1 h.2.2⟩
  · push Not at h0
    exact (no_suffice (hF.mono (by norm_num : 0 ≤ 1)) (no_triangle h4 h1 h8 h0)).elim

/-- The outsiders with numbers, with all conclusions of the case trees. -/
theorem good_of_family [Fintype ↥Qᶜ] (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {F : Set (Set V)} (hF : Family G Q 1 F) (hP : Peeled G Q) {h : ℕ}
    (hc : Fintype.card ↥Qᶜ = h) (h6 : 6 ≤ h) (h8 : h ≤ 8) :
    ∃ e : ↥Qᶜ → ℕ, Function.Injective e ∧ (∀ u, e u < h) ∧ (∀ i < h, ∃ u, e u = i) ∧ Good h (push e (oadj G Q)) (push e (mrel G Q)) (spf G Q e) Q F := by
  obtain ⟨a, b, c, p, q, r, t1, t2, hne⟩ := two_of_family h4 h1 hF (hc.le.trans h8)
  have fin : ∀ {vs : List ℕ}, (∀ i, i ∈ vs ↔ i < h) → Out G Q h (goal h vs) → ∃ e : ↥Qᶜ → ℕ, Function.Injective e ∧ (∀ u, e u < h) ∧
      (∀ i < h, ∃ u, e u = i) ∧ Good h (push e (oadj G Q)) (push e (mrel G Q)) (spf G Q e) Q F := by
    rintro vs hv ⟨e, he, hlt, hs, T0, A, N, M, SL, H, hS, hg⟩
    exact ⟨e, he, hlt, hs, goal_sound H hv hS (fam_of_family h4 h1 hF he hlt) rfl ⟨h6, h8⟩ hg⟩
  have : h = 6 ∨ h = 7 ∨ h = 8 := by omega
  rcases this with rfl | rfl | rfl
  · exact fin mem6 (two_triangles h4 h1 hP hc (by norm_num) mem6 tree_disjoint6 tree_joined6 (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num))
      (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num)) t1 t2 hne)
  · exact fin mem7 (two_triangles h4 h1 hP hc (by norm_num) mem7 tree_disjoint7 tree_joined7 (fun _ => tree_star7) (fun _ => tree_path7)
      (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num)) t1 t2 hne)
  · exact fin mem8 (two_triangles h4 h1 hP hc (by norm_num) mem8 tree_disjoint8 tree_joined8 (fun _ => tree_star8) (fun _ => tree_path8)
      (fun _ => tree_split8) (fun h => absurd h (by norm_num)) t1 t2 hne)

lemma fintype_of {n : ℕ} (hn : Qᶜ.encard = n) : ∃ _ : Fintype ↥Qᶜ, Fintype.card ↥Qᶜ = n := by
  have hf : Qᶜ.Finite := Set.finite_of_encard_le_coe hn.le
  refine ⟨hf.fintype, ?_⟩
  letI := hf.fintype
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hn
  exact_mod_cast hn

theorem six_le (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {F : Set (Set V)} (hF : Family G Q 1 F) : 6 ≤ Qᶜ.encard := by
  by_contra h
  rw [not_le] at h
  have : Qᶜ.encard ≤ 5 := by
    have h' : Qᶜ.encard < (5 : ℕ∞) + 1 := by norm_num; exact h
    exact (ENat.lt_add_one_iff (by simp)).1 h'
  exact no_suffice hF ((EightOutsiders.main V G Q h4 h1).2.1 this)

/-- The number of outsiders: 6, 7 or 8. -/
lemma number_of (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) {F : Set (Set V)} (hF : Family G Q 1 F) (h8 : Qᶜ.encard ≤ 8) :
    ∃ h : ℕ, 6 ≤ h ∧ h ≤ 8 ∧ Qᶜ.encard = h := by
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) h8)
  have h6 := six_le h4 h1 hF
  rw [← hh] at h6 h8
  exact ⟨h, by exact_mod_cast h6, by exact_mod_cast h8, hh.symm⟩

theorem exceptional_of (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) (hlt : ∀ u, e u < 8) (hsurj : ∀ i < 8, ∃ u, e u = i)
    {s : List ℕ} (hs : s ∈ names) (m1 : push e (mrel G Q) (s.getD 1 0) (s.getD 5 0)) (m2 : push e (mrel G Q) (s.getD 3 0) (s.getD 6 0))
    (hA : ∀ i < 8, ∀ j < 8, (push e (oadj G Q) (s.getD i 0) (s.getD j 0) ↔ inShape i j = true)) : Exceptional G Q := by
  obtain ⟨f1, f2, f3⟩ := names_facts s hs
  choose g hg using fun i : Fin 8 => hsurj _ (f1 i i.2)
  have ginj : ∀ i j, (g i : V) = g j → i = j := fun i j h => Fin.ext (f2 i i.2 j j.2 (by rw [← hg i, ← hg j, Subtype.ext h]))
  have gsurj : ∀ v ∉ Q, ∃ i, (g i : V) = v := by
    intro v hv
    obtain ⟨i, hi, h⟩ := f3 _ (hlt ⟨v, hv⟩)
    exact ⟨⟨i, hi⟩, congrArg Subtype.val (he ((hg ⟨i, hi⟩).trans h))⟩
  have gadj : ∀ i j, G.Adj (g i) (g j) ↔ inShape i j = true := by
    intro i j
    rw [← hA i i.2 j j.2, ← hg i, ← hg j, push_iff he]
    exact Iff.rfl
  have mat : ∀ i j : Fin 8, push e (mrel G Q) (s.getD i 0) (s.getD j 0) → ∃ q, Matched G Q (g i) (g j) q := by
    intro i j h
    rw [← hg i, ← hg j, push_iff he] at h
    obtain ⟨a, q, hq, b, c⟩ := h
    exact ⟨q, (g i).2, (g j).2, hq, a, b, c⟩
  refine ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, ?_, ?_, ?_, mat 1 5 m1, mat 3 6 m2⟩
  · have : [(g 0 : V), g 1, g 2, g 3, g 4, g 5, g 6, g 7] = [0, 1, 2, 3, 4, 5, 6, 7].map fun i : Fin 8 => (g i : V) := rfl
    rw [this]
    exact List.Nodup.map (fun i j h => ginj i j h) (by decide)
  · intro v
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ := gsurj v hv
      fin_cases i <;> simp
    · intro hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact notq _
  · intro v hv w hw
    obtain ⟨i, rfl⟩ := gsurj v hv
    obtain ⟨j, rfl⟩ := gsurj w hw
    have key : ∀ i j k l : Fin 8, (s((g i : V), (g j : V)) = s((g k : V), (g l : V))) ↔ s(i, j) = s(k, l) := by
      intro i j k l
      rw [Sym2.eq_iff, Sym2.eq_iff]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact .inl ⟨ginj _ _ a, ginj _ _ b⟩
        · exact .inr ⟨ginj _ _ a, ginj _ _ b⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
    rw [gadj]
    simp only [List.mem_cons, List.not_mem_nil, or_false, key]
    exact shape_facts i j

/-- An outsider without a neighbour in `Q` has three among the outsiders. -/
lemma bare_three (hP : Peeled G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {u : ↥Qᶜ} (hu : ∀ q ∈ Q, ¬G.Adj u q) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ push e (oadj G Q) (e u) a ∧ push e (oadj G Q) (e u) b ∧ push e (oadj G Q) (e u) c := by
  obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := hP.degree u u.2
  have qa : a ∉ Q := fun h => hu a h ha
  have qb : b ∉ Q := fun h => hu b h hb
  have qc : c ∉ Q := fun h => hu c h hc
  exact ⟨e ⟨a, qa⟩, e ⟨b, qb⟩, e ⟨c, qc⟩, fun h => ab (congrArg Subtype.val (he h)), fun h => ac (congrArg Subtype.val (he h)),
    fun h => bc (congrArg Subtype.val (he h)), ⟨u, _, rfl, rfl, ha⟩, ⟨u, _, rfl, rfl, hb⟩, ⟨u, _, rfl, rfl, hc⟩⟩

lemma spf_none (h1 : OneNeighbour G Q) {e : ↥Qᶜ → ℕ} (he : Function.Injective e) {u : ↥Qᶜ} : spf G Q e (e u) = none ↔ ∀ q ∈ Q, ¬G.Adj u q := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h q hq ha => h q ((spf_iff h1 he).2 ⟨hq, ha⟩), fun h q hq => h q ((spf_iff h1 he).1 hq).1 ((spf_iff h1 he).1 hq).2⟩

theorem unavoidable_pairs : PairsTheorem := by
  intro V G Q F h4 h1 hF
  refine ⟨six_le h4 h1 hF, fun hP => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨_, hc⟩ := fintype_of (n := 6) (by exact_mod_cast h)
    obtain ⟨e, _, _, _, hg⟩ := good_of_family h4 h1 hF hP hc (by norm_num) (by norm_num)
    exact hg.six rfl
  · obtain ⟨_, hc⟩ := fintype_of (n := 7) (by exact_mod_cast h)
    obtain ⟨e, _, _, _, hg⟩ := good_of_family h4 h1 hF hP hc (by norm_num) (by norm_num)
    exact hg.seven rfl
  · obtain ⟨_, hc⟩ := fintype_of (n := 8) (by exact_mod_cast h)
    obtain ⟨e, he, hlt, hs, hg⟩ := good_of_family h4 h1 hF hP hc (by norm_num) (by norm_num)
    refine ⟨(hg.eight rfl).1, fun h1' => ?_⟩
    obtain ⟨s, hn, m1, m2, hA⟩ := (hg.eight rfl).2 h1'
    exact exceptional_of h1 he hlt hs hn m1 m2 hA

lemma lor_comm' (a b : ℕ) : Nat.lor a b = Nat.lor b a := Nat.or_comm a b

theorem unselected_support : UnselectedTheorem := by
  intro V G Q F h4 h1 hF hP h8 u w q hm hq
  obtain ⟨h, a6, a8, hh⟩ := number_of h4 h1 hF h8
  obtain ⟨_, hc⟩ := fintype_of hh
  obtain ⟨e, he, hlt, hs, hg⟩ := good_of_family h4 h1 hF hP hc a6 a8
  -- such an edge, with its numbers in order
  have key : ∀ {u w q}, Matched G Q u w q → (∀ c ∈ F, q ∉ c) → ∃ u' w' : ↥Qᶜ, s((u' : V), (w' : V)) = s(u, w) ∧ e u' < e w' ∧
      push e (mrel G Q) (e u') (e w') ∧ Never (spf G Q e) F (Nat.lor (pw (e u')) (pw (e w'))) := by
    rintro u w q ⟨qu, qw, hq, uw, uq, wq⟩ hn
    have m : mrel G Q ⟨u, qu⟩ ⟨w, qw⟩ := ⟨uw, q, hq, uq, wq⟩
    have nev : ∀ i q', (i = e ⟨u, qu⟩ ∨ i = e ⟨w, qw⟩) → spf G Q e i = some q' → ∀ c ∈ F, q' ∉ c := by
      rintro i q' (rfl | rfl) h'
      · obtain ⟨a, b⟩ := (spf_iff h1 he).1 h'
        rw [h1 u qu q' a q hq b uq]; exact hn
      · obtain ⟨a, b⟩ := (spf_iff h1 he).1 h'
        rw [h1 w qw q' a q hq b wq]; exact hn
    have ne : e ⟨u, qu⟩ ≠ e ⟨w, qw⟩ := fun h => uw.ne (congrArg Subtype.val (he h))
    rcases lt_or_gt_of_ne ne with hlt | hlt
    · exact ⟨⟨u, qu⟩, ⟨w, qw⟩, rfl, hlt, (push_iff he).2 m, fun i q' hi => nev i q' (by rwa [testBit_lor, testBit_pw, testBit_pw] at hi)⟩
    · exact ⟨⟨w, qw⟩, ⟨u, qu⟩, Sym2.eq_swap, hlt, (push_iff he).2 (mrel_symm m), fun i q' hi => nev i q' (by
        rw [testBit_lor, testBit_pw, testBit_pw] at hi; exact hi.symm)⟩
  obtain ⟨u1, w1, e1, l1, m1, n1⟩ := key hm hq
  obtain ⟨rfl, r2, r3⟩ := hg.unselected _ _ m1 l1 n1
  refine ⟨by rw [hh]; rfl, fun u' w' q' hm' hq' => ?_, r2, r3⟩
  obtain ⟨u2, w2, e2, l2, m2, n2⟩ := key hm' hq'
  obtain ⟨a, b⟩ := hg.only _ _ _ _ m2 l2 m1 l1 n2 n1
  rw [← e1, ← e2, he a, he b]

theorem supports : SupportTheorem := by
  intro V G Q F h4 h1 hF hP
  have key : Qᶜ.encard ≤ 8 → ∃ e : ↥Qᶜ → ℕ, ∃ h, Function.Injective e ∧ (∀ u, e u < h) ∧ Qᶜ.encard = h ∧
      Good h (push e (oadj G Q)) (push e (mrel G Q)) (spf G Q e) Q F := by
    intro h8
    obtain ⟨h, a6, a8, hh⟩ := number_of h4 h1 hF h8
    obtain ⟨_, hc⟩ := fintype_of hh
    obtain ⟨e, he, hlt, hs, hg⟩ := good_of_family h4 h1 hF hP hc a6 a8
    exact ⟨e, h, he, hlt, hh, hg⟩
  constructor
  · intro h7 v hv
    obtain ⟨e, h, he, hlt, hh, hg⟩ := key (h7.trans (by norm_num))
    by_contra hc
    push Not at hc
    obtain ⟨rfl, _⟩ := hg.bare _ (hlt ⟨v, hv⟩) ((spf_none h1 he).2 hc) (bare_three hP he hc)
    rw [hh] at h7
    exact absurd h7 (by norm_num)
  · intro h8 u hu v hv nu nv
    obtain ⟨e, h, he, hlt, hh, hg⟩ := key h8
    obtain ⟨_, _, h'⟩ := hg.bare _ (hlt ⟨v, hv⟩) ((spf_none h1 he).2 nv) (bare_three hP he nv)
    exact congrArg Subtype.val (he (h' _ (hlt ⟨u, hu⟩) ((spf_none h1 he).2 nu) (bare_three hP he nu)))

theorem fields : FieldTheorem := by
  intro V x Q F K hx hQ hF hP hK
  have h4 := noFourCycle_rays hx
  have h1 := oneNeighbour_closed hQ
  have key : ∀ h : ℕ, 6 ≤ h → h ≤ 8 → Qᶜ.encard = h → ∃ L, Tower (if h = 7 then 1 else 2) K L ∧ ∀ v, Over L (x v) := by
    intro h a6 a8 hh
    obtain ⟨_, hc⟩ := fintype_of hh
    obtain ⟨e, he, hlt, hs, hg⟩ := good_of_family h4 h1 hF hP hc a6 a8
    have all : (∃ L, Tower (if h = 7 then 1 else 2) K L ∧ ∀ u : ↥Qᶜ, Over L (x u)) → ∃ L, Tower (if h = 7 then 1 else 2) K L ∧ ∀ v, Over L (x v) := by
      rintro ⟨L, hL, h⟩
      refine ⟨L, hL, fun v => ?_⟩
      by_cases hv : v ∈ Q
      · exact (hK v hv).mono hL.le
      · exact h ⟨v, hv⟩
    apply all
    by_cases hb : ∃ v : ↥Qᶜ, ∀ q ∈ Q, ¬(orthGraph x).Adj v q
    · obtain ⟨v, hv⟩ := hb
      obtain ⟨rfl, hp, hu⟩ := hg.bare _ (hlt v) ((spf_none h1 he).2 hv) (bare_three hP he hv)
      rw [ite_eq_right (by norm_num)]
      refine placed_over hx he hlt (fun u hne => ?_) hp K hK (by simp)
      by_contra hc
      push Not at hc
      exact hne (hu _ (hlt u) ((spf_none h1 he).2 hc) (bare_three hP he hc))
    · push Not at hb
      exact placed_over hx he hlt (fun u _ => hb u) hg.placed K hK (by simp)
  constructor
  · intro h8
    obtain ⟨h, a6, a8, hh⟩ := number_of h4 h1 hF h8
    obtain ⟨L, hL, hv⟩ := key h a6 a8 hh
    by_cases h7 : h = 7
    · rw [ite_eq_left h7] at hL
      obtain ⟨K₁, hK₁, rfl⟩ := hL
      exact ⟨L, L, hK₁, .refl L, hv⟩
    · rw [ite_eq_right h7] at hL
      obtain ⟨K₁, hK₁, K₂, hK₂, rfl⟩ := hL
      exact ⟨K₁, L, hK₁, hK₂, hv⟩
  · intro h7
    obtain ⟨L, hL, hv⟩ := key 7 (by norm_num) (by norm_num) (by exact_mod_cast h7)
    rw [ite_eq_left rfl] at hL
    obtain ⟨K₁, hK₁, rfl⟩ := hL
    exact ⟨L, hK₁, hv⟩

end UnavoidablePairs
