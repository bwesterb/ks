import SecondSphere.Step

/-! # The counts: (1), (2), (3) of 052h and the number of vertices -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

/-! ### (2): the untouched bases -/

/-- **(2)**: `D = 1 + ∑_{b ∈ B} a_b + N`.  In case 2 the group of `h'` is counted too: `a_{h'} = τ`. -/
lemma Sys.split (H : Sys G) (K : Spec G x B) {b1 b2 b3 : V} (hB : B = {b1, b2, b3}) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    (unt G x).card = 1 + (grp G x B b1).card + (grp G x B b2).card + (grp G x B b3).card + (Rem G x B).card := by
  have m1 : b1 ∈ B := by simp [hB]
  have m2 : b2 ∈ B := by simp [hB]
  have m3 : b3 ∈ B := by simp [hB]
  have cover : unt G x = insert B (grp G x B b1 ∪ grp G x B b2 ∪ grp G x B b3 ∪ Rem G x B) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_union, mem_grp, mem_Rem]
    constructor
    · intro ht
      by_cases e : t = B
      · exact .inl e
      right
      by_cases h : ∀ m, Mark G x m t → ∀ b ∈ B, ¬G.Adj m b
      · exact .inr ⟨ht, e, h⟩
      · push Not at h
        obtain ⟨m, hm, b, bB, a⟩ := h
        left
        rw [hB] at bB; simp only [Finset.mem_insert, Finset.mem_singleton] at bB
        rcases bB with rfl | rfl | rfl
        · exact .inl (.inl ⟨ht, e, m, hm, a⟩)
        · exact .inl (.inr ⟨ht, e, m, hm, a⟩)
        · exact .inr ⟨ht, e, m, hm, a⟩
    · rintro (rfl | ((h | h) | h) | h)
      exacts [K.un, h.1, h.1, h.1, h.1]
  have dg : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (grp G x B b) (grp G x B b') := fun b hb b' hb' ne => Finset.disjoint_left.2 fun t h h' => by
    obtain ⟨-, tB, m, hm, a⟩ := mem_grp.1 h
    obtain ⟨-, -, m', hm', a'⟩ := mem_grp.1 h'
    obtain rfl := H.mark hm hm'
    exact ne (H.uniq K (K.nB hm tB) a a' hb hb')
  have dr : ∀ b ∈ B, Disjoint (grp G x B b) (Rem G x B) := fun b hb => Finset.disjoint_left.2 fun t h h' => by
    obtain ⟨-, tB, m, hm, a⟩ := mem_grp.1 h
    exact (mem_Rem.1 h').2.2 m hm b hb a
  rw [cover, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (dg _ m1 _ m2 h12)]
  · ring
  · exact Finset.disjoint_union_left.2 ⟨dg _ m1 _ m3 h13, dg _ m2 _ m3 h23⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨dr _ m1, dr _ m2⟩, dr _ m3⟩
  · simp [mem_grp, mem_Rem]

/-! ### The farther vertices -/

/-- No common farther vertex. -/
def Dis (G : SimpleGraph V) (x : V) (s t : Finset V) : Prop := ∀ z ∈ fr G x, z ∈ s → z ∈ t → False

lemma Dis.symm {s t : Finset V} (h : Dis G x s t) : Dis G x t s := fun z hz a b => h z hz b a

lemma Sys.fr_two (H : Sys G) {t : Finset V} (ht : t ∈ unt G x) : 2 ≤ (t.filter (· ∈ fr G x)).card := by
  have h3 := (mem_bases.1 (mem_unt.1 ht).1).card_eq
  have h1 := second_once H.h4 H.nr (mem_unt.1 ht).1 fun u hu => ((mem_unt.1 ht).2 u hu).2
  have : t.filter (fun u => ¬u ∈ second G x) ⊆ t.filter (· ∈ fr G x) := fun u hu => by
    rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, (s_or_f ht hu.1).resolve_left hu.2⟩
  have := Finset.card_le_card this
  have := Finset.card_filter_add_card_filter_not (s := t) (fun u => u ∈ second G x)
  omega

/-- Pairwise disjoint untouched bases have two farther vertices each, and `B` in case 1 has three; `E` is a set of further farther vertices. -/
lemma Sys.fr_card' (H : Sys G) (F : Finset (Finset V)) (hF : F ⊆ unt G x) (d : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → Dis G x s t) (E : Finset V) (hE : E ⊆ fr G x)
    (dE : ∀ e ∈ E, ∀ t ∈ F, e ∉ t) : 2 * F.card + E.card ≤ (fr G x).card ∧
    (B ∈ F → (∀ b ∈ B, b ∈ fr G x) → 2 * F.card + 1 + E.card ≤ (fr G x).card) := by
  have hs : ∑ t ∈ F, (t.filter (· ∈ fr G x)).card + E.card ≤ (fr G x).card := by
    rw [← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun z hz => ?_
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hz
      rcases hz with ⟨t, -, -, h⟩ | h
      exacts [h, hE h]
    · refine Finset.disjoint_left.2 fun z h h' => ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter] at h
      obtain ⟨t, ht, zt, -⟩ := h
      exact dE z h' t ht zt
    · intro s hs t ht ne
      refine Finset.disjoint_left.2 fun z h h' => ?_
      rw [Finset.mem_filter] at h h'
      exact d s hs t ht ne z h.2 h.1 h'.1
  have two := fun t (ht : t ∈ F) => H.fr_two (hF ht)
  constructor
  · have := Finset.card_nsmul_le_sum F _ 2 two; simp only [smul_eq_mul] at this; omega
  · intro hB hb
    have e : B.filter (· ∈ fr G x) = B := Finset.filter_true_of_mem hb
    have h3 := (mem_bases.1 (mem_unt.1 (hF hB)).1).card_eq
    rw [← Finset.add_sum_erase _ _ hB, e, h3] at hs
    have := Finset.card_nsmul_le_sum (F.erase B) (fun t => (t.filter (· ∈ fr G x)).card) 2 fun t ht => two t (Finset.mem_of_mem_erase ht)
    rw [Finset.card_erase_of_mem hB, smul_eq_mul] at this
    have := Finset.card_pos.2 ⟨B, hB⟩
    omega

lemma Sys.fr_card (H : Sys G) (F : Finset (Finset V)) (hF : F ⊆ unt G x) (d : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → Dis G x s t) : 2 * F.card ≤ (fr G x).card ∧
    (B ∈ F → (∀ b ∈ B, b ∈ fr G x) → 2 * F.card + 1 ≤ (fr G x).card) := by
  have := H.fr_card' (B := B) F hF d ∅ (by simp) (by simp)
  simpa using this

/-! ### (3): the neighbours of `x` and the second sphere -/

/-- The neighbours of `x`. -/
noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V := {u | G.Adj x u}

/-- **The bound (3)**: vertices of the second sphere joined to a farther member of `B` have different neighbours next to `x`. -/
lemma Sys.nb_card (H : Sys G) (uB : B ∈ unt G x) (Γ : Finset V) (hΓ : ∀ m ∈ Γ, m ∈ second G x ∧ ∃ y ∈ B, y ∈ fr G x ∧ G.Adj m y) : Γ.card ≤ (nb G x).card := by
  have h : ∀ m, ∃ p, m ∈ Γ → G.Adj x p ∧ G.Adj p m := fun m => by
    by_cases hm : m ∈ Γ
    · obtain ⟨-, -, p, a, b⟩ := mem_second.1 (hΓ m hm).1; exact ⟨p, fun _ => ⟨a, b⟩⟩
    · exact ⟨m, fun h => absurd h hm⟩
  choose p hp using h
  refine Finset.card_le_card_of_injOn p (fun m hm => by simpa [nb] using (hp m hm).1) fun m hm m' hm' e => ?_
  by_contra ne
  obtain ⟨sm, y, yB, yf, a⟩ := hΓ m hm
  obtain ⟨sm', y', yB', yf', a'⟩ := hΓ m' hm'
  obtain ⟨xp, pm⟩ := hp m hm
  obtain ⟨-, pm'⟩ := hp m' hm'
  rw [← e] at pm'
  by_cases yy : y = y'
  · subst yy
    exact (mem_fr.1 yf).2.1 (H.sq pm.symm pm'.symm a a' ne ▸ xp)
  · exact H.pent pm a (unt_adj uB yB yB' yy) a'.symm pm'.symm (fun e => (mem_fr.1 yf).2.1 (e ▸ xp)) (fun e => (mem_fr.1 yf').2.1 (e ▸ xp)) (sf sm yf') ne
      (sf sm' yf).symm

/-- All vertices: `x`, its neighbours, the second sphere (marks and vertices that are no marks), the farther ones. -/
lemma Sys.all_card (H : Sys G) (uB : B ∈ unt G x) (Γ M E : Finset V) (hΓ : ∀ m ∈ Γ, m ∈ second G x ∧ ∃ y ∈ B, y ∈ fr G x ∧ G.Adj m y)
    (hM : ∀ m ∈ M, ∃ t, Mark G x m t) (hE : ∀ m ∈ E, m ∈ second G x ∧ Free G x m) : 1 + Γ.card + (M.card + E.card) + (fr G x).card ≤ Fintype.card V := by
  have h1 := H.nb_card uB Γ hΓ
  have h2 : M.card + E.card ≤ (second G x).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun m hm => ?_
      rcases Finset.mem_union.1 hm with h | h
      · obtain ⟨t, h⟩ := hM m h; exact h.s
      · exact (hE m h).1
    · refine Finset.disjoint_left.2 fun m h h' => ?_
      obtain ⟨t, h⟩ := hM m h; exact (hE m h').2 t h
  have h3 : ({x} : Finset V).card + (nb G x).card + (second G x).card + (fr G x).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · refine Finset.disjoint_left.2 fun m h h' => ?_
      have h' := mem_fr.1 h'
      simp only [Finset.mem_union, Finset.mem_singleton, nb, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with (h | h) | h
      · exact h'.1 h
      · exact h'.2.1 h
      · exact sf h (mem_fr.2 h') rfl
    · refine Finset.disjoint_left.2 fun m h h' => ?_
      have h' := mem_second.1 h'
      simp only [Finset.mem_union, Finset.mem_singleton, nb, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with h | h
      · exact h'.1 h
      · exact h'.2.1 h
    · simp [nb]
  rw [Finset.card_singleton] at h3
  omega

/-- The members of `qs y`, for all `y` in `Y`. -/
noncomputable def qq (G : SimpleGraph V) (x : V) (Y : Finset V) : Finset V := Y.biUnion (qs G x)

/-- The other ends of these free edges. -/
noncomputable def qp (G : SimpleGraph V) (x : V) (Y : Finset V) : Finset V := {m' | m' ∈ second G x ∧ Free G x m' ∧ ∃ m ∈ qq G x Y, G.Adj m m'}

lemma mem_qq {Y : Finset V} {m : V} : m ∈ qq G x Y ↔ ∃ y ∈ Y, m ∈ qs G x y := by simp [qq]

/-- Vertices of the second sphere with a partner there, no two of them joined: their edges lie in different touched bases. -/
lemma Sys.le_k (H : Sys G) (Q : Finset V) (hQ : ∀ m ∈ Q, m ∈ second G x ∧ ∃ m' ∈ second G x, G.Adj m m') (ind : ∀ m ∈ Q, ∀ m' ∈ Q, ¬G.Adj m m') : Q.card ≤ k G x := by
  have h : ∀ m, ∃ t : Finset V, m ∈ Q → ∃ p m', G.Adj x p ∧ m' ∈ second G x ∧ G.Adj m m' ∧ t = {p, m, m'} ∧ t ∈ bases G ∧ m ∈ second G x := fun m => by
    by_cases hm : m ∈ Q
    · obtain ⟨s, m', s', a⟩ := hQ m hm
      obtain ⟨p, xp, pm, pm'⟩ := parent H.nr s s' a
      exact ⟨{p, m, m'}, fun _ => ⟨p, m', xp, s', a, rfl, base_of pm pm' a, s⟩⟩
    · exact ⟨∅, fun h => absurd h hm⟩
  choose t ht using h
  refine Finset.card_le_card_of_injOn t (fun m hm => ?_) fun m hm m2 hm2 e => ?_
  · obtain ⟨p, m', xp, s', a, e, b, s⟩ := ht m hm
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    refine ⟨b, ?_, p, by simp [e], xp⟩
    rw [e]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact xp.ne h
    · exact (mem_second.1 s).1 h.symm
    · exact (mem_second.1 s').1 h.symm
  · obtain ⟨p, m', xp, s', a, e1, b, s⟩ := ht m hm
    obtain ⟨p2, m2', xp2, s2', a2, e2, b2, s2⟩ := ht m2 hm2
    have : m2 ∈ t m := by rw [e, e2]; simp
    rw [e1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd (h ▸ xp) (mem_second.1 s2).2.1
    · exact h.symm
    · exact absurd (h ▸ a) (ind m hm m2 hm2)

section Q
variable (H : Sys G) (uB : B ∈ unt G x) {Y : Finset V} (hY : ∀ y ∈ Y, y ∈ B ∧ y ∈ fr G x)
include H uB hY

lemma Sys.qq_card : (qq G x Y).card = ∑ y ∈ Y, (qs G x y).card := by
  refine Finset.card_biUnion fun y hy y' hy' ne => Finset.disjoint_left.2 fun m h h' => ?_
  obtain ⟨s, f, a, -⟩ := mem_qs.1 h
  obtain ⟨-, -, a', -⟩ := mem_qs.1 h'
  exact f B ⟨uB, s, H.two uB (hY y hy).1 (hY y' hy').1 ne a a'⟩

/-- A free edge has at most one end joined to a member of `B`. -/
lemma Sys.qp_not {m m' : V} (hm : m ∈ qq G x Y) (hm' : m' ∈ qq G x Y) (e : G.Adj m m') : False := by
  obtain ⟨y, hy, h⟩ := mem_qq.1 hm
  obtain ⟨y', hy', h'⟩ := mem_qq.1 hm'
  obtain ⟨s, -, a, -⟩ := mem_qs.1 h
  obtain ⟨s', -, a', -⟩ := mem_qs.1 h'
  by_cases yy : y = y'
  · subst yy; exact H.no_third s s' e (hY y hy).2 a.symm a'.symm
  · exact sf s' (hY y hy).2 (H.sq e a'.symm a (unt_adj uB (hY y' hy').1 (hY y hy).1 (Ne.symm yy)) (sf s (hY y' hy').2))

lemma Sys.qp_card : (qq G x Y).card ≤ (qp G x Y).card := by
  have h : ∀ m, ∃ m', m ∈ qq G x Y → m' ∈ second G x ∧ G.Adj m m' ∧ Free G x m' := fun m => by
    by_cases hm : m ∈ qq G x Y
    · obtain ⟨y, hy, h⟩ := mem_qq.1 hm
      obtain ⟨-, -, -, m', h⟩ := mem_qs.1 h
      exact ⟨m', fun _ => h⟩
    · exact ⟨m, fun h => absurd h hm⟩
  choose p hp using h
  refine Finset.card_le_card_of_injOn p (fun m hm => ?_) fun m hm m' hm' e => ?_
  · obtain ⟨s, a, f⟩ := hp m hm
    simp only [qp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨s, f, m, hm, a⟩
  · obtain ⟨s, a, f⟩ := hp m hm
    obtain ⟨-, a', -⟩ := hp m' hm'
    rw [← e] at a'
    have sm : ∀ m ∈ qq G x Y, m ∈ second G x := fun m hm => by obtain ⟨y, hy, h⟩ := mem_qq.1 hm; exact (mem_qs.1 h).1
    exact matching H.h4 H.nr s (sm m hm) (sm m' hm') a.symm a'.symm

/-- **The count of the vertices** with the free edges at the choices `Y`: `n ≥ 1 + g + #marks + 3 q + #farther`. -/
lemma Sys.total (Γ M : Finset V) (hΓ : ∀ m ∈ Γ, ∃ y ∈ B, y ∈ fr G x ∧ G.Adj m y) (hΓ' : ∀ m ∈ Γ, ∃ t, Mark G x m t) (hM : ∀ m ∈ M, ∃ t, Mark G x m t) :
    1 + Γ.card + M.card + 3 * ∑ y ∈ Y, (qs G x y).card + (fr G x).card ≤ Fintype.card V ∧ Γ.card + ∑ y ∈ Y, (qs G x y).card ≤ (nb G x).card := by
  have fq : ∀ m ∈ qq G x Y, m ∈ second G x ∧ Free G x m := fun m hm => by obtain ⟨y, hy, h⟩ := mem_qq.1 hm; exact ⟨(mem_qs.1 h).1, (mem_qs.1 h).2.1⟩
  have d1 : Disjoint Γ (qq G x Y) := Finset.disjoint_left.2 fun m h h' => by obtain ⟨t, h⟩ := hΓ' m h; exact (fq m h').2 t h
  have d2 : Disjoint (qq G x Y) (qp G x Y) := Finset.disjoint_left.2 fun m h h' => by
    simp only [qp, Finset.mem_filter] at h'
    obtain ⟨-, -, -, m', h2, a⟩ := h'
    exact H.qp_not uB hY h2 h a
  have hG : ∀ m ∈ Γ ∪ qq G x Y, m ∈ second G x ∧ ∃ y ∈ B, y ∈ fr G x ∧ G.Adj m y := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h
    · obtain ⟨t, h'⟩ := hΓ' m h; exact ⟨h'.s, hΓ m h⟩
    · obtain ⟨y, hy, h⟩ := mem_qq.1 h; exact ⟨(mem_qs.1 h).1, y, (hY y hy).1, (hY y hy).2, (mem_qs.1 h).2.2.1⟩
  have h := H.all_card uB (Γ ∪ qq G x Y) M (qq G x Y ∪ qp G x Y) hG hM (fun m hm => by
    rcases Finset.mem_union.1 hm with h | h
    · exact fq m h
    · simp only [qp, Finset.mem_filter] at h; exact ⟨h.2.1, h.2.2.1⟩)
  have h' := H.nb_card uB _ hG
  rw [Finset.card_union_of_disjoint d1] at h h'
  rw [Finset.card_union_of_disjoint d2] at h
  have := H.qp_card uB hY
  rw [H.qq_card uB hY] at *
  constructor <;> omega

/-- Each free edge lies in a touched base. -/
lemma Sys.q_le_k : ∑ y ∈ Y, (qs G x y).card ≤ k G x := by
  rw [← H.qq_card uB hY]
  refine H.le_k _ (fun m hm => ?_) fun m hm m' hm' a => H.qp_not uB hY hm hm' a
  obtain ⟨y, hy, h⟩ := mem_qq.1 hm
  obtain ⟨s, -, -, m', s', a, -⟩ := mem_qs.1 h
  exact ⟨s, m', s', a⟩

end Q

/-! ### (1): the number of bases -/

/-- **(1)**: `d + k ≤ 2 (T - D)`, if every vertex lies in a base; `k` is the number of bases that avoid `x` and contain a neighbour of `x`. -/
theorem Sys.degree (H : Sys G) (cov : ∀ v, ∃ t ∈ bases G, v ∈ t) : (nb G x).card + k G x + 2 * (unt G x).card ≤ 2 * (bases G).card := by
  have h1 : (nb G x).card = 2 * r G x + (extra G x).card := by
    have := nbr_split (G := G) x (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [mates_card H.h4] at this
    unfold nb; exact this
  have h2 : (extra G x).card ≤ k G x := by
    choose t ht ht' using cov
    refine Finset.card_le_card_of_injOn t (fun u hu => ?_) fun u hu u' hu' e => ?_
    · have hu := mem_extra.1 (Finset.mem_coe.1 hu)
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      refine ⟨ht u, fun h => ?_, u, ht' u, hu.1⟩
      obtain ⟨w, hw, -⟩ := third_of (ht u) h (ht' u) hu.1.ne
      rw [hu.2] at hw; simp at hw
    · by_contra ne
      have hu := mem_extra.1 (Finset.mem_coe.1 hu)
      have hu' := mem_extra.1 (Finset.mem_coe.1 hu')
      have := mem_of_two H.h4 (ht u) (ht' u) (e ▸ ht' u') ne hu.1 hu'.1
      obtain ⟨w, hw, -⟩ := third_of (ht u) this (ht' u) hu.1.ne
      rw [hu.2] at hw; simp at hw
  have h3 : (bases G).card = r G x + k G x + (unt G x).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := bases G) (fun t => x ∈ t), add_assoc]
    congr 1
    rw [← Finset.card_filter_add_card_filter_not (s := {t ∈ bases G | x ∉ t}) (fun t => ∃ u ∈ t, G.Adj x u), Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext t; simp only [Finset.mem_filter, mem_unt]
    refine ⟨fun h => ⟨h.1, fun u hu => ⟨fun e => h.2.1 (e ▸ hu), fun a => h.2.2 ⟨u, hu, a⟩⟩⟩, fun h => ⟨h.1, fun hx => (h.2 x hx).1 rfl, fun ⟨u, hu, a⟩ => (h.2 u hu).2 a⟩⟩
  omega

end SecondSphere
