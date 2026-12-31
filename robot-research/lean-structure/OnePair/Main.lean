import OnePair.Sixteen
import OnePair.Component

/-! # The horizontal pair theorem and the component theorem (math-model 051d) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive EighteenActive ForcedOne OneSide

namespace OnePair

variable {V : Type} {x : V → E} {p : E}

/-- A selection that leaves room for a 1 on `m` and on `m'` (after `ForcedOne.selection_prescribe`). -/
theorem selection_both (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (hp : p ≠ 0) {S : Set {w // Active x p w}}
    (h : Selection (fun w : {w // Active x p w} => x w.1) p S) {m m' : E} (hm : TwoDir p m m')
    (h1 : Leaves (fun w : {w // Active x p w} => x w.1) p S m) (h2 : Leaves (fun w : {w // Active x p w} => x w.1) p S m') :
    Both x p m m' := by
  classical
  set y : {w // Active x p w} → E := fun w => x w.1 with hy
  have ne : ∀ w, y w ≠ 0 := fun w => h0 _
  let K : Set E := {k | k ≠ 0 ∧ ∃ b d, SpanPair y p b d ∧ b ∉ S ∧ d ∉ S ∧ ⟪k, y b⟫_ℝ = 0 ∧
    ⟪k, y d⟫_ℝ = 0}
  -- two pairs with a common ray have the same third ray
  have share : ∀ b d d' (k m : E), k ≠ 0 → m ≠ 0 → SpanPair y p b d → SpanPair y p b d' →
      ⟪k, y b⟫_ℝ = 0 → ⟪k, y d⟫_ℝ = 0 → ⟪m, y b⟫_ℝ = 0 → ⟪m, y d'⟫_ℝ = 0 → Dir m k := by
    intro b d d' k m hk hm h1 h2 kb kd mb md
    exact dir_perp' hp (fun r e => b.2.2 r e) hm hk mb (h2.hor mb md) kb (h1.hor kb kd)
  have z : ZeroV x p (y '' S) K := by
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact (h.active a ha).1
    · rintro k ⟨-, b, d, hs, -, -, kb, kd⟩; exact hs.hor kb kd
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hd
      exact h.one a ha b hb (by rintro rfl; exact hd (Dir.refl _))
    · rintro _ ⟨a, ha, rfl⟩ k ⟨hk, b, d, hs, hb, hd, kb, kd⟩
      exact h.three a ha b d hs hb hd k hk kb kd
    · rintro k ⟨hk, b, d, hs, hb, hd, kb, kd⟩ m ⟨hm, b', d', hs', hb', hd', mb, md⟩ hdir
      refine h.four b d b' d' hs hs' hb hd hb' hd' ?_ ?_ ?_ ?_ k m hk hm kb kd mb md
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs hs' kb kd mb md)
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs hs'.symm kb kd md mb)
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs.symm hs' kd kb mb md)
      · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs.symm hs'.symm kd kb md mb)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u w hu hw up wp ua wb
      by_cases hab : a = b
      · subst hab
        have d := dir_perp' hp (fun r e => a.2.2 r e) hu hw ua up wb wp
        rw [Ne, d.zero_iff]; exact inner_self_ne_zero.2 hw
      · exact h.two a ha b hb hab u w hu hw up wp ua wb
    · intro a b d hb hd ab ad bd
      by_cases bS : (⟨b, hb⟩ : {w // Active x p w}) ∈ S
      · exact ⟨b, by simp, _, Or.inl ⟨_, bS, rfl⟩, Dir.refl _⟩
      by_cases dS : (⟨d, hd⟩ : {w // Active x p w}) ∈ S
      · exact ⟨d, by simp, _, Or.inl ⟨_, dS, rfl⟩, Dir.refl _⟩
      by_cases ap : ⟪x a, p⟫_ℝ = 0
      · have hs := spanPair_of h0 hb hd ab ad bd ap
        exact ⟨a, by simp, x a, Or.inr ⟨h0 a, ⟨b, hb⟩, ⟨d, hd⟩, ⟨⟨hb.1, hb.2⟩, ⟨hd.1, hd.2⟩, bd, hs.2.2.2⟩,
          bS, dS, ab, ad⟩, Dir.refl _⟩
      · have ha : Active x p a := by
          refine ⟨ap, fun r e => ?_⟩
          rw [e, real_inner_smul_left] at ab
          rcases mul_eq_zero.1 ab with hr | hr
          · exact h0 a (by rw [e, hr, zero_smul])
          · exact hb.1 (symm0 hr)
        have hself : ∀ v, ⟪x v, x v⟫_ℝ ≠ 0 := fun v => inner_self_ne_zero.2 (h0 v)
        have nab : a ≠ b := by rintro rfl; exact hself _ ab
        have nad : a ≠ d := by rintro rfl; exact hself _ ad
        have nbd : b ≠ d := by rintro rfl; exact hself _ bd
        obtain ⟨c, hc, hcS⟩ := h.hits {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} ⟨Finset.card_eq_three.2
            ⟨_, _, _, by simpa using nab, by simpa using nad, by simpa using nbd, rfl⟩, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) huw <;>
            first | exact absurd rfl huw | assumption | (apply symm0; assumption)⟩
          fun c _ => ⟨c.2.1, c.2.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨a, by simp, _, Or.inl ⟨_, hcS, rfl⟩, Dir.refl _⟩
        · exact absurd hcS bS
        · exact absurd hcS dS
  refine zeroV_both z h0 hn (fun k hk => hk.1) hm ?_ ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩; exact h1.1 a ha
  · rintro _ ⟨a, ha, rfl⟩; exact h2.1 a ha
  · rintro k ⟨hk, b, d, hs, hb, hd, kb, kd⟩; exact h1.2 b d hs hb hd k hk kb kd
  · rintro k ⟨hk, b, d, hs, hb, hd, kb, kd⟩; exact h2.2 b d hs hb hd k hk kb kd

/-- **The search for pairs contains the search for one direction**: `PrescribedAt17` need not be assumed. -/
theorem prescribedAt17_of_pairs (h : PairsAt17) : PrescribedAt17 := by
  intro W _ y p C hC m hm hmp
  have hp := hC.ghz.state
  -- a second horizontal direction `n ⟂ m`
  have nl : ∀ r : ℝ, m ≠ r • p := fun r e => by
    rw [e, real_inner_smul_left] at hmp
    rcases mul_eq_zero.1 hmp with g | g
    · exact hm (by rw [e, g, zero_smul])
    · exact hp (inner_self_eq_zero.1 g)
  set n := cr p m with hndef
  have hn : n ≠ 0 := cr_ne hp nl
  have np : ⟪n, p⟫_ℝ = 0 := cr_left _ _
  have nm : ⟪n, m⟫_ℝ = 0 := cr_right _ _
  have mn : ⟪m, n⟫_ℝ = 0 := symm0 nm
  have M : ⟪m, m⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hm
  have N : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hn
  have two : ∀ t : ℝ, t ≠ 0 → TwoDir p m (m + t • n) := by
    intro t ht
    refine ⟨hm, fun e => M ?_, hmp, ?_, ?_, ?_⟩
    · have := congrArg (fun u => ⟪m, u⟫_ℝ) e
      simpa [inner_add_right, real_inner_smul_right, mn] using this
    · rw [inner_add_left, real_inner_smul_left, hmp, np, mul_zero, add_zero]
    · rw [inner_add_right, real_inner_smul_right, mn, mul_zero, add_zero]; exact M
    · rintro ⟨r, hr, e⟩
      have := congrArg (fun u => ⟪n, u⟫_ℝ) e
      simp only [inner_add_right, real_inner_smul_right, nm, zero_add] at this
      exact mul_ne_zero hr (mul_ne_zero ht N) this.symm
  have key : ∀ r : ℝ, m + (1 : ℝ) • n = r • (m + (2 : ℝ) • n) → False := by
    intro r e
    have e1 := congrArg (fun u => ⟪m, u⟫_ℝ) e
    have e2 := congrArg (fun u => ⟪n, u⟫_ℝ) e
    simp only [inner_add_right, real_inner_smul_right, nm, mn, mul_zero, add_zero, zero_add] at e1 e2
    have r1 : r = 1 := mul_right_cancel₀ M (by linarith)
    rw [r1] at e2
    exact N (by linarith)
  have use : ∀ {m'}, (∃ S : Set W, Selection y p S ∧ Leaves y p S m ∧ Leaves y p S m') → ∃ S : Set W, Selection y p S ∧
      (∀ a ∈ S, ⟪m, y a⟫_ℝ ≠ 0) ∧ ∀ b d, SpanPair y p b d → b ∉ S → d ∉ S → ∀ h : E, h ≠ 0 → ⟪h, y b⟫_ℝ = 0 →
        ⟪h, y d⟫_ℝ = 0 → ⟪m, h⟫_ℝ ≠ 0 := fun ⟨S, a, b, _⟩ => ⟨S, a, b.1, b.2⟩
  by_cases g1 : ∃ S : Set W, Selection y p S ∧ Leaves y p S m ∧ Leaves y p S (m + (1 : ℝ) • n)
  · exact use g1
  by_cases g2 : ∃ S : Set W, Selection y p S ∧ Leaves y p S m ∧ Leaves y p S (m + (2 : ℝ) • n)
  · exact use g2
  exfalso
  rcases h W y p C hC _ _ _ _ (two 1 one_ne_zero) (two 2 two_ne_zero) g1 g2 with ⟨-, r, -, e⟩ | ⟨d, -⟩
  · exact key r e
  · exact (two 2 two_ne_zero).lines d

section
variable {Y : Type} {y : Y → E} {v : Y}

/-- **The horizontal pair theorem, for directions.** -/
theorem pairs_of_forced (h : Enumeration) (h16 : OnlyOne16) (h17 : PairsAt17) (hy : IsRays y) (hf : Forced y v)
    [Fintype {w // Active y (y v) w}] (hle : Fintype.card {w // Active y (y v) w} ≤ 17) :
    AtMostOne (y v) (Both y (y v)) ∧
      (Fintype.card {w // Active y (y v) w} ≤ 16 → ∀ m m', TwoDir (y v) m m' → Both y (y v) m m') := by
  classical
  have hp := hy.ne_zero v
  have hg := (ghz_of_forced hy hf).active
  have h15 := h.1 _ _ _ _ hg fun w => w.2
  have hb := bases_active (p := y v) (y := y) (C := bases y ∪ {{v}}) Set.subset_union_left
  have all : (∀ m m', TwoDir (y v) m m' → Both y (y v) m m') → AtMostOne (y v) (Both y (y v)) ∧
      (Fintype.card {w // Active y (y v) w} ≤ 16 → ∀ m m', TwoDir (y v) m m' → Both y (y v) m m') :=
    fun H => ⟨fun m m' _ _ hm _ nb _ => absurd (H m m' hm) nb, fun _ => H⟩
  -- the pointed fifteen and at most one ray more
  have one : ∀ {l : ℕ → Y}, Placement (fun i => y (l i)) (y v) → ∀ w : Y, (∀ a, Active y (y v) a → a ≠ w → ∃ i ∈ actives, a = l i) →
      ∀ m m', TwoDir (y v) m m' → Both y (y v) m m' := by
    intro l hP w hl m m' hm
    obtain ⟨L, hL, hpL⟩ := hP.isExample
    have hS : Setup y (y v) L := ⟨hy.ne_zero, hy.not_parallel, hp, by rw [cl_ex (by norm_num)]; exact hpL⟩
    have new : ∀ a, New y (y v) L a → a = w := by
      rintro a ⟨ha, hn⟩
      by_contra hw
      obtain ⟨i, hi, rfl⟩ := hl a ha hw
      exact hn (inClosure_of hi (hL i hi))
    refine both_of_lonely hS (fun a b d hb hd g => ?_) hm
    have e : b = d := (new b hb).trans (new d hd).symm
    subst e; exact hy.ne_zero b (inner_self_eq_zero.1 g.2.2)
  obtain hc | hc | hc : Fintype.card {w // Active y (y v) w} = 15 ∨ Fintype.card {w // Active y (y v) w} = 16 ∨
      Fintype.card {w // Active y (y v) w} = 17 := by omega
  · obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hg (fun w => w.2) hc
    exact all (one (l := fun i => (l i).1) hP v fun w hw _ => by
      obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨w, hw⟩)
      exact ⟨i, hi, (congrArg Subtype.val e).symm⟩)
  · rcases two_cases h h16 hg (fun w => w.2) hc hb with ⟨w, -, l, hP, hl⟩ | ⟨l, hP, hl⟩
    · exact all (one (l := fun i => (l i).1) hP w.1 fun w' hw' hne => by
        obtain ⟨i, hi, e⟩ := hl ⟨w', hw'⟩ fun e => hne (congrArg Subtype.val e)
        exact ⟨i, hi, congrArg Subtype.val e⟩)
    · exact all fun m m' hm => sixteen_both hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP (fun i _ => (l i).2.1) v
        (fun w' hw' _ => by
          obtain ⟨i, hi, e⟩ := hl ⟨w', hw'⟩
          exact ⟨i, hi, congrArg Subtype.val e⟩) hm
  · by_cases hm : ∃ w, IsGHZ (fun u : {u // u ≠ w} => y u.1.1) (y v)
        (without (activeContexts y (y v) (bases y ∪ {{v}})) w)
    · obtain ⟨w, hw⟩ := hm
      rcases two_cases h h16 hw (fun u => u.1.2) (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]) (bases_without hb w) with
        ⟨w', -, l, hP, hl⟩ | ⟨l, hP, hl⟩
      · obtain ⟨L, hL, hpL⟩ := hP.isExample
        have hS : Setup y (y v) L := ⟨hy.ne_zero, hy.not_parallel, hp, by rw [cl_ex (by norm_num)]; exact hpL⟩
        refine ⟨fifteen_pairs hS (v := w.1) (w := w'.1.1) ?_, fun g => by omega⟩
        rintro a ⟨ha, hn⟩
        by_contra hvw
        push Not at hvw
        obtain ⟨i, hi, e⟩ := hl ⟨⟨a, ha⟩, fun e => hvw.1 (congrArg Subtype.val e)⟩
          fun e => hvw.2 (congrArg (fun u => u.1.1) e)
        have e' : a = (l i).1.1 := congrArg (fun u => u.1.1) e
        exact hn (e' ▸ inClosure_of hi (hL i hi))
      · exact all fun m m' hm => sixteen_both hy.ne_zero hy.not_parallel (l := fun i => (l i).1.1) hP
          (fun i _ => (l i).1.2.1) w.1 (fun a ha hne => by
            obtain ⟨i, hi, e⟩ := hl ⟨⟨a, ha⟩, fun e => hne (congrArg Subtype.val e)⟩
            exact ⟨i, hi, congrArg (fun u => u.1.1) e⟩) hm
    · push Not at hm
      refine ⟨fun m m' k k' h1 h2 n1 n2 => ?_, fun g => by omega⟩
      refine h17 _ _ (y v) _ ⟨hg, fun w => w.2, hc, hb, hm⟩ m m' k k' h1 h2 (fun ⟨S, hS, s1, s2⟩ => n1 ?_)
        fun ⟨S, hS, s1, s2⟩ => n2 ?_
      exacts [selection_both hy.ne_zero hy.not_parallel hp hS h1 s1 s2, selection_both hy.ne_zero hy.not_parallel hp hS h2 s1 s2]

end

/-- **The horizontal pair theorem** (math-model 051d), given the searches at 15 and 16 active rays and the search for pairs at
17. -/
theorem horizontalPairs (h : Enumeration) (h16 : OnlyOne16) (h17 : PairsAt17) : HorizontalPairs := by
  classical
  intro Y _ y v hy hf hc
  have hp := hy.ne_zero v
  have act : active y v = {w | Active y (y v) w} := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun e => h2 (symm0 e), hy.not_parallel v w (Ne.symm h1)⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rintro rfl; exact h2 1 (one_smul _ _).symm, fun e => h1 (symm0 e)⟩
  have card : Fintype.card {w // Active y (y v) w} = (active y v).ncard := by
    rw [act, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]; rfl
  obtain ⟨p1, p2⟩ := pairs_of_forced h h16 h17 hy hf (by rw [card]; exact hc)
  have hvu : ∀ {u}, Orth y v u → v ≠ u := by rintro u o rfl; exact hp (inner_self_eq_zero.1 o)
  have nz : ∀ {u}, Orth y v u → cr (y v) (y u) ≠ 0 := fun o => cr_ne hp fun r => hy.not_parallel _ _ (hvu o) r
  -- turning back: the ray is determined by its direction
  have back : ∀ {u w}, Orth y v u → Orth y v w → Dir (cr (y v) (y u)) (cr (y v) (y w)) → u = w := by
    intro u w ou ow d
    have hw : ⟪y w, cr (y v) (y u)⟫_ℝ = 0 := symm0 ((d.zero_iff _).2 (cr_right _ _))
    exact not_dir hy.not_parallel (dir_perp (nz ou) hp (cr_left _ _) (hy.ne_zero w) (hy.ne_zero u) hw (symm0 ow)
      (symm0 (cr_right _ _)) (symm0 ou))
  have two : ∀ {h k}, Two y v h k → TwoDir (y v) (cr (y v) (y h)) (cr (y v) (y k)) := by
    intro h k t
    refine ⟨nz t.left, nz t.right, cr_left _ _, cr_left _ _, fun e => t.apart ?_, fun d => t.ne (back t.left t.right d)⟩
    -- the quarter turn keeps right angles
    have d : Dir (cr (y v) (y h)) (y k) := dir_perp (nz t.right) hp (cr_left _ _) (nz t.left) (hy.ne_zero k) e (cr_left _ _)
      (symm0 (cr_right _ _)) (symm0 t.right)
    exact symm0 ((d.zero_iff _).1 (cr_right _ _))
  have forb : ∀ {h k}, Two y v h k → ForbidsZeroZero y h k → ¬Both y (y v) (cr (y v) (y h)) (cr (y v) (y k)) := by
    rintro h k t hF ⟨c, c1, c2, c3⟩
    rcases hF c (isColouring_of hy c1 c2) with g | g
    · exact c3 h (symm0 t.left) (Or.inl (symm0 (cr_right _ _))) g
    · exact c3 k (symm0 t.right) (Or.inr (symm0 (cr_right _ _))) g
  refine ⟨fun h k h' k' t t' f f' => ?_, fun h16' h k t f => forb t f (p2 (by rw [card]; exact h16') _ _ (two t))⟩
  rcases p1 _ _ _ _ (two t) (two t') (forb t f) (forb t' f') with ⟨a, b⟩ | ⟨a, b⟩
  · rw [back t.left t'.left a, back t.right t'.right b]
  · rw [back t.left t'.right a, back t.right t'.left b, Sym2.eq_swap]

variable [Fintype V]

/-- **The component theorem** (math-model 051d).  In a ray-critical real KS system with at most 31 rays let `v` be any ray.
Exactly one component of `G - N[v]` forbids `v = 1` together with `v` and its neighbours; it has at least 18 rays. -/
theorem eighteen_component (h : Enumeration) (h16 : OnlyOne16) (h17 : PairsAt17) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 31) (v : V) :
    ∃ K : (outside x v).ConnectedComponent, AllZero x (side x v (part K)) v ∧ 18 ≤ (part K).ncard ∧
      23 ≤ 1 + (horizontal x v).ncard + (part K).ncard ∧
      ∀ L : (outside x v).ConnectedComponent, AllZero x (side x v (part L)) v → L = K :=
  eighteen_component' h h16 (prescribedAt17_of_pairs h17) (horizontalPairs h h16 h17) hx hn v

/-- **`G - N[v]` is connected** for a ray with at least `n - 21` neighbours. -/
theorem connected_active (h : Enumeration) (h16 : OnlyOne16) (h17 : PairsAt17) (hx : RayCritical x)
    (hn : Fintype.card V ≤ 31) {v : V} (hd : Fintype.card V ≤ (horizontal x v).ncard + 21) : (outside x v).Connected :=
  connected_of_degree h h16 (oneNeeds_23 h h16 (prescribedAt17_of_pairs h17)) (horizontalPairs h h16 h17) hx hn hd

end OnePair
