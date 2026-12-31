import SingleBit.Statement
import ParityBlocks.Profiles
import IntegralRank.Profile
import ModularRank.Main

/-!
# A smallest witness (057zzba, section 1)

READ THIS.  `minimal`: a smallest sublist whose boundary is one ray has independent rows, over two elements and over ℝ, and is connected.  `card_add_five'`: `t ≤ n - 5` if some basis has all its rays in a second basis (the
proof of `ModularRank.card_add_five`, which asks this of all rays).  `rows`: the possible numbers.  `shape`: the graph on the 19 bases.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used mult_pos mates outer ends mem_mates Unit numFour)
open ParityBlocks
open ModularRank (Indep rel)
open ListedSigns (frameGraph)

namespace SingleBit

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)} {v : V}

/-- A smallest list with the boundary `v`. -/
def Minimal (T : Finset (Finset V)) (v : V) : Prop := boundary T = {v} ∧ ∀ T' ⊆ T, T'.card < T.card → boundary T' ≠ {v}

theorem exists_minimal (b : boundary T = {v}) : ∃ T₀ ⊆ T, Minimal T₀ v := by
  obtain ⟨T₀, sub, b0, min⟩ := least (p := fun T => boundary T = {v}) b
  exact ⟨T₀, sub, b0, fun T' s l => min T' (s.trans sub) l⟩

theorem mult_sdiff {S : Finset (Finset V)} (sub : S ⊆ T) (w : V) : mult T w = mult S w + mult (T \ S) w := by
  unfold mult
  rw [← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset sub]
  exact disjoint_filter_filter disjoint_sdiff

/-- An even part can be taken away; so there is none. -/
theorem Minimal.even_empty (m : Minimal T v) {S : Finset (Finset V)} (sub : S ⊆ T) (e : ∀ w, Even (mult S w)) : S = ∅ := by
  by_contra ne
  refine m.2 (T \ S) sdiff_subset (card_lt_card (sdiff_ssubset sub (nonempty_iff_ne_empty.2 ne))) ?_
  rw [← m.1]; ext w
  rw [mem_boundary, mem_boundary, mult_sdiff sub w, Nat.odd_add']
  exact ⟨fun h => ⟨fun _ => e w, fun _ => h⟩, fun h => h.2 (e w)⟩

theorem mult_filter {c : Finset V → ZMod 2} (w : V) : ((mult (T.filter fun t => c t = 1) w : ℕ) : ZMod 2) = rel T c w := by
  have two : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  rw [mult, card_filter, sum_filter, rel, sum_filter]; push_cast
  refine sum_congr rfl fun t _ => ?_
  by_cases h : w ∈ t <;> simp [h, two]

/-- **Independent rows.** -/
theorem Minimal.indep (m : Minimal T v) : Indep (ZMod 2) T := fun c hc t ht => by
  have := m.even_empty (S := T.filter fun t => c t = 1) (filter_subset _ _) fun w => (ZMod.natCast_eq_zero_iff_even).1 (by rw [mult_filter, hc])
  have two : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  exact two _ fun k => notMem_empty t (this ▸ mem_filter.2 ⟨ht, k⟩)

theorem Minimal.real (m : Minimal T v) : Indep ℝ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact m.indep.real

/-- **Connected.** -/
theorem Minimal.connected (m : Minimal T v) : (baseGraph T).Connected := by
  classical
  have ne : v ∈ used T := boundary_used (m.1 ▸ mem_singleton_self v)
  obtain ⟨t₀, h₀, v₀⟩ := mem_used.1 ne
  have reach : ∀ s : T, (baseGraph T).Reachable ⟨t₀, h₀⟩ s := by
    by_contra k; push Not at k
    obtain ⟨s, hs⟩ := k
    -- the bases that are not reached
    set S : Finset (Finset V) := T.filter fun t => ∃ h : t ∈ T, ¬(baseGraph T).Reachable ⟨t₀, h₀⟩ ⟨t, h⟩ with hS
    have sub : S ⊆ T := filter_subset _ _
    have mS : ∀ {t}, t ∈ S ↔ ∃ h : t ∈ T, ¬(baseGraph T).Reachable ⟨t₀, h₀⟩ ⟨t, h⟩ := fun {t} => by
      rw [hS, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have apart : ∀ w, mult S w = 0 ∨ mult (T \ S) w = 0 := fun w => by
      by_contra k; rw [not_or] at k
      obtain ⟨a, ha, wa⟩ := mem_used.1 (mult_pos.2 k.1); obtain ⟨b, hb, wb⟩ := mem_used.1 (mult_pos.2 k.2)
      rw [mem_sdiff] at hb
      obtain ⟨aT, na⟩ := mS.1 ha
      have rb : (baseGraph T).Reachable ⟨t₀, h₀⟩ ⟨b, hb.1⟩ := by
        by_contra k; exact hb.2 (mS.2 ⟨hb.1, k⟩)
      have ab : a ≠ b := fun e => hb.2 (e ▸ ha)
      exact na (rb.trans (SimpleGraph.Adj.reachable ⟨fun e => ab (congrArg Subtype.val e).symm, w, mem_inter.2 ⟨wb, wa⟩⟩))
    have e : S = ∅ := m.even_empty sub fun w => by
      by_cases wv : w = v
      · subst wv
        have : t₀ ∈ T \ S := mem_sdiff.2 ⟨h₀, fun k => (mS.1 k).2 (SimpleGraph.Reachable.refl _)⟩
        rw [(apart w).resolve_right (mult_pos.1 (mem_used.2 ⟨t₀, this, v₀⟩))]; exact Even.zero
      · rcases apart w with k | k
        · rw [k]; exact Even.zero
        · have h : w ∉ boundary T := by rw [m.1, mem_singleton]; exact wv
          rw [mem_boundary, Nat.not_odd_iff_even, mult_sdiff sub w, k, add_zero] at h; exact h
    exact notMem_empty s.1 (e ▸ mS.2 ⟨s.2, hs⟩)
  exact { preconnected := fun a b => (reach a).symm.trans (reach b), nonempty := ⟨⟨t₀, h₀⟩⟩ }

/-! ### `t ≤ n - 5` -/

open ModularRank in
/-- **At most `n - 5` independent rows**, if one basis `t` has no private ray. -/
theorem card_add_five' (h : Unit x T) {t : Finset V} (ht : t ∈ T) (lo : ∀ v ∈ t, 2 ≤ mult T v) (ind : Indep ℝ T) : T.card + 5 ≤ (used T).card := by
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := SimpleGraph.is3Clique_iff.1 (h.base t ht)
  have F : IsFrame (x a) (x b) (x c) := ⟨h.one a, h.one b, h.one c, ab.2, ac.2, bc.2⟩
  have hat : a ∈ t := by simp [e]
  have hbt : b ∈ t := by simp [e]
  have hct : c ∈ t := by simp [e]
  have ua : ∀ {v}, v ∈ t → v ∈ used T := fun k => mem_used.2 ⟨t, ht, k⟩
  -- another base through an axis has a ray off the other two axes
  have off : ∀ {p q r}, p ∈ t → q ∈ t → r ∈ t → p ≠ q → p ≠ r → ∃ z ∈ used T, ⟪x p, x z⟫_ℝ = 0 ∧ ⟪x q, x z⟫_ℝ ≠ 0 ∧ ⟪x r, x z⟫_ℝ ≠ 0 := fun {p q r} hp hq hr pq pr => by
    obtain ⟨s, hs, ps, qs⟩ := further h (mate_of ht hq hp pq) (lo p hp)
    obtain ⟨w, w', hw, hw', e1, e2, e3⟩ := others h hs ps
    have a1 := h.adj hs ps hw e1
    have no : ∀ {q'}, q' ∈ t → p ≠ q' → ⟪x q', x w⟫_ℝ ≠ 0 := fun hq' pq' k => by
      have wt := third h.sq (h.base t ht) hp hq' pq' a1 (adj_of0 h k)
      exact qs (h.eq_of hs ht e1 ps hw hp wt ▸ hq)
    exact ⟨w, mem_used.2 ⟨s, hs, hw⟩, a1.2, no hq pq, no hr pr⟩
  let Φ : ((T → ℝ) × (Fin 5 → ℝ)) →ₗ[ℝ] (used T → ℝ) :=
    { toFun := fun k v => ∑ s : T, k.1 s * (if v.1 ∈ s.1 then 1 else 0) + quad (x a) (x b) (x c) k.2 (x v)
      map_add' := fun k l => by ext v; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib, quad]; ring
      map_smul' := fun r k => by ext v; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, quad, RingHom.id_apply, mul_add, mul_sum, mul_assoc] }
  have inj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun k hk => ?_
    let C : Finset V → ℝ := fun s => if hs : s ∈ T then k.1 ⟨s, hs⟩ else 0
    have rC : ∀ v, rel T C v = ∑ s : T, k.1 s * (if v ∈ s.1 then 1 else 0) := fun v => by
      rw [rel, sum_filter, ← sum_coe_sort T]
      refine sum_congr rfl fun s _ => ?_
      simp only [C, s.2, dite_true]; split_ifs <;> simp
    have z : ∀ v ∈ used T, rel T C v + quad (x a) (x b) (x c) k.2 (x v) = 0 := fun v hv => by rw [rC]; exact congrFun hk ⟨v, hv⟩
    have s0 : ∑ v ∈ used T, quad (x a) (x b) (x c) k.2 (x v) ^ 2 = 0 := by
      have := sum_rel T C fun v => quad (x a) (x b) (x c) k.2 (x v)
      have r0 : ∑ s ∈ T, C s * ∑ v ∈ s, quad (x a) (x b) (x c) k.2 (x v) = 0 := sum_eq_zero fun s hs => by rw [quad_base h hs F, mul_zero]
      rw [← neg_eq_zero, ← this.trans r0, ← sum_neg_distrib]
      exact sum_congr rfl fun v hv => by rw [eq_neg_of_add_eq_zero_left (z v hv)]; ring
    have q0 : ∀ v ∈ used T, quad (x a) (x b) (x c) k.2 (x v) = 0 := fun v hv => pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s0 v hv)
    have ba := ab.symm.2; have ca := ac.symm.2; have cb := bc.symm.2
    have ha := q0 a (ua hat); have hb := q0 b (ua hbt)
    simp only [quad, self_one (h.one _), ab.2, ac.2, bc.2, ba, ca, cb] at ha hb
    have d0 : k.2 0 = 0 := by linarith
    have d1 : k.2 1 = 0 := by linarith
    obtain ⟨u, hu, u1, u2, u3⟩ := off hat hbt hct ab.1 ac.1
    obtain ⟨v, hv, v1, v2, v3⟩ := off hbt hat hct ab.1.symm bc.1
    obtain ⟨w, hw, w1, w2, w3⟩ := off hct hat hbt ac.1.symm bc.1.symm
    have flip : ∀ {p q : V}, ⟪x p, x q⟫_ℝ = ⟪x q, x p⟫_ℝ := real_inner_comm _ _
    have hu := q0 u hu; have hv := q0 v hv; have hw := q0 w hw
    simp only [quad, d0, d1, u1, zero_mul, mul_zero, zero_add] at hu
    simp only [quad, d0, d1, v1, zero_mul, mul_zero, zero_add, add_zero, flip (p := v) (q := b)] at hv
    simp only [quad, d0, d1, w1, zero_mul, mul_zero, zero_add, add_zero, flip (p := w) (q := c)] at hw
    have d4 : k.2 4 = 0 := (mul_eq_zero.1 hu).resolve_right (mul_ne_zero u2 (by rw [flip]; exact u3))
    have d3 : k.2 3 = 0 := (mul_eq_zero.1 hv).resolve_right (mul_ne_zero v2 (by rw [flip]; exact v3))
    have d2 : k.2 2 = 0 := (mul_eq_zero.1 hw).resolve_right (mul_ne_zero w2 (by rw [flip]; exact w3))
    have k2 : k.2 = 0 := by ext i; fin_cases i <;> assumption
    have rz : ∀ v, rel T C v = 0 := fun v => by
      by_cases hv : v ∈ used T
      · have := z v hv; rw [k2] at this; simpa [quad] using this
      · exact rel_unused C hv
    have c0 := ind C rz
    refine Prod.ext (funext fun s => ?_) k2
    have := c0 s.1 s.2
    simp only [C, s.2, dite_true] at this; exact this
  have := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod] using this

/-! ### The numbers -/

theorem excess_eq (T : Finset (Finset V)) (w : V) : excess T w = surplus T w - privates T w := by
  have e : (privates T w : ℤ) = ∑ y ∈ mates T w, if mult T y = 1 then 1 else 0 := by
    have : privates T w = ∑ y ∈ mates T w, if mult T y = 1 then 1 else 0 := by
      rw [← card_filter, privates]; congr 1; ext y; rw [mem_inter, mem_filter, mem_single]
    rw [this]; push_cast; rfl
  rw [e, surplus, excess]; push_cast; rw [← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  have := mult_pos.1 (mate_used hy)
  split_ifs with k <;> omega

/-- The solutions of the equations and bounds of section 1. -/
theorem table (n : ℕ) (hn : n < 31) (t : ℕ) (ht : t < 26) (k : ℕ) (hk : k < 14) : 25 ≤ n → t + 5 ≤ n → (3 * t + 1 = 2 * n + 2 * k → (0 < k → 18 ≤ t) → (t, 1, k, n) = (19, 1, 0, 29) ∨ (t, 1, k, n) ∈ listed ++ noGraph) ∧
    (3 * t = 2 * n + 1 + 2 * k → (0 < k → 20 ≤ t) → (t, 3, k, n) = (19, 1, 0, 29) ∨ (t, 3, k, n) ∈ listed ++ noGraph) := by
  have a : ∀ (n : Fin 31) (t : Fin 26) (k : Fin 14), 25 ≤ n.1 → t.1 + 5 ≤ n.1 → 3 * t.1 + 1 = 2 * n.1 + 2 * k.1 → (0 < k.1 → 18 ≤ t.1) → (t.1, 1, k.1, n.1) ∈ (19, 1, 0, 29) :: (listed ++ noGraph) := by decide +kernel
  have b : ∀ (n : Fin 31) (t : Fin 26) (k : Fin 14), 25 ≤ n.1 → t.1 + 5 ≤ n.1 → 3 * t.1 = 2 * n.1 + 1 + 2 * k.1 → (0 < k.1 → 20 ≤ t.1) → (t.1, 3, k.1, n.1) ∈ (19, 1, 0, 29) :: (listed ++ noGraph) := by decide +kernel
  exact fun h1 h2 => ⟨fun h3 h4 => List.mem_cons.1 (a ⟨n, hn⟩ ⟨t, ht⟩ ⟨k, hk⟩ h1 h2 h3 h4), fun h3 h4 => List.mem_cons.1 (b ⟨n, hn⟩ ⟨t, ht⟩ ⟨k, hk⟩ h1 h2 h3 h4)⟩

/-- **057zzba, section 1, the numbers.**  `n ≥ 25` is 057zzay. -/
theorem rows (hx : RealRays x) (h : Bases x T) (m : Minimal T v) (n25 : 25 ≤ (used T).card) (n30 : (used T).card ≤ 30) :
    (∀ w ∈ used T, w ≠ v → mult T w = 2 ∨ mult T w = 4) ∧ ((T.card, mult T v, numFour T, (used T).card) = (19, 1, 0, 29) ∨ ∃ p ∈ listed ++ noGraph, LoneRow p T) := by
  obtain ⟨y, u, -⟩ := unit_of hx h
  have odd : Odd (mult T v) := mem_boundary.1 (m.1 ▸ mem_singleton_self v)
  have hv : v ∈ used T := boundary_used (m.1 ▸ mem_singleton_self v)
  have even : ∀ w, w ≠ v → Even (mult T w) := fun w k => by
    have : w ∉ boundary T := by rw [m.1, mem_singleton]; exact k
    rwa [mem_boundary, Nat.not_odd_iff_even] at this
  have sv : single T ⊆ {v} := fun w hw => by rw [← m.1, mem_boundary, mem_single.1 hw]; decide
  have p1 : (single T).card ≤ 1 := (card_le_card sv).trans (by simp)
  have pw : ∀ w, privates T w ≤ (single T).card := fun w => card_le_card inter_subset_right
  have pv : privates T v = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => by
    rw [mem_inter] at ha
    have := mem_singleton.1 (sv ha.2); subst this
    obtain ⟨_, _, _, _, ne⟩ := mem_mates.1 ha.1; exact ne rfl)
  have mv : mult T v = 1 ∨ mult T v = 3 := by
    have := count_rays u hv; obtain ⟨j, hj⟩ := odd; omega
  have rest : ∀ w ∈ used T, w ≠ v → mult T w = 2 ∨ mult T w = 4 := fun w hw wv => by
    have := count_rays u hw; have := pw w; have := mult_pos.1 hw; obtain ⟨j, hj⟩ := even w wv; omega
  refine ⟨rest, ?_⟩
  have le : ∀ w ∈ used T, mult T w ≤ 4 := fun w hw => by
    by_cases k : w = v
    · subst k; omega
    · have := rest w hw k; omega
  obtain ⟨i1, i2⟩ := incidences h.three le
  rw [show (boundary T).card = 1 by rw [m.1, card_singleton]] at i2
  have s1 : (single T).card = if mult T v = 1 then 1 else 0 := by
    split_ifs with k
    · exact le_antisymm p1 (card_pos.2 ⟨v, mem_single.2 k⟩)
    · refine card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => k ?_)
      have := mem_singleton.1 (sv ha); subst this; exact mem_single.1 ha
  have star : ∀ w ∈ used T, 1 + 6 * (mult T w : ℤ) + 2 * excess T w ≤ (used T).card ∧ 5 * (mult T w : ℤ) + 2 * excess T w ≤ T.card := fun w hw => by
    have a := count_rays u hw; have b := outer_add u w; obtain ⟨c1, c2⟩ := count_bases u hw; have := pw w
    rw [excess_eq]
    refine ⟨by omega, ?_⟩
    by_cases k : privates T w < (single T).card
    · have := c2 k; omega
    · omega
  have k20 : 0 < numFour T → 20 ≤ T.card + 2 * (single T).card := fun k => by
    obtain ⟨w, hw⟩ := card_pos.1 k; rw [mem_filter] at hw
    have := (star w hw.1).2; rw [excess_eq, hw.2] at this; have := pw w; omega
  -- a basis without private rays
  have five : T.card + 5 ≤ (used T).card := by
    have c2 : 1 < T.card := by
      by_contra k
      have := i1; have : ((used T).filter fun v => mult T v = 4).card = 0 := by
        by_contra j; have := k20 (Nat.pos_of_ne_zero j); omega
      omega
    obtain ⟨t, ht, nt⟩ : ∃ t ∈ T, ∀ w ∈ t, w ∉ single T := by
      by_contra k; push Not at k
      have all : ∀ t ∈ T, v ∈ t ∧ mult T v = 1 := fun t ht => by
        obtain ⟨w, hw, ws⟩ := k t ht
        have := mem_singleton.1 (sv ws); subst this; exact ⟨hw, mem_single.1 ws⟩
      obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < T.card)
      have := (all t ht).2; rw [mult, filter_true_of_mem fun t ht => (all t ht).1] at this; omega
    refine card_add_five' u ht (fun w hw => ?_) m.real
    have := mult_pos.1 (mem_used.2 ⟨t, ht, hw⟩); have : mult T w ≠ 1 := fun k => nt w hw (mem_single.2 k)
    omega
  have L : ∀ t r k n, T.card = t → mult T v = r → numFour T = k → (used T).card = n → LoneRow (t, r, k, n) T := fun t r k n e1 e2 e3 e4 =>
    { three := h.three, card := e1, rays := e4, centre := ⟨v, m.1, e2⟩, four := e3
      rest := fun w hw nb => rest w hw fun k => nb (by rw [m.1, k]; exact mem_singleton_self v)
      square := fun a b c d ab cd k => cd (noSquare hx.1 hx.2 a b c d ab (frame_le h k.1) (frame_le h k.2.1) (frame_le h k.2.2.1) (frame_le h k.2.2.2))
      star := fun w hw => by have := star w hw; rw [e1, e4] at this; exact this }
  change _ = _ + _ + 2 * numFour T at i1
  have key : ∀ t r k n, T.card = t → mult T v = r → numFour T = k → (used T).card = n → (t, r, k, n) = (19, 1, 0, 29) ∨ (t, r, k, n) ∈ listed ++ noGraph := fun t r k n e1 e2 e3 e4 => by
    rw [e1, e4, e3] at i1; rw [e1, e3] at k20; rw [e1, e4] at five; rw [e4] at n25 n30; rw [e2] at s1 mv
    obtain ⟨t1, t2⟩ := table n (by omega) t (by omega) k (by omega) n25 five
    rcases mv with rfl | rfl
    · rw [ite_eq_left rfl] at s1; exact t1 (by omega) fun h => by have := k20 h; omega
    · rw [ite_eq_right (by norm_num)] at s1; exact t2 (by omega) fun h => by have := k20 h; omega
  rcases key _ _ _ _ rfl rfl rfl rfl with k | k
  · exact Or.inl k
  · exact Or.inr ⟨_, k, L _ _ _ _ rfl rfl rfl rfl⟩

/-! ### The graph on the 19 bases -/

theorem nineteen (m : ∀ w ∈ used T, w ≠ v → mult T w = 2 ∨ mult T w = 4) (e : (T.card, mult T v, numFour T, (used T).card) = (19, 1, 0, 29)) : Nineteen T v := by
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1, e.2.2.2, e.2.1, fun w hw wv => (m w hw wv).resolve_right fun k => notMem_empty w (card_eq_zero.1 e.2.2.1 ▸ mem_filter.2 ⟨hw, k⟩)⟩

theorem Nineteen.le_two (N : Nineteen T v) (w : V) : mult T w ≤ 2 := by
  by_cases h : w ∈ used T
  · by_cases k : w = v
    · rw [k, N.once]; norm_num
    · rw [N.twice w h k]
  · by_contra k; exact h (mult_pos.2 (by omega))

/-- Two bases through a ray in at most two: there is no third. -/
theorem no_third {w : V} (l : mult T w ≤ 2) {a b c : Finset V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (wa : w ∈ a) (wb : w ∈ b) (wc : w ∈ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  have : ({a, b, c} : Finset (Finset V)) ⊆ T.filter fun t => w ∈ t := fun t ht => by
    simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> exact mem_filter.2 ⟨‹_›, ‹_›⟩
  have := card_le_card this
  rw [card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at this
  unfold mult at l; omega

theorem shape (hx : RealRays x) (h : Bases x T) (N : Nineteen T v) (con : (baseGraph T).Connected) : Shape T v := by
  have sq := noSquare hx.1 hx.2
  have adj : ∀ {t p q}, t ∈ T → p ∈ t → q ∈ t → p ≠ q → (orthGraph x).Adj p q := fun ht hp hq pq => (h _ ht).isClique hp hq pq
  refine ⟨con, fun t => ?_, ?_, ?_⟩
  · -- the other basis through a ray that is not `v`
    have other : ∀ w ∈ t.1, w ≠ v → ∃ s : T, s ≠ t ∧ w ∈ s.1 := fun w hw wv => by
      have two := N.twice w (mem_used.2 ⟨t, t.2, hw⟩) wv
      have : 0 < ((T.filter fun s => w ∈ s).erase t.1).card := by rw [card_erase_of_mem (mem_filter.2 ⟨t.2, hw⟩)]; unfold mult at two; omega
      obtain ⟨s, hs⟩ := card_pos.1 this
      rw [mem_erase, mem_filter] at hs
      exact ⟨⟨s, hs.2.1⟩, fun e => hs.1 (congrArg Subtype.val e), hs.2.2⟩
    have : Nonempty T := ⟨t⟩
    choose! f f1 f2 using other
    have e : (baseGraph T).neighborSet t = ((t.1.erase v).image f : Finset T) := by
      ext s
      rw [SimpleGraph.mem_neighborSet, mem_coe, mem_image]
      constructor
      · rintro ⟨ts, w, hw⟩
        rw [mem_inter] at hw
        have wv : w ≠ v := fun k => by
          have := card_le_one.1 (by have := N.once; rw [mult] at this; exact this.le) t.1 (mem_filter.2 ⟨t.2, k ▸ hw.1⟩) s.1 (mem_filter.2 ⟨s.2, k ▸ hw.2⟩)
          exact ts (Subtype.ext this)
        refine ⟨w, mem_erase.2 ⟨wv, hw.1⟩, ?_⟩
        by_contra k
        exact no_third (N.le_two w) t.2 s.2 (f w).2 hw.1 hw.2 (f2 w hw.1 wv) (fun e => ts (Subtype.ext e)) (fun e => f1 w hw.1 wv (Subtype.ext e.symm)) fun e => k (Subtype.ext e.symm)
      · rintro ⟨w, hw, rfl⟩
        rw [mem_erase] at hw
        exact ⟨(f1 w hw.2 hw.1).symm, w, mem_inter.2 ⟨hw.2, f2 w hw.2 hw.1⟩⟩
    rw [e, Set.ncard_coe_finset, card_image_of_injOn]
    · split_ifs with k
      · rw [card_erase_of_mem k, (h _ t.2).card_eq]
      · rw [erase_eq_of_notMem k, (h _ t.2).card_eq]
    · intro a ha b hb ab
      rw [mem_coe, mem_erase] at ha hb
      by_contra ne
      have := same sq (h _ t.2) (h _ (f a).2) ne ha.2 hb.2 (f2 a ha.2 ha.1) (by have := f2 b hb.2 hb.1; rwa [← ab] at this)
      exact f1 a ha.2 ha.1 (Subtype.ext this.symm)
  · rintro a b c ⟨⟨ab, p, hp⟩, ⟨bc, q, hq⟩, ⟨ca, r, hr⟩⟩
    rw [mem_inter] at hp hq hr
    have ab' : a.1 ≠ b.1 := fun e => ab (Subtype.ext e); have bc' : b.1 ≠ c.1 := fun e => bc (Subtype.ext e); have ca' : c.1 ≠ a.1 := fun e => ca (Subtype.ext e)
    have pq : p ≠ q := fun e => no_third (N.le_two p) a.2 b.2 c.2 hp.1 hp.2 (e ▸ hq.2) ab' ca'.symm bc'
    have qr : q ≠ r := fun e => no_third (N.le_two q) a.2 b.2 c.2 (e ▸ hr.2) hq.1 hq.2 ab' ca'.symm bc'
    have rp : r ≠ p := fun e => no_third (N.le_two p) a.2 b.2 c.2 hp.1 hp.2 (e ▸ hr.1) ab' ca'.symm bc'
    have qa : q ∈ a.1 := third sq (h _ a.2) hr.2 hp.1 rp (adj c.2 hr.1 hq.2 qr.symm) (adj b.2 hp.2 hq.1 pq)
    exact ab' (same sq (h _ a.2) (h _ b.2) pq hp.1 qa hp.2 hq.1)
  · rintro a b c d ac bd ⟨⟨ab, p, hp⟩, ⟨bc, q, hq⟩, ⟨cd, r, hr⟩, ⟨da, s, hs⟩⟩
    rw [mem_inter] at hp hq hr hs
    have ne : ∀ {a b : T}, a ≠ b → a.1 ≠ b.1 := fun k e => k (Subtype.ext e)
    have pq : p ≠ q := fun e => no_third (N.le_two p) a.2 b.2 c.2 hp.1 hp.2 (e ▸ hq.2) (ne ab) (ne ac) (ne bc)
    have qr : q ≠ r := fun e => no_third (N.le_two q) b.2 c.2 d.2 hq.1 hq.2 (e ▸ hr.2) (ne bc) (ne bd) (ne cd)
    have rs : r ≠ s := fun e => no_third (N.le_two r) c.2 d.2 a.2 hr.1 hr.2 (e ▸ hs.2) (ne cd) (ne ac.symm) (ne da)
    have sp : s ≠ p := fun e => no_third (N.le_two p) a.2 b.2 d.2 hp.1 hp.2 (e ▸ hs.1) (ne ab) (ne da.symm) (ne bd)
    have pr : p ≠ r := fun e => no_third (N.le_two p) a.2 b.2 c.2 hp.1 hp.2 (e ▸ hr.1) (ne ab) (ne ac) (ne bc)
    have qs : q = s := sq p r q s pr (adj b.2 hp.2 hq.1 pq) (adj c.2 hr.1 hq.2 qr.symm) (adj a.2 hp.1 hs.2 sp.symm) (adj d.2 hr.2 hs.1 rs)
    exact no_third (N.le_two q) b.2 c.2 d.2 hq.1 hq.2 (qs ▸ hs.1) (ne bc) (ne bd) (ne cd)

end SingleBit
