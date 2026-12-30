import SixCycles.Pentagon
import SixCycles.Classify
import SixCycles.Table
import SixCycles.Loose

/-!
# 14 bases, 29 rays, and the main theorems (046c)
-/

open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules SharedOnce SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (OfType priv ex)

variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- Two rays in near bases are not at a right angle. -/
lemma near_not (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {A A' C C' : Finset V} (hA : A ∈ T) (hA' : A' ∈ T)
    (hC : C ∈ T) (hC' : C' ∈ T) (aa : A ≠ A') (ee : C ≠ C') (n1 : A ≠ C) (n2 : A ≠ C') (n3 : A' ≠ C) {v u : V} (v1 : v ∈ A) (v2 : v ∈ A')
    (u1 : u ∈ C) (u2 : u ∈ C') (h : (GB V).Adj A C ∨ ∃ P ∈ T, P ≠ A' ∧ P ≠ C' ∧ (GB V).Adj A P ∧ (GB V).Adj P C) : ¬(orthGraph x).Adj v u := by
  -- a ray is in at most two bases
  have three : ∀ {P Q R : Finset V} {w : V}, P ∈ T → Q ∈ T → R ∈ T → P ≠ Q → P ≠ R → Q ≠ R → w ∈ P → w ∈ Q → w ∉ R := fun {P Q R w} hP hQ hR pq pr qr h1 h2 h3 => by
    have : ({P, Q, R} : Finset (Finset V)) ⊆ through T w := fun S hS => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩
    have := (Finset.card_le_card this).trans (hF w)
    rw [Finset.card_insert_of_notMem (by simp [pq, pr]), Finset.card_pair qr] at this
    omega
  intro a
  rcases h with h | ⟨P, hP, p1, p2, h1, h2⟩
  · obtain ⟨-, w, w1, w2⟩ := gb_adj.1 h
    have vw : v ≠ w := fun e => three hA hA' hC aa n1 n3 v1 v2 (e ▸ w2)
    have uw : u ≠ w := fun e => three hC hC' hA ee n1.symm n2.symm u1 u2 (e ▸ w1)
    exact vw (TwoWinners.separate_of_rays hx hT A hA u (three hC hC' hA ee n1.symm n2.symm u1 u2) v v1 w w1 a.symm ((hT C hC).isClique u1 w2 uw))
  · obtain ⟨ap, w, w1, w2⟩ := gb_adj.1 h1
    obtain ⟨pc, z, z1, z2⟩ := gb_adj.1 h2
    have vw : v ≠ w := fun e => three hA hA' hP aa ap p1.symm v1 v2 (e ▸ w2)
    have uz : z ≠ u := fun e => three hC hC' hP ee pc.symm p2.symm u1 u2 (e ▸ z1)
    have wz : w ≠ z := fun e => three hA hP hC ap n1 pc w1 w2 (e ▸ z2)
    have vz : v ≠ z := fun e => three hA hA' hP aa ap p1.symm v1 v2 (e ▸ z1)
    have wu : w ≠ u := fun e => three hC hC' hP ee pc.symm p2.symm u1 u2 (e ▸ w2)
    exact BowTies.no_ring_of_four hx vz wu ((hT A hA).isClique v1 w1 vw).2 ((hT P hP).isClique w2 z1 wz).2 ((hT C hC).isClique z2 u1 uz).2 a.symm.2

/-- The rays with an extra pair to a centre: at most `M`. -/
lemma few_forbidden {S : Finset V} (h : ∀ y ∈ S, ∃ v, Shared T v ∧ (extraGraph G T).Adj v y) : S.card ≤ numEnds G T := by
  have : S ⊆ (Finset.univ.filter (Shared T)).biUnion fun v => Finset.univ.filter fun y => (extraGraph G T).Adj v y := fun y hy => by
    obtain ⟨v, sv, a⟩ := h y hy
    exact Finset.mem_biUnion.2 ⟨v, by simpa using sv, by simpa using a⟩
  refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_))
  rw [← SharedOnce.card_ext]
  exact Finset.card_le_card fun y hy => by simpa [FlatBudget.ext] using hy

/-- **29 rays**: at least 14 extra pairs. -/
theorem twenty_nine (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hp : ∀ v ∈ priv T, 1 ≤ ex G T v)
    (h14 : T.card = 14) (h29 : (T.biUnion id).card = 29) : 14 ≤ numExtra G T := by
  by_contra h'
  have hr := FlatBudget.rays_of hx
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := basesOf hx hT
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have w13 : numShared T = 13 := by omega
  have p16 : (priv T).card = 16 := by omega
  obtain ⟨X, Y⟩ := caps hx hT hF unc hp p16 rfl rfl
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := limits hr hT' hF
  have o4 : (lv T 1).card ≠ 0 → (OddCycles.oddRings T).card ≤ 4 := fun h => by
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    exact four_rings hr hT' hF h14 (Or.inr ⟨w13, A, mem_lv.1 hA⟩)
  have o8 := eight_rings x T hr hT' hF (by omega)
  obtain ⟨k1, k2, -⟩ := counts hT hF
  rw [w13] at l1 l3 l4 l5
  have shape := arith29 (a := (lv T 1).card) (b := (lv T 2).card) (c := (lv T 3).card) (e₃ := (inner T (lv T 3)).card)
    (i := (inner T (lv T 2 ∪ lv T 3)).card) (L := room T) (M := numEnds G T) (o := (OddCycles.oddRings T).card) (B := numExtra G T)
    (by omega) X Y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => by rw [Int.toNat_natCast]; exact_mod_cast l6 (by omega))
    (fun h => by rw [← Nat.cast_add, Int.toNat_natCast]; exact_mod_cast l7 (by omega)) (fun h => by exact_mod_cast o4 (by exact_mod_cast h)) (by omega)
  have b0 : (lv T 1).card = 0 ∧ (lv T 2).card = 4 ∧ (lv T 3).card = 6 := by
    rcases shape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3, s4⟩
    · exact ⟨by exact_mod_cast s1, by exact_mod_cast s2, by exact_mod_cast s3⟩
    · -- the two bases with one centre are not joined
      exfalso
      have s1 : (lv T 1).card = 2 := by exact_mod_cast s1
      have s2 : (lv T 2).card = 3 := by exact_mod_cast s2
      have s3 : (lv T 3).card = 6 := by exact_mod_cast s3
      have s4 : room T = 2 := by exact_mod_cast s4
      have c6 : (inner T (lv T 3)).card ≤ 6 := by have := l6 (by omega); rwa [s3] at this
      have := (room_more hr hT' hF).2 fun v sv m0 => by
        obtain ⟨s, t, sT, tT, st, e, vs, vt, h1, h2, h3, -, m⟩ := centre hT hF sv
        have w := without_two hr hT' hF sT tT st vs vt
        have co := card_out (T := T) (R := {s, t}) (by
          intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl <;> exact mem_NN.2 ⟨by assumption, by omega⟩)
        rw [Finset.card_pair st, card_NN hT'] at co
        exact no_nine hr hT' hF (Finset.sdiff_subset.trans NN_sub) (by omega) (by omega : (inner T (NN T \ {s, t})).card = 12)
      omega
  obtain ⟨a0, b4, c6⟩ := b0
  have z4 : (lv T 0).card = 4 := by omega
  have h4 : 4 ≤ (T.filter fun t => (sharedIn T t).card = 0).card := z4.ge
  obtain ⟨-, -, -, -, mo⟩ := shape29 hr hT' hF h14 w13 h4
  obtain ⟨g, B, Bi, Bs, Ba⟩ := classify hr hT' hF h14 w13 h4
  have BT : ∀ i, B i ∈ T ∧ dg T (B i) ≠ 0 := fun i => (Bs _).1 ⟨i, rfl⟩
  have Bd : ∀ i, dg T (B i) = dj g i := fun i => by
    rw [← nb_NN hr hT' hF (mem_NN.2 (BT i)), dj, ← Finset.card_image_of_injective _ Bi]
    congr 1; ext A
    simp only [mem_nb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := (Bs A).2 (mem_NN.1 h1)
      exact ⟨j, (Ba i j).1 h2, rfl⟩
    · rintro ⟨j, h, rfl⟩; exact ⟨mem_NN.2 (BT j), (Ba i j).2 h⟩
  obtain ⟨a, b, hab⟩ := types hF
  have a2 : ∀ v, Shared T v → a v = 2 := fun v sv => (most_eq (hab v sv).1 (hab v sv).2).symm.trans (mo v sv)
  have R0 : room T = 0 := Finset.sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (mo v (Finset.mem_filter.1 hv).2).ge
  by_cases M2 : numEnds G T ≤ 2
  · -- a colouring: the five centres of the matching, and winners in the loose bases
    choose hm m m1 m2 using fun k => gb_adj.1 ((Ba _ _).2 (mat_adj g k))
    have ms : ∀ k, Shared T (m k) := fun k => ⟨_, (BT _).1, _, (BT _).1, hm k, m1 k, m2 k⟩
    have free : ∀ k l, ¬(orthGraph x).Adj (m k) (m l) := fun k l a => by
      by_cases kl : k = l
      · subst kl; exact a.ne rfl
      obtain ⟨⟨d1, d2, d3, d4⟩, h⟩ := mat_near g k l kl
      have nr : ∀ {i i' j j'}, Near g i i' j j' → (GB V).Adj (B i) (B j) ∨ ∃ P ∈ T, P ≠ B i' ∧ P ≠ B j' ∧ (GB V).Adj (B i) P ∧ (GB V).Adj P (B j) := by
        rintro i i' j j' (h | ⟨p, h1, h2, h3, h4⟩)
        · exact Or.inl ((Ba _ _).2 h)
        · exact Or.inr ⟨B p, (BT p).1, Bi.ne h1, Bi.ne h2, (Ba _ _).2 h3, (Ba _ _).2 h4⟩
      rcases h with h | h | h | h
      · exact near_not hr hT' hF (BT _).1 (BT _).1 (BT _).1 (BT _).1 (hm k) (hm l) (Bi.ne d1) (Bi.ne d2) (Bi.ne d3) (m1 k) (m2 k) (m1 l) (m2 l) (nr h) a
      · exact near_not hr hT' hF (BT _).1 (BT _).1 (BT _).1 (BT _).1 (hm k) (hm l).symm (Bi.ne d2) (Bi.ne d1) (Bi.ne d4) (m1 k) (m2 k) (m2 l) (m1 l) (nr h) a
      · exact near_not hr hT' hF (BT _).1 (BT _).1 (BT _).1 (BT _).1 (hm k).symm (hm l) (Bi.ne d3) (Bi.ne d4) (Bi.ne d1) (m2 k) (m1 k) (m1 l) (m2 l) (nr h) a
      · exact near_not hr hT' hF (BT _).1 (BT _).1 (BT _).1 (BT _).1 (hm k).symm (hm l).symm (Bi.ne d4) (Bi.ne d3) (Bi.ne d2) (m2 k) (m1 k) (m2 l) (m1 l) (nr h) a
    have T0 : ∀ {t}, t ∈ lv T 0 ↔ t ∈ T ∧ dg T t = 0 := mem_lv
    have loose : ∀ t ∈ lv T 0, ∀ v ∈ t, ¬Shared T v := fun t ht v vt sv => by
      have := Finset.card_pos.2 ⟨v, mem_sharedIn.2 ⟨vt, sv⟩⟩
      have := (T0.1 ht).2; unfold dg at this; omega
    let bad : Finset V := Finset.univ.filter fun y => (∃ t ∈ lv T 0, y ∈ t) ∧ ∃ k, G.Adj (m k) y
    have bad2 : bad.card ≤ 2 := (few_forbidden (G := G) (T := T) fun y hy => by
      obtain ⟨-, ⟨t, ht, yt⟩, k, adj⟩ := Finset.mem_filter.1 hy
      refine ⟨m k, ms k, ⟨adj, fun s hs h1 h2 => ?_⟩, ⟨_, (BT _).1, m1 k⟩, ⟨t, (T0.1 ht).1, yt⟩⟩
      by_cases st : s = t
      · subst st; exact loose s ht _ h1 (ms k)
      · exact loose t ht y yt ⟨s, hs, t, (T0.1 ht).1, st, h2, yt⟩).trans M2
    have : Nonempty V := ⟨m 0⟩
    obtain ⟨f, f1, f2⟩ := loose_choice hr (fun t ht => hT' t (T0.1 ht).1) (fun s hs t ht v v1 v2 => by
      by_contra st
      exact loose s hs v v1 ⟨s, (T0.1 hs).1, t, (T0.1 ht).1, st, v1, v2⟩) z4.le bad2
    have og : ∀ {v u}, G.Adj v u → (orthGraph x).Adj v u := fun {v u} h => ⟨h.ne, hx.orth _ _ h⟩
    have mf : ∀ k, ∀ t ∈ lv T 0, ¬G.Adj (m k) (f t) := fun k t ht h =>
      (f1 t ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨t, ht, (f1 t ht).1⟩, k, h⟩)
    obtain ⟨t, tT, ht⟩ := unc {v | (∃ k, v = m k) ∨ ∃ t ∈ lv T 0, v = f t} (by
      rintro v (⟨k, rfl⟩ | ⟨s, hs, rfl⟩) w (⟨l, rfl⟩ | ⟨t, ht, rfl⟩) h
      · exact free k l (og h)
      · exact mf k t ht h
      · exact mf l s hs h.symm
      · exact f2 s hs t ht (og h))
    by_cases t0 : dg T t = 0
    · have h := T0.2 ⟨tT, t0⟩
      exact ht _ (f1 t h).1 (Or.inr ⟨t, h, rfl⟩)
    · obtain ⟨i, rfl⟩ := (Bs t).2 ⟨tT, t0⟩
      obtain ⟨k, rfl | rfl⟩ := mat_all g i
      · exact ht _ (m1 k) (Or.inl ⟨k, rfl⟩)
      · exact ht _ (m2 k) (Or.inl ⟨k, rfl⟩)
  · -- the rings of the table
    have ring : ∀ k, ∃ r, Ring6 T (fun t => B (rng g k t)) r := fun k =>
      ring_of (fun _ => (BT _).1) (fun t t' h => rng_inj g k t t' (Bi h)) fun t => (Ba _ _).2 (rng_adj g k t)
    choose r hR using ring
    have F := (six_cycle_rule x G T hx hT hF unc hp a b hab (ι := Fin 4) (fun k => (wgt g k : ℝ)) (fun k t => B (rng g k t)) r (fun _ => Nat.cast_nonneg _) hR
      (fun k i => Or.inl (a2 _ ((hR k).shared hF i)))
      (fun v => by
        by_cases on : ∃ k, v ∈ Set.range (r k)
        · obtain ⟨k, i, rfl⟩ := on
          have sv := (hR k).shared hF i
          have e := (hR k).through_eq hF i
          set p := rng g k i with hpi
          set q := rng g k (i + 1) with hqi
          have pq : Joined g p q := rng_adj g k i
          -- the type of this centre
          have ab : a (r k i) + b (r k i) + 2 = dj g p + dj g q := by
            obtain ⟨s, t, sT, tT, st, e', vs, vt, h1, h2, h3, ty, -⟩ := centre hT hF sv
            obtain ⟨e1, e2⟩ := ReflectedRepairs.type_eq (hab _ sv).1 (hab _ sv).2 ty (by omega)
            have n : B p ≠ B q := ((Ba p q).2 pq).ne
            have s1 : ∑ A ∈ through T (r k i), dg T A = dg T s + dg T t := by rw [e', Finset.sum_pair st]
            have s2 : ∑ A ∈ through T (r k i), dg T A = dg T (B p) + dg T (B q) := by
              rw [show through T (r k i) = {B p, B q} from e, Finset.sum_pair n]
            rw [← Bd p, ← Bd q]; omega
          have on : ∀ l, r k i ∈ Set.range (r l) → On (rng g l) p q := by
            rintro l ⟨j, hj⟩
            have e2 := (hR l).through_eq hF j
            rw [hj, e] at e2
            have h1 : B (rng g l j) ∈ ({B p, B q} : Finset _) := by rw [show ({B p, B q} : Finset (Finset V)) = _ from e2]; simp
            have h2 : B (rng g l (j + 1)) ∈ ({B p, B q} : Finset _) := by rw [show ({B p, B q} : Finset (Finset V)) = _ from e2]; simp
            have n : rng g l j ≠ rng g l (j + 1) := fun h => z1 j (rng_inj g l _ _ h)
            simp only [Finset.mem_insert, Finset.mem_singleton, Bi.eq_iff] at h1 h2
            refine ⟨j, ?_⟩
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) n
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) n
          have L := load g p q pq
          have le : ∑ l with r k i ∈ Set.range (r l), wgt g l ≤ ∑ l, if On (rng g l) p q then wgt g l else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun l _ => ?_
            by_cases h : r k i ∈ Set.range (r l)
            · rw [ite_eq_left h, ite_eq_left (on l h)]
            · rw [ite_eq_right h]; exact Nat.zero_le _
          have : ∑ l with r k i ∈ Set.range (r l), wgt g l ≤ a (r k i) + b (r k i) := by omega
          exact_mod_cast this
        · rw [Finset.sum_eq_zero fun k hk => absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ on]; positivity)).1
    have c0 : (0 : ℝ) ≤ ((Finset.univ.filter fun v => OfType T v 1 1 ∧ ex G T v ≠ 1).card : ℝ) := Nat.cast_nonneg _
    have w5 : (5 : ℝ) ≤ ∑ k, (wgt g k : ℝ) := by exact_mod_cast wgt_sum g
    have X' : capX G T ≤ 247680 := by
      unfold capX; rw [k2, b4, c6, R0, p16]
      have g1 : (numExtra G T : ℝ) ≤ 13 := by exact_mod_cast (by omega : numExtra G T ≤ 13)
      have g2 : (3 : ℝ) ≤ numEnds G T := by exact_mod_cast (by omega : 3 ≤ numEnds G T)
      push_cast; linarith
    linarith

/-- **The theorem of 046c.** -/
theorem the_theorem : TheTheorem := fun _ _ _ hx hT hF unc hp h14 =>
  ⟨twenty_nine hx hT hF unc hp h14, thirty hx hT hF unc hp h14⟩

/-- **Ray-critical systems.** -/
theorem the_theorem_critical : TheTheoremCritical := fun x G T hx hT hF unc hc =>
  the_theorem x G T hx hT hF unc fun _ hv => ReflectedRepairs.private_pos unc hc (ReflectedRepairs.mem_priv.1 hv)

end SixCycles
