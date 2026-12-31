import ThirtyContacts.Count
import ThirtyContacts.Exact

/-!
# 056bp21: at most thirty contacts between nine bases

READ THIS.  `atMostThirty`: at most 30 contacts, and 30 only for disjoint bases, from four named computer results: `ContactBound 9 30` (057i), `SevenEight`, `ManyRepeats` (section 3), `OneRepeat`
(section 4).   `nine_of_rays`: for real rays the condition on common neighbours in `Nine` is automatic.
-/

open scoped InnerProductSpace
open TriangleRules Finset

namespace ThirtyContacts

section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {b : Fin 9 → Finset V} {x : V → E}

/-- For real rays, nine different triangles that cover everything and are all the triangles are `Nine`. -/
theorem nine_of_rays (n0 : ∀ v, x v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (card : ∀ k, (b k).card = 3) (base : ∀ k, ∀ v ∈ b k, ∀ w ∈ b k, v ≠ w → ⟪x v, x w⟫_ℝ = 0)
    (inj : Function.Injective b) (cover : ∀ v, ∃ k, v ∈ b k) (all : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → ∃ k, b k = {u, v, w}) :
    Nine (orthGraph x) b where
  card := card
  base := fun k v hv w hw vw => ⟨vw, base k v hv w hw vw⟩
  inj := inj
  cover := cover
  all := fun u v w a c d => all u v w a.1 c.1 d.1 a.2 c.2 d.2
  square := fun u v w z uv uw vw uz vz => by
    by_contra wz
    have sw : ∀ {i j}, (orthGraph x).Adj i j → ⟪x j, x i⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h.2
    obtain ⟨r, e⟩ := parallel (indep n0 ln uv) (n0 z) (sw uw) (sw vw) (sw uz) (sw vz)
    exact ln z w (Ne.symm wz) r e

/-- The rays of the nine bases in some order. -/
theorem order (N : Nine (orthGraph x) b) : ∃ t : Fin 9 → Fin 3 → V, (∀ k, Function.Injective (t k)) ∧ ∀ k, univ.image (t k) = b k := by
  refine ⟨fun k i => (((b k).equivFinOfCardEq (N.card k)).symm i).1, fun k i j e => ((b k).equivFinOfCardEq (N.card k)).symm.injective (Subtype.ext e), fun k => ?_⟩
  ext v; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, e⟩ => e ▸ Subtype.prop _, fun h => ⟨(b k).equivFinOfCardEq (N.card k) ⟨v, h⟩, by rw [Equiv.symm_apply_apply]⟩⟩

/-- Unit vectors on the same rays. -/
theorem rays_of (n0 : ∀ v, x v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (N : Nine (orthGraph x) b) {t : Fin 9 → Fin 3 → V} (ti : ∀ k, Function.Injective (t k)) (tb : ∀ k, univ.image (t k) = b k) :
    Rays (orthGraph x) t fun v => ‖x v‖⁻¹ • x v where
  unit := fun v => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (n0 v))]
  lines := fun v w vw r e => ln v w vw (‖x w‖ * (r * ‖x v‖⁻¹)) (by
    have := congrArg (fun z => ‖x w‖ • z) e
    simpa only [smul_inv_smul₀ (norm_ne_zero_iff.2 (n0 w)), smul_smul] using this)
  right := fun v w a => by rw [real_inner_smul_left, real_inner_smul_right, a.2, mul_zero, mul_zero]
  base := fun k i j ij => N.base k _ (tb k ▸ mem_image_of_mem _ (mem_univ i)) _ (tb k ▸ mem_image_of_mem _ (mem_univ j)) ((ti k).ne ij)

/-- On 27 rays the bases are disjoint. -/
theorem disjoint_of_card {G : SimpleGraph V} (N : Nine G b) (h : Fintype.card V = 27) {k l : Fin 9} (kl : k ≠ l) : Disjoint (b k) (b l) := by
  have e := sum_excess N
  have z : ∑ v, (mult b v - 1) = 0 := by omega
  refine disjoint_left.2 fun v h1 h2 => ?_
  have := (sum_eq_zero_iff.1 z) v (mem_univ v)
  have two : 2 ≤ mult b v := le_trans (card_pair kl).ge (card_le_card fun j hj => by
    rw [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_filter.2 ⟨mem_univ _, h1⟩
    · exact mem_filter.2 ⟨mem_univ _, h2⟩)
  omega

/-- **Disjoint bases**: at most as many contacts as pairs of bases in contact, so 057i applies. -/
theorem contacts_disjoint (H9 : TwoMoreLines.ContactBound 9 30) (n0 : ∀ v, x v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (N : Nine (orthGraph x) b)
    (dis : ∀ k l, k ≠ l → Disjoint (b k) (b l)) : numContacts (orthGraph x) b ≤ 30 := by
  obtain ⟨t, ti, tb⟩ := order N
  have mem : ∀ k i, t k i ∈ b k := fun k i => tb k ▸ mem_image_of_mem _ (mem_univ i)
  have diff : ∀ {k l}, k ≠ l → ∀ i j, t k i ≠ t l j := fun kl i j e => disjoint_left.1 (dis _ _ kl) (mem _ i) (e ▸ mem _ j)
  have D : TwoMoreLines.DisjointBases fun k i => x (t k i) := by
    refine ⟨fun k i => n0 _, fun k i j ij => (N.base k _ (mem k i) _ (mem k j) ((ti k).ne ij)).2, fun k l kl i j => ln _ _ (diff kl i j), fun k l m kl km lm i j n h => ?_⟩
    have nt : ¬ThreeRepeats b := fun ⟨q, hq⟩ => by
      obtain ⟨v, hv⟩ : (b q).Nonempty := card_pos.1 (by rw [N.card]; norm_num)
      have := hq v hv
      obtain ⟨p1, h1, p2, h2, ne⟩ := one_lt_card.1 (show 1 < (univ.filter fun k => v ∈ b k).card from this)
      exact disjoint_left.1 (dis _ _ ne) (mem_filter.1 h1).2 (mem_filter.1 h2).2
    exact no_external N nt (dis _ _ kl) (dis _ _ km) (mem k i) (mem l j) (mem m n) ⟨⟨diff kl i j, h.1⟩, ⟨diff km i n, h.2.1⟩, ⟨diff lm j n, h.2.2⟩⟩
  refine le_trans ?_ (H9 _ D)
  have p := pairs N; have c := count N
  have e : (touching (orthGraph x) b).card = 2 * TwoMoreLines.contacts fun k i => x (t k i) := by
    have o := ordered (fun k l => Touching (orthGraph x) b k l) (fun _ _ h => touching_symm h)
      (i := Classical.decPred _)
    have e1 : touching (orthGraph x) b = univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ Touching (orthGraph x) b p.1 p.2 := by
      ext p; simp only [touching, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨fun e => not_disjoint_self N p.1 (by have := h.1; rwa [← e] at this), h⟩, fun h => h.2⟩
    rw [e1, o]; unfold TwoMoreLines.contacts
    congr 2; ext p; simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun lt => ⟨fun ⟨_, u, hu, v, hv, a⟩ => ?_, fun ⟨i, j, h⟩ => ⟨dis _ _ lt.ne, _, mem _ i, _, mem _ j, diff lt.ne i j, h⟩⟩
    rw [← tb, mem_image] at hu hv
    obtain ⟨i, -, rfl⟩ := hu; obtain ⟨j, -, rfl⟩ := hv
    exact ⟨i, j, a.2⟩
  omega

/-- **056bp21, the bound**, from four named computer results. -/
theorem atMostThirty (H9 : TwoMoreLines.ContactBound 9 30) (S : SevenEight) (M : ManyRepeats) (O : OneRepeat) : AtMostThirty := by
  intro V _ _ x b n0 ln N
  have c27 : 30 ≤ numContacts (orthGraph x) b → Fintype.card V = 27 := fun h => by
    have nt := no_three_repeats N (by omega)
    have r := sum_excess N
    rcases Nat.lt_or_ge (Fintype.card V) 26 with k | k
    · obtain ⟨t, tb, no⟩ := M V _ b N (by omega) h nt (S V x b n0 ln N nt)
      have ti : ∀ k, Function.Injective (t k) := fun k => card_image_iff.1 (by rw [tb, N.card, card_univ, Fintype.card_fin]) |> fun h => fun i j e => h (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) e
      exact (no_rays no _ (rays_of n0 ln N ti tb)).elim
    · by_contra k'
      obtain ⟨r, h | h⟩ := O V x b n0 ln N (by omega) h
      · exact no_first n0 ln h
      · exact no_second n0 ln h
  refine ⟨?_, fun e => ⟨c27 e.ge, fun k l kl => disjoint_of_card N (c27 e.ge) kl⟩⟩
  rcases Nat.lt_or_ge (numContacts (orthGraph x) b) 30 with k | k
  · exact k.le
  · exact contacts_disjoint H9 n0 ln N fun k' l kl => disjoint_of_card N (c27 k) kl

end

end ThirtyContacts
