import IntegralTurns.Main
import HalfTurn.Counts

/-! # Counting integral turns of a finite list of rays over `ℤ[√2]` by the kernel -/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings DyadicAngles

namespace IntegralTurns.Examples

theorem mem_turns {V : Type} [Fintype V] {x : V → E} {O : ValuationSubring ℝ} {q : V × Sym2 (Frame (orthGraph x))} :
    q ∈ integralTurns x O ↔ ∃ F G, F ≠ G ∧ q.2 = s(F, G) ∧ Integral x O q.1 F G := by
  simp only [integralTurns, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### Valuations in `ℤ[√2]` at a place over 2 -/

/-- The exponent of `√2` in `a + b √2`: if `a` is odd it is 0; otherwise divide by `√2`.  `f` limits the number of steps. -/
def expo : ℕ → ℤ × ℤ → Option ℕ
  | 0, _ => none
  | f + 1, z => if z.1 % 2 = 1 then some 0 else (expo f (z.2, z.1 / 2)).map (· + 1)

variable {O : ValuationSubring ℝ}

theorem root_small (hO : OverTwo O) : O.valuation √2 < 1 := by
  have h : O.valuation (√2 ^ 2) < 1 := by
    rw [Real.sq_sqrt (by norm_num)]; exact (ValuationSubring.mem_nonunits_iff O).1 hO
  rw [map_pow] at h
  by_contra hn
  exact absurd h (not_lt.2 (one_le_pow₀ (not_lt.1 hn)))

theorem val_expo (hO : OverTwo O) : ∀ (f : ℕ) (z : ℤ × ℤ) (e : ℕ), expo f z = some e → O.valuation (HalfTurn.toR z) = O.valuation √2 ^ e := by
  intro f
  induction f with
  | zero => intro z e h; simp [expo] at h
  | succ f ih =>
    intro z e h
    rw [expo] at h
    split_ifs at h with h1
    · obtain rfl : 0 = e := by simpa using h
      have a : O.valuation (z.1 : ℝ) = 1 := by
        have h2 : (z.1 : ℝ) ∉ O.nonunits := odd_unit hO (by omega)
        rw [ValuationSubring.mem_nonunits_iff] at h2
        exact le_antisymm ((O.valuation_le_one_iff _).2 (intCast_mem O z.1)) (not_lt.1 h2)
      have b : O.valuation ((z.2 : ℝ) * √2) < 1 := by
        rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le (root_small hO) ((O.valuation_le_one_iff _).2 (intCast_mem O z.2))
      rw [pow_zero, HalfTurn.toR, ← a]
      exact Valuation.map_add_eq_of_lt_left _ (by rw [a]; exact b)
    · obtain ⟨d, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      have h3 : (z.1 : ℝ) = 2 * ((z.1 / 2 : ℤ) : ℝ) := by
        have : z.1 = 2 * (z.1 / 2) := by omega
        exact_mod_cast this
      have h4 : HalfTurn.toR z = √2 * HalfTurn.toR (z.2, z.1 / 2) := by
        have : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        unfold HalfTurn.toR
        simp only
        linear_combination h3 - ((z.1 / 2 : ℤ) : ℝ) * this
      rw [h4, map_mul, ih _ _ h2, pow_succ']

/-- Is the squared cosine integral?  `none` if the limit of steps is reached. -/
def tst (d a b : ℤ × ℤ) : Option Bool :=
  if d = (0, 0) then some true else
    match expo 12 d, expo 12 a, expo 12 b with
    | some k, some i, some j => some (decide (i + j ≤ 2 * k))
    | _, _, _ => none

theorem tst_ok (hO : OverTwo O) {u v : HalfTurn.Vec} {r : Bool} (h : tst (HalfTurn.dot2 u v) (HalfTurn.dot2 u u) (HalfTurn.dot2 v v) = some r) :
    sqCos (HalfTurn.toE u) (HalfTurn.toE v) ∈ O ↔ r = true := by
  have e : sqCos (HalfTurn.toE u) (HalfTurn.toE v) =
      HalfTurn.toR (HalfTurn.dot2 u v) ^ 2 / (HalfTurn.toR (HalfTurn.dot2 u u) * HalfTurn.toR (HalfTurn.dot2 v v)) := by
    rw [sqCos, HalfTurn.inner_toE, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, HalfTurn.inner_toE, HalfTurn.inner_toE]
  unfold tst at h
  split_ifs at h with h0
  · obtain rfl : true = r := by simpa using h
    rw [e, h0, HalfTurn.toR_zero.2 rfl]
    simp [O.zero_mem]
  · split at h
    · rename_i k i j hk hi hj
      obtain rfl : decide (i + j ≤ 2 * k) = r := by simpa using h
      have r0 : 0 < O.valuation √2 := zero_lt_iff.2 (by rw [Ne, map_eq_zero]; positivity)
      rw [e, mem_iff, map_div₀, map_pow, map_mul, val_expo hO _ _ _ hk, val_expo hO _ _ _ hi, val_expo hO _ _ _ hj, ← pow_mul, ← pow_add,
        div_le_one₀ (pow_pos r0 _), pow_le_pow_iff_right_of_lt_one₀ r0 (root_small hO), decide_eq_true_eq, mul_comm]
    · exact absurd h (by simp)

/-! ### Frames by their least rays -/

section
variable {n : ℕ} {x : Fin n → E} (p t : Fin n → Fin n → Bool)

/-- `a` is the least ray other than `v` in the frame of the right angle `v`, `a`. -/
def rep (v a : Fin n) : Bool := p v a && decide (∀ b, b < a → ¬(p v b = true ∧ p a b = true))

/-- `δ_v`, by the tables. -/
def dcount (v : Fin n) : ℕ := (Finset.univ.filter fun a => rep p v a = true ∧ ∃ b, b < a ∧ rep p v b = true ∧ t b a = true).card

/-- The integral turns at `v`, by the tables. -/
def icount (v : Fin n) : ℕ := ∑ a, if rep p v a = true then (Finset.univ.filter fun b => b < a ∧ rep p v b = true ∧ t b a = true).card else 0

/-- The frames at `v`, by the tables. -/
def fcount (v : Fin n) : ℕ := (Finset.univ.filter fun a => rep p v a = true).card

/-- The right angles at `v` in no base, by the tables. -/
def ecount (v : Fin n) : ℕ := (Finset.univ.filter fun a => p v a = true ∧ ∀ b, ¬(p v b = true ∧ p a b = true)).card

variable {p t}
variable (hx : IsRays x) (hp : ∀ a b, p a b = true ↔ (orthGraph x).Adj a b)
include hx hp

/-- The least ray of a frame other than `v`. -/
theorem exists_lo : ∃ lo : Fin n → Frame (orthGraph x) → Fin n, (∀ v F, v ∈ F → lo v F ∈ F ∧ lo v F ≠ v ∧ rep p v (lo v F) = true) ∧
    (∀ v F G, v ∈ F → v ∈ G → lo v F = lo v G → F = G) ∧ ∀ v a, rep p v a = true → ∃ F, v ∈ F ∧ lo v F = a := by
  classical
  have h : ∀ v (F : Frame (orthGraph x)), ∃ a, a ∈ F ∧ a ≠ v ∧ ∀ b ∈ F, b ≠ v → a ≤ b := fun v F => by
    obtain ⟨u, hu, huv⟩ := F.exists_ne v
    have hne : (F.1.erase v).Nonempty := ⟨u, Finset.mem_erase.2 ⟨huv, hu⟩⟩
    have hm := Finset.min'_mem _ hne
    exact ⟨_, (Finset.mem_erase.1 hm).2, (Finset.mem_erase.1 hm).1, fun b hb hbv => Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hbv, hb⟩)⟩
  choose lo l1 l2 l3 using h
  refine ⟨lo, fun v F hv => ⟨l1 v F, l2 v F, ?_⟩, fun v F G hF hG e => ?_, fun v a h => ?_⟩
  · rw [rep, Bool.and_eq_true, decide_eq_true_eq]
    have hadj := F.adj hv (l1 v F) (l2 v F).symm
    refine ⟨(hp _ _).2 hadj, fun b hb ⟨k1, k2⟩ => ?_⟩
    obtain ⟨B, b1, b2, b3⟩ := frame_of_triangle hadj ((hp _ _).1 k1) ((hp _ _).1 k2)
    have := frame_unique hx (l2 v F).symm hv (l1 v F) b1 b2
    subst this
    exact absurd (l3 v F b b3 ((hp _ _).1 k1).ne') (not_le.2 hb)
  · exact frame_unique hx (l2 v F).symm hF (l1 v F) hG (e ▸ l1 v G)
  · rw [rep, Bool.and_eq_true, decide_eq_true_eq] at h
    have hadj := (hp _ _).1 h.1
    obtain ⟨F, h1, h2⟩ := exists_frame hadj
    refine ⟨F, h1, le_antisymm (l3 v F a h2 hadj.ne') (not_lt.1 fun k => h.2 _ k ⟨?_, ?_⟩)⟩
    · exact (hp _ _).2 (F.adj h1 (l1 v F) (l2 v F).symm)
    · exact (hp _ _).2 (F.adj h2 (l1 v F) k.ne')

variable (ht : ∀ a b, sqCos (x a) (x b) ∈ O ↔ t a b = true)

omit hx hp in
theorem mem_fr {v : Fin n} {F : Frame (orthGraph x)} : F ∈ framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v ↔ v ∈ F :=
  mem_framesAt (mem := fun v (F : Frame (orthGraph x)) => v ∈ F)

omit ht in
theorem frames_table (v : Fin n) : (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v).card = fcount p v := by
  classical
  obtain ⟨lo, l1, l2, l3⟩ := exists_lo hx hp
  refine Finset.card_bij (fun F _ => lo v F) (fun F hF => ?_) (fun F hF G hG e => l2 v F G (mem_fr.1 hF) (mem_fr.1 hG) e) fun a ha => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (l1 v F (mem_fr.1 hF)).2.2⟩
  · obtain ⟨F, h1, h2⟩ := l3 v a (Finset.mem_filter.1 ha).2
    exact ⟨F, mem_fr.2 h1, h2⟩

include ht in
/-- **`δ_v` by the tables.** -/
theorem del_table (v : Fin n) : del x O v = dcount p t v := by
  classical
  obtain ⟨lo, l1, l2, l3⟩ := exists_lo hx hp
  obtain ⟨L⟩ := exists_axes hx
  have hI := (realSystem hx L).agrees O
  rw [← integral_eq hx L] at hI
  have he := (realSystem hx L).rel_equiv (O := O)
  have tr : ∀ v F G, v ∈ F → v ∈ G → (Integral x O v F G ↔ t (lo v F) (lo v G) = true) := fun v F G hF hG => by
    rw [integral_iff_one hx hF hG (l1 v F hF).1 (l1 v F hF).2.1 (l1 v G hG).1 (l1 v G hG).2.1, ht]
  -- keep in every class the frame with the least least ray
  let K : Fin n → Frame (orthGraph x) → Prop := fun v F => v ∈ F ∧ ∀ G, Integral x O v F G → lo v F ≤ lo v G
  have sy : ∀ {v F G}, Integral x O v F G → Integral x O v G F := fun {v F G} h => (hI v G F h.2.1 h.1).2 (he.symm ((hI v F G h.1 h.2.1).1 h))
  have ts : ∀ {v F G H}, Integral x O v F G → Integral x O v G H → Integral x O v F H := fun {v F G H} h k =>
    (hI v F H h.1 k.2.1).2 (he.trans ((hI v F G h.1 h.2.1).1 h) ((hI v G H k.1 k.2.1).1 k))
  have hK : Selection (realSystem hx L).mem (Integral x O) K := by
    refine ⟨fun v F h => h.1, fun v F hF => ?_, fun v F G h h' i => l2 v F G h.1 h'.1 (le_antisymm (h.2 G i) (h'.2 F (sy i)))⟩
    have hne : (Finset.univ.filter fun G => Integral x O v F G).Nonempty := ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hI v F F hF hF).2 (he.refl F)⟩⟩
    obtain ⟨G, hG, hm⟩ := Finset.exists_min_image _ (lo v) hne
    have hG := (Finset.mem_filter.1 hG).2
    exact ⟨G, ⟨hG.2.1, fun H hH => hm H (Finset.mem_filter.2 ⟨Finset.mem_univ _, ts hG hH⟩)⟩, hG⟩
  have h1 := (delta_eq he hI hK v).1
  refine h1.trans ?_
  refine Finset.card_bij (fun F _ => lo v F) (fun F hF => ?_) (fun F hF G hG e => ?_) fun a ha => ?_
  · obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hF
    have a : v ∈ F := mem_fr.1 a
    have b : ¬K v F := fun k => b (mem_framesAt.2 k)
    obtain ⟨G, hG, hl⟩ : ∃ G, Integral x O v F G ∧ lo v G < lo v F := by
      by_contra hn; push Not at hn; exact b ⟨a, hn⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (l1 v F a).2.2, lo v G, hl, (l1 v G hG.2.1).2.2, (tr v G F hG.2.1 a).1 (sy hG)⟩
  · exact l2 v F G (mem_fr.1 (Finset.mem_sdiff.1 hF).1) (mem_fr.1 (Finset.mem_sdiff.1 hG).1) e
  · obtain ⟨-, h2, b, h3, h4, h5⟩ := Finset.mem_filter.1 ha
    obtain ⟨F, hF, rfl⟩ := l3 v a h2
    obtain ⟨G, hG, rfl⟩ := l3 v b h4
    refine ⟨F, Finset.mem_sdiff.2 ⟨mem_framesAt.2 hF, fun k => ?_⟩, rfl⟩
    have k : K v F := mem_framesAt.1 k
    exact absurd (k.2 G (sy ((tr v G F hG hF).2 h5))) (not_le.2 h3)

omit hx hp in
/-- The triples that `icount` counts. -/
theorem triples_card : (Finset.univ.filter fun q : Fin n × Fin n × Fin n => q.2.2 < q.2.1 ∧ rep p q.1 q.2.1 = true ∧ rep p q.1 q.2.2 = true ∧
    t q.2.2 q.2.1 = true).card = ∑ v, icount p t v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : rep p v a = true
  · simp only [h, true_and, ite_true, Finset.card_filter]
  · simp [h]

include ht in
/-- One integral turn, with its two frames in order, is one triple. -/
theorem turn_triple {lo : Fin n → Frame (orthGraph x) → Fin n} (l1 : ∀ v F, v ∈ F → lo v F ∈ F ∧ lo v F ≠ v ∧ rep p v (lo v F) = true)
    (v : Fin n) (F G : Frame (orthGraph x)) (hF : v ∈ F) (hG : v ∈ G) : Integral x O v F G ↔ t (lo v F) (lo v G) = true := by
  rw [integral_iff_one hx hF hG (l1 v F hF).1 (l1 v F hF).2.1 (l1 v G hG).1 (l1 v G hG).2.1, ht]

omit hx hp in
theorem integral_symm {v : Fin n} {F G : Frame (orthGraph x)} (h : Integral x O v F G) : Integral x O v G F :=
  ⟨h.2.1, h.1, fun a ha hav b hb hbv => by
    have := h.2.2 b hb hbv a ha hav
    rwa [sqCos, real_inner_comm, mul_comm] at this⟩

include ht in
/-- **The number of integral turns by the tables.** -/
theorem turns_table : (integralTurns x O).card = ∑ v, icount p t v := by
  classical
  obtain ⟨lo, l1, l2, l3⟩ := exists_lo hx hp
  have tr := turn_triple hx hp ht l1
  rw [← triples_card]
  symm
  rcases isEmpty_or_nonempty (Frame (orthGraph x)) with hem | hem
  · have a : ∀ v a, ¬rep p v a = true := fun v a h => by obtain ⟨F, -⟩ := l3 v a h; exact hem.elim F
    have b : ∀ q, q ∉ integralTurns x O := fun q hq => by
      obtain ⟨F, -⟩ := mem_turns.1 hq; exact hem.elim F
    rw [Finset.eq_empty_of_forall_notMem b, Finset.card_empty, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun q hq => a _ _ (Finset.mem_filter.1 hq).2.2.1
  choose! fr f1 f2 using l3
  refine Finset.card_bij (fun q _ => (q.1, s(fr q.1 q.2.2, fr q.1 q.2.1))) ?_ ?_ ?_
  · rintro ⟨v, a, b⟩ hq
    obtain ⟨-, h2, h1, h3, h4⟩ := Finset.mem_filter.1 hq
    refine mem_turns.2 ⟨fr v b, fr v a, fun k => ?_, rfl, ?_⟩
    · have := congrArg (lo v) k
      rw [f2 v b h3, f2 v a h1] at this; exact h2.ne this
    · refine (tr v _ _ (f1 v b h3) (f1 v a h1)).2 ?_
      rw [f2 v b h3, f2 v a h1]; exact h4
  · rintro ⟨v, a, b⟩ hq ⟨v', a', b'⟩ hq' h
    obtain ⟨-, h2, h1, h3, h4⟩ := Finset.mem_filter.1 hq
    obtain ⟨-, k2, k1, k3, k4⟩ := Finset.mem_filter.1 hq'
    obtain rfl : v = v' := congrArg Prod.fst h
    have h : s(fr v b, fr v a) = s(fr v b', fr v a') := congrArg Prod.snd h
    have z : ∀ c d, rep p v c = true → rep p v d = true → fr v c = fr v d → c = d := fun c d hc hd k => by
      rw [← f2 v c hc, ← f2 v d hd, k]
    rcases Sym2.eq_iff.1 h with ⟨m1, m2⟩ | ⟨m1, m2⟩
    · have u1 : b = b' := z _ _ h3 k3 m1
      have u2 : a = a' := z _ _ h1 k1 m2
      rw [u1, u2]
    · have u1 : b = a' := z _ _ h3 k1 m1
      have u2 : a = b' := z _ _ h1 k3 m2
      subst u1; subst u2
      exact absurd h2 (not_lt.2 (le_of_lt k2))
  · rintro ⟨v, q⟩ hq
    obtain ⟨F, G, hne, h1, h2⟩ := mem_turns.1 hq
    obtain rfl : q = s(F, G) := h1
    have key : ∀ F G, Integral x O v F G → lo v F < lo v G → ∃ a, ∃ _ : a ∈ (Finset.univ.filter fun q : Fin n × Fin n × Fin n =>
        q.2.2 < q.2.1 ∧ rep p q.1 q.2.1 = true ∧ rep p q.1 q.2.2 = true ∧ t q.2.2 q.2.1 = true),
        (a.1, s(fr a.1 a.2.2, fr a.1 a.2.1)) = (v, s(F, G)) := by
      intro F G h hl
      have r1 := (l1 v F h.1).2.2
      have r2 := (l1 v G h.2.1).2.2
      refine ⟨(v, lo v G, lo v F), Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, r2, r1, (tr v F G h.1 h.2.1).1 h⟩, ?_⟩
      have a1 : fr v (lo v F) = F := l2 v _ _ (f1 v _ r1) h.1 (f2 v _ r1)
      have a2 : fr v (lo v G) = G := l2 v _ _ (f1 v _ r2) h.2.1 (f2 v _ r2)
      simp only [a1, a2]
    rcases lt_or_gt_of_ne (fun k => hne (l2 v F G h2.1 h2.2.1 k)) with hl | hl
    · exact key F G h2 hl
    · rw [Sym2.eq_swap]; exact key G F (integral_symm h2) hl

omit ht in
/-- **T and E by the tables**: `2 E` and `3 T + 2 E`. -/
theorem numbers_table : 2 * numExtra x = ∑ v, ecount p v ∧ 3 * numBases x + 2 * numExtra x = ∑ v, fcount p v := by
  classical
  constructor
  · have h := sum_degrees_eq_twice_card_edges (ThreeLoose.extraGraph (orthGraph x))
    unfold numExtra ThreeLoose.numExtra
    have : (ThreeLoose.extraGraph (orthGraph x)).edgeFinset.card = (@edgeFinset _ (ThreeLoose.extraGraph (orthGraph x)) (fintypeEdgeSet _)).card := by congr!
    refine Eq.trans (by congr!) (h.symm.trans (Finset.sum_congr rfl fun v _ => ?_))
    rw [← card_neighborFinset_eq_degree]
    unfold ecount
    congr 1
    ext a
    rw [mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hp]
    exact ⟨fun k => ⟨k.1, fun b hb => k.2 ⟨b, hb.1, hb.2⟩⟩, fun k => ⟨k.1, fun ⟨b, hb⟩ => k.2 b hb⟩⟩
  · rw [← frames_count.2]
    exact Finset.sum_congr rfl fun v _ => frames_table hx hp v
end

end IntegralTurns.Examples
