import BlockedCandidates.Lab
import SinksCandidates.Main

/-!
# From the sums over the rays to the sums of the check

`centre_zero`: a centre without centre mates has an extra neighbour (as `ReflectedRepairs.centre_pos` for one mate).  `excluded`: a pattern that the check excludes does not occur.
-/

open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open SharedOnce (numEnds)
open ReflectedRepairs (ex cm priv OfType cen pOne surplus uu vv uplus RayCritical of_type ex_eq)
open ElevenThrough28 (deg)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

theorem centre_zero (hG : GraphUncolourable G T) (hc : RayCritical G T) {a : V} (ty : OfType T a 0 0) : 1 ≤ ex G T a := by
  by_contra h0
  have e0 : ext G T a = ∅ := Finset.card_eq_zero.1 (show (ext G T a).card = 0 by have := ex_eq (G := G) (T := T) a; omega)
  obtain ⟨s, t, hst, h, e1, e2⟩ := of_type ty
  obtain ⟨sT, as⟩ := mem_through.1 (show s ∈ through T a by rw [h]; simp)
  obtain ⟨tT, at'⟩ := mem_through.1 (show t ∈ through T a by rw [h]; simp)
  have pr : ∀ r ∈ through T a, ∀ u ∈ r, u ≠ a → ∀ q ∈ T, u ∈ q → a ∈ q := fun r hr u hu hua q hq hq' => by
    have e : mt T r a = ∅ := by
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts [Finset.card_eq_zero.1 e1, Finset.card_eq_zero.1 e2]
    by_contra n
    have : u ∈ mt T r a := mem_mt.2 ⟨hua, hu, ⟨q, hq, r, (mem_through.1 hr).1, fun e => n (e ▸ (mem_through.1 hr).2), hq', hu⟩⟩
    rw [e] at this; simp at this
  obtain ⟨c, c1, c2⟩ := hc a ⟨s, sT, as⟩
  let M : V → Prop := fun b => ∃ r ∈ through T a, b ∈ r
  have na : ∀ b, b ∈ c → ¬M b → Covered T b → ¬G.Adj a b := fun b bc bm cb hab => by
    have : b ∈ ext G T a := mem_ext.2 ⟨⟨hab, fun r hr hv hb => bm ⟨r, mem_through.2 ⟨hr, hv⟩, hb⟩⟩, ⟨s, sT, as⟩, cb⟩
    rw [e0] at this; simp at this
  have ma : M a := ⟨s, mem_through.2 ⟨sT, as⟩, as⟩
  obtain ⟨r, hr, hm⟩ := hG {b | b = a ∨ (b ∈ c ∧ ¬M b ∧ Covered T b)} (by
    rintro b (rfl | ⟨a1, a2, a3⟩) b' (rfl | ⟨b1, b2, b3⟩)
    · exact G.irrefl
    · exact na _ b1 b2 b3
    · exact fun h => na _ a1 a2 a3 h.symm
    · exact c1 _ a1 _ b1 (fun e => a2 (e ▸ ma)) (fun e => b2 (e ▸ ma)))
  by_cases ar : a ∈ r
  · exact hm a ar (Or.inl rfl)
  · obtain ⟨b, br, bc⟩ := c2 r hr ar
    exact hm b br (Or.inr ⟨bc, fun ⟨q, hq, bq⟩ => ar (pr q hq b bq (fun e => ar (e ▸ br)) r hr br), r, hr, br⟩)

/-- Every centre with at most one centre mate has an extra neighbour. -/
theorem active_le (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) (hc : RayCritical G T) {v : V} {a b : ℕ} (ty : OfType T v a b) (hab : b ≤ a)
    (h1 : a + b ≤ 1) : 1 ≤ ex G T v := by
  have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [centre_zero hG hc ty, ReflectedRepairs.centre_pos hT hG hc ty]

lemma sum_ones : ∑ t ∈ T, ones G T t = pOne G T := by
  have h := ReflectedRepairs.sum_priv (T := T) fun v => if ex G T v = 1 then (1:ℝ) else 0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have : (pOne G T : ℝ) = ((∑ t ∈ T, ones G T t : ℕ) : ℝ) := by
    unfold pOne ones; push_cast; rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  exact_mod_cast this.symm

namespace Lab

/-- The codes `a`, `b` of a centre are those of the check. -/
lemma type_eq (hL : Linear T) (hF : Flat T) (L : Lab T es B ct) {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) {c : ℕ} (hc : c ∈ es) :
    a (ct c) = ca es c ∧ b (ct c) = cb es c := by
  have h := hab _ (L.shared_ct hc)
  have h' := L.type hL hF hc
  have le : cb es c ≤ ca es c := by unfold ca cb; omega
  have e1 := (SinksCandidates.most_eq h.1 h.2).symm.trans (SinksCandidates.most_eq h' le)
  have e2 := (ReflectedRepairs.Z_eq h.1).symm.trans (ReflectedRepairs.Z_eq h')
  omega

lemma codes_eq (hL : Linear T) (hF : Flat T) (L : Lab T es B ct) : BlockedCandidates.codes T = codesOf es := by
  obtain ⟨a, b, hab⟩ := types hF
  have key : ∀ i j : ℕ, j ≤ i → cen T i j = (es.filter fun c => ca es c = i ∧ cb es c = j).length := fun i j hij => by
    have h := ReflectedRepairs.cen_sum a b hab hij
    rw [L.sum_shared hL hF] at h
    have : (es.map fun c => if a (ct c) = i ∧ b (ct c) = j then (1:ℝ) else 0) = es.map fun c => if ca es c = i ∧ cb es c = j then (1:ℝ) else 0 :=
      List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2]
    rw [this] at h
    have g : ∀ l : List ℕ, (l.map fun c => if ca es c = i ∧ cb es c = j then (1:ℝ) else 0).sum = ((l.filter fun c => ca es c = i ∧ cb es c = j).length : ℝ) := fun l => by
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
        by_cases hx : ca es x = i ∧ cb es x = j <;> simp [hx, add_comm]
    rw [g] at h; exact_mod_cast h
  simp only [BlockedCandidates.codes, codesOf, List.map_cons, List.map_nil]
  rw [key 0 0 le_rfl, key 1 0 zero_le_one, key 1 1 le_rfl, key 2 0 (by norm_num), key 2 1 (by norm_num), key 2 2 le_rfl]

lemma capped_eq (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hF : Flat T) (L : Lab T es B ct) : capped G T = (es.map fun c => if ca es c = 2 then min (ex G T (ct c)) 2 else 0).sum := by
  unfold capped
  have e : (Finset.univ.filter fun v => Shared T v ∧ ∃ t ∈ through T v, cm T t v = 2) = (Finset.univ.filter (Shared T)).filter fun v => ∃ t ∈ through T v, cm T t v = 2 := by
    rw [Finset.filter_filter]
  rw [e, Finset.sum_filter, L.sum_shared hL hF]
  refine congrArg _ (List.map_congr_left fun c hc => ?_)
  obtain ⟨n, h⟩ := L.through_ct hF hc
  obtain ⟨e1, e2⟩ := L.cm_eq hL hF hc
  have d3 : ∀ i < 11, deg es i ≤ 3 := fun i hi => by
    rw [← L.card_shared hL hF (show i < 12 by omega), ← (hT _ (L.mem i (by omega))).card_eq]; exact Finset.card_filter_le _ _
  have a1 := d3 (c / 11) (L.lt hc).1
  have a2 := d3 (c % 11) (L.lt hc).2.1
  have : (∃ t ∈ through T (ct c), cm T t (ct c) = 2) ↔ ca es c = 2 := by
    rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, e1, e2]
    unfold ca di dj; omega
  simp only [this]

/-- **A pattern that the check excludes does not occur**, except at the pairs `M`, `H` that it leaves out; the inequalities (1), (2) and (5) as they are used. -/
theorem excludedS {x : V → E} (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hcr : RayCritical G T)
    (L : Lab T es B ct) {skip : ℕ → ℕ → Bool} {P : Prm} {n E : ℕ} (h : chkS skip P n E es = true) (hn : (T.biUnion id).card = n) (hE : numExtra G T = E)
    {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v)
    (I1 : 10 ^ 7 + 129284 * surplus G T + ((List.range 12).map fun i => sve P es false i (ones G T (B i))).sum ≤
      155524 * ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, P.price (a v) (b v) (ex G T v))
    (I2 : 25 * 10 ^ 7 + 63500 * surplus G T + 17 * ((List.range 12).map fun i => sve P es true i (ones G T (B i))).sum + 8 * P.reb * capped G T ≤
      25 * 145450 * ∑ v ∈ priv T, ex G T v + 17 * ∑ v with Shared T v, P.price (a v) (b v) (ex G T v) +
        8 * ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) + 25 * 46429 * (OddCycles.oddRings T).card)
    (I5 : P.five = true → surplus G T = 0 → (∃ t ∈ T, pOne G T = 3 ∧ ones G T t = 3) →
      10 ^ 7 + 155524 * 6 ≤ ∑ v with Shared T v, max (P.price (a v) (b v) (ex G T v))
        (if ex G T v = 0 then 0 else P.price (a v) (b v) (ex G T v - 1) + 155524 + if a v = 2 then 0 else 60000) + 155524 * ∑ v ∈ priv T, ex G T v + 490000) :
    skip (∑ v with Shared T v, ex G T v) (surplus G T) = true := by
  have hL := linear_of_embedding hx hT
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (ReflectedRepairs.mem_priv.1 hv)
  have hw : numShared T = es.length := by
    have := L.sum_shared hL hF fun _ => (1:ℕ)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this
    unfold numShared; rw [this]; simp
  have hp : (priv T).card = n - es.length := by omega
  have eM : ∑ v with Shared T v, ex G T v = (es.map fun c => ex G T (ct c)).sum := L.sum_shared hL hF _
  have sE : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v = 2 * E := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); rw [hE] at this; exact_mod_cast this
  have sP : pOne G T + ∑ v ∈ priv T, ex G T v = 2 * (priv T).card + surplus G T := by
    unfold pOne surplus
    rw [Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hpos v hv
    split_ifs <;> omega
  have sH : (priv T).card + surplus G T ≤ ∑ v ∈ priv T, ex G T v := by
    unfold surplus
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => by have := hpos v hv; omega
  have p1 : pOne G T ≤ (priv T).card := Finset.card_filter_le _ _
  have pr : ∑ v with Shared T v, P.price (a v) (b v) (ex G T v) = (es.map fun c => P.price (ca es c) (cb es c) (ex G T (ct c))).sum := by
    rw [L.sum_shared hL hF]
    exact congrArg _ (List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2])
  have cd : ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) = 446582 * (es.map fun c => ex G T (ct c)).sum + 122963 * (es.map fun c => ca es c + cb es c).sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, eM, L.sum_shared hL hF fun v => a v + b v]
    congr 3
    exact List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2]
  have ro := L.rings_le hx hT hF
  rw [eM]
  refine chkS_sound h (fun c => ex G T (ct c)) (fun i => ones G T (B i)) (H := surplus G T) (d := ∑ v ∈ priv T, ex G T v) (p1 := pOne G T)
    (fun c hc => ?_) (by rw [eM] at sE; exact sE) (by omega) (by omega) (by omega)
    (fun i hi => L.ones_le hT hL hF (List.mem_range.1 hi)) (by rw [← sum_ones, L.sum_bases]) (by rw [← pr]; exact I1) ?_ fun f h0 h3 ⟨i, hi, hK⟩ => ?_
  · unfold lo; split_ifs with g
    · exact active_le hT unc hcr (L.type hL hF hc) (by unfold ca cb; omega) g
    · exact Nat.zero_le _
  · rw [cd, pr, L.capped_eq hT hL hF] at I2
    refine I2.trans ?_
    gcongr
  · refine (I5 f h0 ⟨B i, L.mem i (List.mem_range.1 hi), h3, hK⟩).trans (le_of_eq ?_)
    rw [L.sum_shared hL hF]
    congr 3
    exact List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2]; rfl

/-- The plain inequalities: (2) of 046 and (2) of 046b. -/
theorem excluded_plain {x : V → E} (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hcr : RayCritical G T)
    (L : Lab T es B ct) {n E : ℕ} (h : chk plain n E es = true) (hn : (T.biUnion id).card = n) (hE : numExtra G T = E) : False := by
  obtain ⟨a, b, hab⟩ := types hF
  have hL := linear_of_embedding hx hT
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (ReflectedRepairs.mem_priv.1 hv)
  have h1 := ReflectedRepairs.local_theorem x G T (pos_of hx) hT hL hF unc a b hab
  have h2 := joint_rings hx hT hF unc a b hab
  have up : ∀ v ∈ Finset.univ.filter (Shared T), uplus (a v) (b v) (ex G T v) = uu (a v) (b v) (ex G T v) := fun v hv => by
    have g := hab v (Finset.mem_filter.1 hv).2
    unfold uplus
    rw [if_neg, add_zero]
    rintro ⟨e1, e2, e3⟩
    have := active_le hT unc hcr g.1 g.2 (by omega)
    omega
  have sv : ∀ c, ((List.range 12).map fun i => sve plain es c i (ones G T (B i))).sum = 71000 * pOne G T := fun c => by
    rw [← sum_ones, L.sum_bases, ← List.sum_map_mul_left]; rfl
  have sE : ∑ v ∈ priv T, ex G T v + numEnds G T = 2 * numExtra G T := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); rw [← SinksCandidates.ends_sum] at this; exact_mod_cast this
  have vs : ∑ v ∈ priv T, vv (ex G T v) + 129284 * surplus G T = 155524 * ∑ v ∈ priv T, ex G T v := by
    unfold surplus; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold vv; omega
  rw [Finset.sum_congr rfl up] at h1
  rw [Finset.sum_congr rfl fun v hv => by rw [up v hv], Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h1' : 10 ^ 7 + 71000 * pOne G T ≤ ∑ v ∈ priv T, vv (ex G T v) + ∑ v with Shared T v, uu (a v) (b v) (ex G T v) := h1
  have h2' : 25 * 10 ^ 7 + 25 * 145450 * numEnds G T + 25 * 2540 * surplus G T + 25 * 48280 * pOne G T ≤ 25 * 145450 * (2 * numExtra G T) +
      (17 * ∑ v with Shared T v, uu (a v) (b v) (ex G T v) + 8 * ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v))) +
      25 * 46429 * (OddCycles.oddRings T).card := h2
  clear h1 h2
  refine absurd (L.excludedS hx hT hF unc hcr h hn hE hab ?_ ?_ (fun f => absurd f (by decide))) Bool.false_ne_true
  · rw [sv]; change _ ≤ _ + ∑ v with Shared T v, uu (a v) (b v) (ex G T v); omega
  · rw [sv]; change _ + 8 * 0 * _ ≤ _ + 17 * ∑ v with Shared T v, uu (a v) (b v) (ex G T v) + _ + _; omega

end Lab

end BlockedCandidates
