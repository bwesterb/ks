import ExcludedRows.Ring

/-!
# No row on a graph with a ring of five bases

`rows_out`: if the finite checks hold for the graph `es`, there is no system on it with 24 extra right angles, `H = 0` and `M = P + 4`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ExcludedRows

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates TwentyFiveExtra
open ReflectedRepairs (pOne ex cm priv OfType surplus RayCritical mem_priv)
open ElevenThrough28 (deg dec gr lv6 lv7 AdjL Codes)
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)

/-! ### Numbers -/

lemma price11 {m : ℕ} (h : 2 ≤ m) : price 1 1 m = 155524 * m + 311048 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  show (k + 2 + 1 + 1) * 155524 = _
  omega

lemma ds_even (a b m : ℕ) : 2 * ((ds a b m).1 / 2) = (ds a b m).1 ∧ 2 * ((ds a b m).2 / 2) = (ds a b m).2 := by
  unfold ds; split_ifs <;> simp <;> omega

lemma bn_even (a b m : ℕ) : 2 * (bn a b m / 2) = bn a b m := by
  unfold bn; split_ifs with h
  · rw [price11 h.2.2]; omega
  · rfl

lemma dd_eq (a b m : ℕ) {g : ℝ} (hg : 0 ≤ g) : max 0 ((ds a b m).1 * g - (ds a b m).2) + bn a b m = dd a b m g := by
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  by_cases h1 : a = 2
  · subst h1
    have e : bn 2 b m = 0 := by unfold bn; rw [if_neg (by omega)]
    rw [e]; unfold ds dd
    by_cases h : b + m ≤ 2
    · simp only [if_true, if_pos h]; push_cast; rw [max_eq_right (by have := mul_nonneg hb hg; linarith)]; ring
    · simp only [if_true, if_neg h]; push_cast; rw [max_eq_right (by linarith)]; ring
  by_cases h2 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h2
    rcases m with _ | _ | m
    · have e : bn 1 1 0 = 0 := rfl
      rw [e]; simp only [ds, dd]; norm_num; positivity
    · have e : bn 1 1 1 = 0 := rfl
      simp only [zero_add]; rw [e]; simp only [ds, dd]; norm_num
    · have e : bn 1 1 (m + 1 + 1) = price 1 1 (m + 1 + 1) - cap2 (m + 1 + 1) := by unfold bn; rw [if_pos ⟨rfl, rfl, by omega⟩]; rfl
      rw [e]; simp only [ds, dd]
      generalize price 1 1 (m + 1 + 1) - cap2 (m + 1 + 1) = z
      norm_num
  · have e : bn a b m = 0 := by unfold bn; rw [if_neg (by tauto)]
    rw [e]; simp only [ds, dd, if_neg h1, if_neg h2]; simp

/-- The deduction at a centre, in the numbers of the check. -/
lemma dd_ge {a b m q : ℕ} (hq : q ≤ 2) {g : ℝ} (hg : 0 ≤ g) {P : ℕ × ℕ} (h : leq P ((ds a b m).1 / 2 * (2 - q), (ds a b m).2 / 2 * (2 - q)) = true) :
    max 0 ((P.1 : ℝ) * g - P.2) + ((bn a b m / 2 * (2 - q) : ℕ) : ℝ) ≤ (1 - q / 2) * dd a b m g := by
  rw [← dd_eq a b m hg]
  simp only [leq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : (P.1 : ℝ) ≤ (((ds a b m).1 / 2 * (2 - q) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 : (((ds a b m).2 / 2 * (2 - q) : ℕ) : ℝ) ≤ P.2 := by exact_mod_cast h2
  have e1 : (2:ℝ) * (((ds a b m).1 / 2 : ℕ) : ℝ) = (ds a b m).1 := by exact_mod_cast (ds_even a b m).1
  have e2 : (2:ℝ) * (((ds a b m).2 / 2 : ℕ) : ℝ) = (ds a b m).2 := by exact_mod_cast (ds_even a b m).2
  have e3 : (2:ℝ) * ((bn a b m / 2 : ℕ) : ℝ) = bn a b m := by exact_mod_cast bn_even a b m
  have hq' : (q:ℝ) ≤ 2 := by exact_mod_cast hq
  rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_ofNat] at h1 h2 ⊢
  rw [mul_add]
  refine add_le_add (max_le (mul_nonneg (by linarith) (le_max_left _ _)) ?_) (by rw [← e3]; apply le_of_eq; ring)
  have := mul_le_mul_of_nonneg_right h1 hg
  have k := mul_le_mul_of_nonneg_left (le_max_right 0 ((ds a b m).1 * g - (ds a b m).2)) (by linarith : (0:ℝ) ≤ 1 - q / 2)
  refine le_trans ?_ k
  rw [← e1, ← e2]; linarith

lemma dd_nonneg (a b m : ℕ) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ dd a b m g := by
  rw [← dd_eq a b m hg]; positivity

lemma zip_self (F : ℕ → ℕ → ℕ) (m : ℕ → ℕ) (l : List ℕ) : List.zipWith F l (l.map m) = l.map fun c => F c (m c) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The chain `c = (z, w, f)` in the ring: `z`, `w` the rays number `q.1`, `q.2`. -/
def chOK (xs : List ℕ) (c : ℕ × ℕ × ℕ) (q : ℕ × ℕ) : Bool :=
  Nat.blt q.2 5 && c.1 == xs.getD q.1 0 && c.2.1 == xs.getD q.2 0 && ((q.1 == (q.2 + 4) % 5 && third c (xs.getD ((q.2 + 1) % 5) 0)) || (q.1 == (q.2 + 1) % 5 && third c (xs.getD ((q.2 + 4) % 5) 0)))
where
  /-- `w`, `f`, `y` a base. -/
  third (c : ℕ × ℕ × ℕ) (y : ℕ) : Bool := y != c.2.1 && y != c.2.2 && (List.range 12).any fun i => on c.2.1 i && on c.2.2 i && on y i

/-- The chain between the two leaves of the ray number 0. -/
def lfOK (xs : List ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  c.2.1 == xs.getD 0 0 && ((chOK.third c (xs.getD 1 0) && chOK.third (0, c.2.1, c.1) (xs.getD 4 0)) || (chOK.third c (xs.getD 4 0) && chOK.third (0, c.2.1, c.1) (xs.getD 1 0)))

/-- The ring: consecutive codes have a common base, and the two bases of each ray are different. -/
def ringOK (es xs : List ℕ) : Bool :=
  (List.range 5).all fun i => let v := xs.getD i 0; let y := xs.getD ((i + 4) % 5) 0; let z := xs.getD ((i + 1) % 5) 0
    es.contains v && y != v && z != v && (List.range 12).any fun j => (List.range 12).any fun k => j != k && on v j && on y j && on v k && on z k

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

omit [Fintype V] in
lemma on_mem (hF : Flat T) (L : Lab T es B ct) {c i : ℕ} (hc : c ∈ es) (hi : i < 12) (h : on c i = true) : ct c ∈ B i := by
  rw [L.ct_at hF hc hi]; simpa [on] using h

omit [Fintype V] in
lemma adj_of (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (L : Lab T es B ct) {c d i : ℕ} (hc : c ∈ es) (hd : d ∈ es) (hi : i < 12) (n : c ≠ d) (h : on c i = true) (h' : on d i = true) :
    G.Adj (ct c) (ct d) :=
  (hT _ (L.mem i hi)).isClique (on_mem hF L hc hi h) (on_mem hF L hd hi h') fun e => n (L.ct_inj hF hc hd e)

lemma qq_eq (hF : Flat T) (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) : qq G T (ct c) = qn ((List.range 12).map fun i => ones G T (B i)) c := by
  obtain ⟨n, h⟩ := L.through_ct hF hc
  obtain ⟨h1, h2, -⟩ := L.lt hc
  have g : ∀ i < 11, ((List.range 12).map fun i => ones G T (B i)).getD i 0 = ones G T (B i) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  unfold qq qn
  rw [h, g _ h1, g _ h2, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp_all

lemma ones_total (S : System x G T) (L : Lab T es B ct) (hl : es.length = 7) (hE : numExtra G T = 24) {P M : ℕ} (hM : ∑ v with Shared T v, ex G T v = M) (hP : M + surplus G T = P + 4) :
    ∑ v ∈ priv T, ex G T v = 48 - M ∧ M ≤ 48 ∧ ((List.range 12).map fun i => ones G T (B i)).sum = P := by
  obtain ⟨hx, hT, hF, unc, hcr, h12, h29⟩ := S
  have hL := linear_of_embedding hx hT
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (mem_priv.1 hv)
  have hw : numShared T = es.length := by
    have := L.sum_shared hL hF fun _ => (1:ℕ)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this
    unfold numShared; rw [this]; simp
  have hp : (priv T).card = 22 := by omega
  have sE : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v = 48 := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); rw [hE] at this; exact_mod_cast this
  have sP : pOne G T + ∑ v ∈ priv T, ex G T v = 2 * (priv T).card + surplus G T := by
    unfold pOne surplus
    rw [Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hpos v hv
    split_ifs <;> omega
  have : ((List.range 12).map fun i => ones G T (B i)).sum = pOne G T := by rw [← sum_ones, L.sum_bases]
  omega

lemma sum_pairs {xs : List ℕ} (h : ℕ × ℕ → ℝ) (Φ : ℕ × ℕ × ℕ → ℝ) {k : ℝ} : ∀ {cs : Chs} {ch : List (ℕ × ℕ)}, List.Forall₂ (fun c q => chOK xs c q = true) cs ch →
    (∀ c ∈ cs, ∀ q, chOK xs c q = true → h q = k * Φ c) → (ch.map h).sum = k * (cs.map Φ).sum
  | [], [], _, _ => by simp
  | c :: cs, q :: ch, H, e => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 H
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e c List.mem_cons_self q h1, sum_pairs h Φ h2 fun c hc => e c (List.mem_cons_of_mem _ hc)]; ring

lemma pair_mem {xs : List ℕ} : ∀ {cs : Chs} {ch : List (ℕ × ℕ)}, List.Forall₂ (fun c q => chOK xs c q = true) cs ch → ∀ {q}, q ∈ ch → ∃ c ∈ cs, chOK xs c q = true
  | [], [], _, q, hq => by simp at hq
  | c :: cs, q' :: ch, H, q, hq => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 H
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨c, List.mem_cons_self, h1⟩
    · obtain ⟨d, hd, h⟩ := pair_mem h2 hq; exact ⟨d, List.mem_cons_of_mem _ hd, h⟩

/-- **The graphs with a ring of five.** -/
theorem rows_out (hS : SavingsTable) (hB : PairedMarks 131713) (S : System x G T) (L : Lab T es B ct) (hE : numExtra G T = 24)
    {P M H : ℕ} (hH : surplus G T = H) (hM : ∑ v with Shared T v, ex G T v = M) (hP : M + H = P + 4)
    {xs ps : List ℕ} {cr ls : Chs} {ch : List (ℕ × ℕ)} {rs : List Rw} {exc : List ℕ → ℕ × ℕ × List ℕ → Bool} {os : List (ℕ × ℕ × List ℕ)}
    (c1 : es.length = 7) (c2 : es.Perm xs) (c3 : ∀ i < 7, es.getD (ps.getD i 0) 0 = xs.getD i 0 ∧ ps.getD i 0 < 7) (c3' : xs.length = 7)
    (c4 : evens es ≤ 1) (c5 : ∀ s ∈ es.sublists.filter fun s => s.length % 2 == 1 && (List.range 11).all fun i => deg s i % 2 == 0, s.length = 5)
    (c6 : ∀ c ∈ cr ++ ls, leafy es c = true) (c7 : ((cr ++ ls).map fun c => (c.1, c.2.1)).Nodup) (c8 : List.Forall₂ (fun c q => chOK xs c q = true) cr ch) (c9 : ringOK es xs = true)
    (c10 : ∀ ks ∈ spl (capK es) P, sums es xs ks ∈ os) (c11 : rowOk es ps rs M H exc os = true) (c12 : ∀ r ∈ rs, ∃ f, run ch r f 0 0 0 = true)
    (c13 : (∀ c ∈ ls, lfOK xs c = true) ∧ ls.map (·.1) = [xs.getD 5 0, xs.getD 6 0] ∨ ∀ r ∈ rs, r.lf = false) :
    exc (es.map fun c => ex G T (ct c)) (sums es xs ((List.range 12).map fun i => ones G T (B i))) = true ∧ ((List.range 12).map fun i => ones G T (B i)) ∈ spl (capK es) P := by
  obtain ⟨op, P44, ot⟩ := ones_total S L c1 hE hM (by rw [hH]; exact hP)
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = cr ++ ls := ⟨_, rfl⟩
  rw [← hcs] at c6 c7
  obtain ⟨hx, hT, hF, unc, hcr, h12, h29⟩ := S
  obtain ⟨a, b, hab⟩ := types hF
  have hL := linear_of_embedding hx hT
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (mem_priv.1 hv)
  have hc : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v := fun v hv h1 => active_le hT unc hcr (hab v hv).1 (hab v hv).2 h1
  have hD := deduct_turn (G := G) hx hT hab
  have I1 := first_deduct hS hx hT hF hab hpos hc hD unc
  have I2 := second_chain hS hB (r := 57000) (by norm_num) hx hT hF unc hab hpos hc hD (leafy_map hL hF L c6)
  have ge := chains_ge (x := x) hL hF L c6 c7
  -- the ring
  set X : ℕ → V := fun i => ct (xs.getD i 0) with hX
  have ring : ∀ i < 5, xs.getD i 0 ∈ es ∧ X ((i + 4) % 5) ≠ X i ∧ X ((i + 1) % 5) ≠ X i ∧ ∃ j < 12, ∃ k < 12, j ≠ k ∧ X i ∈ B j ∧ X ((i + 4) % 5) ∈ B j ∧ X i ∈ B k ∧ X ((i + 1) % 5) ∈ B k := by
    have h0 : ∀ i < 5, xs.getD i 0 ∈ es := fun i hi => by
      have := List.all_eq_true.1 c9 i (List.mem_range.2 hi)
      simp only [Bool.and_eq_true, List.contains_iff_mem] at this
      exact this.1.1.1
    intro i hi
    have h := List.all_eq_true.1 c9 i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨m, n1⟩, n2⟩, j, hj, k, hk, ⟨⟨⟨n, o1⟩, o2⟩, o3⟩, o4⟩ := h
    have m1 := h0 ((i + 4) % 5) (Nat.mod_lt _ (by norm_num))
    have m2 := h0 ((i + 1) % 5) (Nat.mod_lt _ (by norm_num))
    exact ⟨m, fun h => n1 (L.ct_inj hF m1 m h), fun h => n2 (L.ct_inj hF m2 m h), j, hj, k, hk, n, on_mem hF L m hj o1, on_mem hF L m1 hj o2, on_mem hF L m hk o3, on_mem hF L m2 hk o4⟩
  set t := tv fun i => nx x (X i) with ht
  have R5 : Ring5 t := ring5 (fun i _ => nx_norm hx.ne_zero _) fun i hi => by
    obtain ⟨-, -, n, -, -, k, hk, -, -, -, k1, k2⟩ := ring i hi
    exact nx_zero (hx.orth _ _ ((hT _ (L.mem k hk)).isClique k1 k2 n.symm))
  have tu : ∀ i < 5, SixCycles.turn T x (X i) = (1 - 2 * t i) ^ 2 := fun i hi => by
    obtain ⟨m, n1, n2, j, hj, k, hk, jk, j1, j2, k1, k2⟩ := ring i hi
    exact turn_sq hx hT hF (L.shared_ct m) (L.mem j hj) (L.mem k hk) (fun h => jk (L.inj _ hj _ hk h)) j1 j2 n1 k1 k2 n2
  -- the deductions
  set ms := es.map fun c => ex G T (ct c) with hms
  set ks := (List.range 12).map fun i => ones G T (B i) with hks
  set o := sums es xs ks with ho
  have kg : ∀ i ∈ List.range 12, ks.getD i 0 = ones G T (B i) := fun i hi => by
    rw [hks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.1 hi)]; rfl
  have q2 : ∀ v, Shared T v → qq G T v ≤ 2 := fun v _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans (hF v)
  have G0 : ∀ v, 0 ≤ gF (SixCycles.turn T x v) := fun v => by
    have : 0 ≤ SixCycles.turn T x v := by unfold SixCycles.turn WeightedWinners.Fd; split_ifs <;> positivity
    unfold gF; positivity
  have xm : ∀ i < 7, xs.getD i 0 ∈ es := fun i hi => by
    rw [← (c3 i hi).1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [c1]; exact (c3 i hi).2)]; exact List.getElem_mem _
  let Dt : ℕ → ℝ := fun i => (1 - (qq G T (X i) : ℝ) / 2) * dd (a (X i)) (b (X i)) (ex G T (X i)) (gF (SixCycles.turn T x (X i)))
  have Dt0 : ∀ i < 7, 0 ≤ Dt i := fun i hi => by
    have : (qq G T (X i) : ℝ) ≤ 2 := by exact_mod_cast q2 _ (L.shared_ct (xm i hi))
    exact mul_nonneg (by linarith) (dd_nonneg _ _ _ (G0 _))
  have term : ∀ i < 7, ∀ s : ℕ × ℕ, leq s (slopes es ps ms o.2.2 i) = true → max 0 (s.1 * gF (SixCycles.turn T x (X i)) - s.2) + ((bonus es ps ms o.2.2 i : ℕ) : ℝ) ≤ Dt i := fun i hi s h => by
    have m := xm i hi
    obtain ⟨ty1, ty2⟩ := L.type_eq hL hF hab m
    have em : ms.getD (ps.getD i 0) 0 = ex G T (ct (xs.getD i 0)) := by
      have hl : ps.getD i 0 < es.length := by rw [c1]; exact (c3 i hi).2
      rw [← (c3 i hi).1, hms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD (l := es), List.getElem?_eq_getElem hl]; rfl
    have eq : o.2.2.getD i 0 = qq G T (ct (xs.getD i 0)) := by
      have hl : i < xs.length := by omega
      rw [qq_eq hF L m, ho]; unfold sums
      simp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD (l := xs), List.getElem?_eq_getElem hl]; rfl
    unfold slopes at h; unfold bonus
    rw [(c3 i hi).1, em, eq] at h ⊢
    simp only [Dt, hX]
    rw [ty1, ty2]
    exact dd_ge (q2 _ (L.shared_ct m)) (G0 _) h
  have sD : ∀ s : ℕ → ℕ × ℕ, (∀ i < 5, leq (s i) (slopes es ps ms o.2.2 i) = true) →
      ∑ i ∈ Finset.range 5, max 0 ((s i).1 * GG (t i) - (s i).2) + (bons es ps ms o.2.2 : ℕ) + (Dt 5 + Dt 6) ≤
        ∑ v with Shared T v, (1 - (qq G T v : ℝ) / 2) * dd (a v) (b v) (ex G T v) (gF (SixCycles.turn T x v)) := fun s hs => by
    rw [L.sum_shared hL hF, (c2.map _).sum_eq]
    have ex5 : xs = (List.range 7).map fun i => xs.getD i 0 := by
      refine List.ext_getElem (by simp [c3']) fun i h1 h2 => ?_
      simp [List.getD_eq_getElem?_getD, h1]
    have e5 : ∀ f : ℕ → ℝ, (xs.map f).sum = ∑ i ∈ Finset.range 5, f (xs.getD i 0) + (f (xs.getD 5 0) + f (xs.getD 6 0)) := fun f => by
      conv_lhs => rw [ex5]
      rw [List.map_map]; simp [List.range_succ, Finset.sum_range_succ, add_assoc]
    have e6 : ((bons es ps ms o.2.2 : ℕ) : ℝ) = ∑ i ∈ Finset.range 5, ((bonus es ps ms o.2.2 i : ℕ) : ℝ) := by
      unfold bons; simp [List.range_succ, Finset.sum_range_succ, add_assoc]
    rw [e5, e6, ← Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun i hi => ?_) le_rfl
    have hi := Finset.mem_range.1 hi
    have gt : GG (t i) = gF (SixCycles.turn T x (X i)) := by unfold GG; rw [← tu i hi]
    rw [gt]
    exact term i (by omega) _ (hs i hi)
  -- the sums
  have e12 : ∀ c, ∑ s ∈ T, saving c G T s = ((List.range 12).map fun i => sve full es c i (ks.getD i 0)).sum := fun c => by
    rw [L.sum_bases]
    exact congrArg _ (List.map_congr_left fun i hi => by rw [kg i hi]; exact L.saving_eq hT hL hF c (List.mem_range.1 hi))
  have pr : ∑ v with Shared T v, price (a v) (b v) (ex G T v) = prs es ms := by
    unfold prs; rw [hms, zip_self, L.sum_shared hL hF]
    exact congrArg _ (List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2])
  have cp : capped G T = caps es ms := by unfold caps; rw [hms, zip_self]; exact L.capped_eq hT hL hF
  have cd : ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) = 446582 * M + 122963 * cods es := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM, L.sum_shared hL hF fun v => a v + b v]
    congr 3
    exact List.map_congr_left fun c hc => by obtain ⟨e1, e2⟩ := L.type_eq hL hF hab hc; rw [e1, e2]
  have r5 : {R ∈ OddCycles.oddRings T | R.card ≠ 5} = ∅ := Finset.filter_eq_empty_iff.2 fun R hR h => by
    obtain ⟨s, hs, e⟩ := rings_len hx hT hF L hR
    exact h (e.symm.trans (c5 s hs))
  have r5' : {R ∈ OddCycles.oddRings T | R.card = 5}.card ≤ 1 := ((Finset.card_filter_le _ _).trans (L.rings_le hx hT hF)).trans c4
  -- the row
  have ks_mem : ks ∈ spl (capK es) P := by
    have := mem_spl (fun i => ones G T (B i)) (fun i => 3 - deg es i) (List.range 12) fun i hi => L.ones_le hT hL hF (List.mem_range.1 hi)
    rwa [← hks, ot] at this
  have mt : ms.sum = M := by rw [← hM, L.sum_shared hL hF]
  have ms_mem : ms ∈ spl (es.map fun _ => M) M := by
    have := mem_spl (fun c => ex G T (ct c)) (fun _ => M) es fun c hc => by
      rw [← mt]; exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hc)
    rwa [← hms, mt] at this
  have row := List.all_eq_true.1 (List.all_eq_true.1 c11 ms ms_mem) _ (c10 ks ks_mem)
  rw [← ho, Bool.or_eq_true] at row
  rcases row with row | row
  swap
  · exact ⟨row, ks_mem⟩
  exfalso
  have e1 := e12 false
  have e2 := e12 true
  have o1 : o.1 = ∑ s ∈ T, saving false G T s := e1.symm
  have o2 : o.2.1 = ∑ s ∈ T, saving true G T s := e2.symm
  have M1 : ((rh1 es ms M : ℕ) : ℝ) = 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) + ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by
    unfold rh1; rw [← pr, ← op]; push_cast; ring
  have M2 : 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) + 17 * ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) +
        8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) + 8 * 80500 = ((rh2 es ms M : ℕ) : ℝ) := by
    have cd' : ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) = ((446582 * M + 122963 * cods es : ℕ) : ℝ) := by rw [← cd]; push_cast; rfl
    unfold rh2; rw [cd', ← pr, ← op]; push_cast; ring
  rw [r5, Finset.card_empty] at I2
  have r5'' : (({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast r5'
  rw [hH, cp] at I2; rw [hH] at I1
  have o1' : (o.1 : ℝ) = ∑ s ∈ T, (saving false G T s : ℝ) := by rw [o1]; push_cast; rfl
  have o2' : (o.2.1 : ℝ) = ∑ s ∈ T, (saving true G T s : ℝ) := by rw [o2]; push_cast; rfl
  rw [← o1', ← M1] at I1
  rw [← o2'] at I2
  have cn : 0 ≤ ∑ v with Shared T v, cuts T (gmap ct cs) x v :=
    Finset.sum_nonneg fun v _ => by unfold cuts; exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun w _ => cut_nonneg _ v w
  have b0 := sD (fun i => (0, (slopes es ps ms o.2.2 i).2)) fun i _ => by simp [leq]
  have b0 : ((bons es ps ms o.2.2 : ℕ) : ℝ) ≤ _ := le_trans (le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => le_max_left _ _))
    (le_add_of_nonneg_right (add_nonneg (Dt0 5 (by norm_num)) (Dt0 6 (by norm_num))))) b0
  generalize ∑ v with Shared T v, (1 - (qq G T v : ℝ) / 2) * dd (a v) (b v) (ex G T v) (gF (SixCycles.turn T x v)) = DD at *
  generalize ∑ v with Shared T v, cuts T (gmap ct cs) x v = CC at *
  push_cast at I1 I2
  have I2' : 25 * 10 ^ 7 + 63500 * (H : ℝ) + 17 * (o.2.1 : ℝ) + 8 * 57000 * (caps es ms : ℕ) + 17 * DD + 4 * 10 ^ 7 * CC ≤ (rh2 es ms M : ℕ) := by
    have k := mul_le_mul_of_nonneg_left r5'' (show (0:ℝ) ≤ 8 * 80500 by norm_num)
    rw [← M2]
    generalize 8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * ((a v : ℝ) + b v)) = Y at *
    generalize ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) = Y' at *
    generalize ∑ v ∈ priv T, (ex G T v : ℝ) = Y'' at *
    generalize (({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℕ) : ℝ) = N at *
    linarith only [I2, k]
  simp only [left, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at row
  rcases row with (h | h) | ⟨r, hr, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  · have h : ((rh1 es ms M : ℕ) : ℝ) < ((10 ^ 7 + 129284 * H + o.1 + bons es ps ms o.2.2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h; linarith
  · have h : ((rh2 es ms M : ℕ) : ℝ) < ((25 * 10 ^ 7 + 63500 * H + 17 * o.2.1 + 8 * 57000 * caps es ms + 17 * bons es ps ms o.2.2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h; linarith
  · have h1 : ((rh1 es ms M : ℕ) : ℝ) ≤ ((10 ^ 7 + 129284 * H + o.1 + bons es ps ms o.2.2 + r.R1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ((rh2 es ms M : ℕ) : ℝ) ≤ ((25 * 10 ^ 7 + 63500 * H + 17 * o.2.1 + 8 * 57000 * caps es ms + 17 * bons es ps ms o.2.2 + r.R2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1 h2
    have W := sD (fun i => r.sl.getD i (0, 0)) h3
    change WW r t + _ + _ ≤ _ at W
    obtain ⟨f, hf⟩ := c12 r hr
    -- the chains of the ring
    let h : ℕ × ℕ → ℝ := fun q => 4 * 10 ^ 7 * cut T (gmap ct cs) x (X q.1) (X q.2)
    let Φ : ℕ × ℕ × ℕ → ℝ := fun c => dir.real (Al T x (ct c.1) (ct c.2.1) ∩ {p | Cand p (nx x (ct c.2.2))})
    have hΦ : ∀ c ∈ cr, ∀ q, chOK xs c q = true → h q = 4 * 10 ^ 7 * Φ c := fun c hc q hq => by
      have hc : c ∈ cs := by rw [hcs]; exact List.mem_append_left _ hc
      simp only [chOK, Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨⟨⟨-, e1⟩, e2⟩, -⟩ := hq
      simp only [h, Φ, hX]
      rw [← e1, ← e2]; unfold cut; rw [gmap_eq hF L c6 c7 hc]
    have tot := sum_pairs h Φ c8 hΦ
    have low : ∀ q ∈ ch, ∀ y b, InB y (t q.1) → InB b (t q.2) → (chainLow y b : ℝ) ≤ h q := fun q hq y b hy hb => by
      obtain ⟨c, hc, ok⟩ := pair_mem c8 hq
      rw [hΦ c hc q ok]
      have hc : c ∈ cs := by rw [hcs]; exact List.mem_append_left _ hc
      have lf := (leafy_map hL hF L c6) _ _ _ (gmap_eq hF L c6 c7 hc)
      obtain ⟨sz, wz, -, ⟨A, hA, zA, wA, -⟩, -⟩ := lf
      have lm := c6 c hc
      simp only [leafy, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at lm
      have m2 := lm.1.1.1.1.1.2
      have m3 := lm.1.1.1.1.2
      have fw := lm.1.1.2
      simp only [chOK, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Bool.or_eq_true] at ok
      obtain ⟨⟨⟨q5, e1⟩, e2⟩, ok⟩ := ok
      have q1 : q.1 < 5 := by rcases ok with ok | ok <;> rw [ok.1] <;> exact Nat.mod_lt _ (by norm_num)
      have tr := tu q.1 q1
      have key : ∀ y', y' ∈ es → chOK.third c y' = true → t q.2 = ⟪nx x (ct c.1), nx x (ct y')⟫_ℝ ^ 2 → (chainLow y b : ℝ) ≤ 4 * 10 ^ 7 * Φ c := fun y' my h3 et => by
        simp only [chOK.third, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range] at h3
        obtain ⟨⟨n1, n2⟩, i, hi, ⟨i1, i2⟩, i3⟩ := h3
        exact chain_low hx hT hF sz wz hA zA wA (adj_of hT hF L m2 m3 hi (Ne.symm fw) i1 i2) (adj_of hT hF L m2 my hi (Ne.symm n1) i1 i3)
          (adj_of hT hF L m3 my hi (Ne.symm n2) i2 i3) (by rw [e1]; exact tr) et hy hb
      rcases ok with ⟨e, h3⟩ | ⟨e, h3⟩
      · refine key _ (ring _ (Nat.mod_lt _ (by norm_num))).1 h3 ?_
        rw [ht, e1, e]; rfl
      · refine key _ (ring _ (Nat.mod_lt _ (by norm_num))).1 h3 ?_
        rw [ht, e1, e, real_inner_comm]; rfl
    have c5' : ∀ q ∈ ch, q.1 < 5 ∧ q.2 < 5 := fun q hq => by
      obtain ⟨c, hc, ok⟩ := pair_mem c8 hq
      simp only [chOK, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Bool.or_eq_true] at ok
      obtain ⟨⟨⟨q5, e1⟩, e2⟩, ok⟩ := ok
      exact ⟨by rcases ok with ok | ok <;> rw [ok.1] <;> exact Nat.mod_lt _ (by norm_num), q5⟩
    -- the leaves
    have ge' : (cr.map Φ).sum + (ls.map Φ).sum ≤ CC := by rw [← List.sum_append, ← List.map_append, ← hcs]; exact ge
    have Φ0 : ∀ c, 0 ≤ Φ c := fun c => measureReal_nonneg
    have ls0 : 0 ≤ (ls.map Φ).sum := List.sum_nonneg fun y hy => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact Φ0 c
    have hl0 : 0 ≤ 17 * (Dt 5 + Dt 6) + 4 * 10 ^ 7 * (ls.map Φ).sum :=
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (Dt0 5 (by norm_num)) (Dt0 6 (by norm_num)))) (mul_nonneg (by norm_num) ls0)
    have hlf : r.lf = true → ∀ b, InB b (t 0) → (2 * leafLow b : ℝ) ≤ 17 * (Dt 5 + Dt 6) + 4 * 10 ^ 7 * (ls.map Φ).sum := fun hr' b hb => by
      rcases c13 with ⟨ok, e⟩ | n
      swap
      · rw [n r hr] at hr'; exact absurd hr' (by decide)
      have h4 := h4.resolve_left (by rw [hr']; decide)
      have one : ∀ c ∈ ls, ∀ i < 7, c.1 = xs.getD i 0 → leq (120000, 0) (slopes es ps ms o.2.2 i) = true → (leafLow b : ℝ) ≤ 17 * Dt i + 4 * 10 ^ 7 * Φ c := fun c hcl i hi e1 sl => by
        have hc : c ∈ cs := by rw [hcs]; exact List.mem_append_right _ hcl
        have tm := term i hi _ sl
        have tm : 120000 * gF (SixCycles.turn T x (ct c.1)) ≤ Dt i := by
          rw [e1]
          have k := le_max_right 0 (((120000 : ℕ) : ℝ) * gF (SixCycles.turn T x (X i)) - ((0 : ℕ) : ℝ))
          have k' : (0:ℝ) ≤ ((bonus es ps ms o.2.2 i : ℕ) : ℝ) := Nat.cast_nonneg _
          push_cast at k tm; linarith
        have lf := (leafy_map hL hF L c6) _ _ _ (gmap_eq hF L c6 c7 hc)
        obtain ⟨sz, wz, -, ⟨A, hA, zA, wA, -⟩, -⟩ := lf
        have lm := c6 c hc
        simp only [leafy, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at lm
        have m1 := lm.1.1.1.1.1.1
        have m2 := lm.1.1.1.1.1.2
        have m3 := lm.1.1.1.1.2
        have fw := lm.1.1.2
        have wz' := lm.1.1.1.2
        have hk := ok c hcl
        simp only [lfOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hk
        have key : ∀ y ∈ es, ∀ y' ∈ es, chOK.third c y = true → chOK.third (0, c.2.1, c.1) y' = true → t 0 = ⟪nx x (ct y'), nx x (ct y)⟫_ℝ ^ 2 → (leafLow b : ℝ) ≤ 17 * Dt i + 4 * 10 ^ 7 * Φ c :=
          fun y my y' my' h1 h2 et => by
            simp only [chOK.third, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range] at h1 h2
            obtain ⟨⟨n1, n2⟩, i, hi, ⟨i1, i2⟩, i3⟩ := h1
            obtain ⟨⟨n1', n2'⟩, j, hj, ⟨j1, j2⟩, j3⟩ := h2
            have := leaf_low hx hT hF sz wz hA zA wA (adj_of hT hF L m2 m3 hi (Ne.symm fw) i1 i2) (adj_of hT hF L m2 my hi (Ne.symm n1) i1 i3)
              (adj_of hT hF L m3 my hi (Ne.symm n2) i2 i3) (adj_of hT hF L m2 my' hj (Ne.symm n1') j1 j3) (adj_of hT hF L m1 my' hj (Ne.symm n2') j2 j3) et hb
            simp only [Φ]; linarith
        rcases hk.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact key _ (xm 1 (by norm_num)) _ (xm 4 (by norm_num)) h1 h2 rfl
        · exact key _ (xm 4 (by norm_num)) _ (xm 1 (by norm_num)) h1 h2 (by rw [real_inner_comm]; rfl)
      obtain ⟨c, l1, e1, ec, e'⟩ := List.map_eq_cons_iff.1 e
      obtain ⟨d, l2, e2, ed, e''⟩ := List.map_eq_cons_iff.1 e'
      have e3 : ls = [c, d] := by rw [e1, e2, List.map_eq_nil_iff.1 e'']
      have o1 := one c (by rw [e3]; simp) 5 (by norm_num) ec h4.1
      have o2 := one d (by rw [e3]; simp) 6 (by norm_num) ed h4.2
      rw [e3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
    have := run_square R5 c5' low hl0 hlf hf
    rw [tot] at this
    have := Dt0 5 (by norm_num); have := Dt0 6 (by norm_num)
    rcases ‹_ ∨ _› with h | h <;> linarith

end ExcludedRows
