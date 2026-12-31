import BlockedCandidates.Offers

/-!
# The savings of a base (046f, section 3), from the table of numbers

`cost b v`: what the private ray `v` costs in (1) (`b = false`), in (2) (`b = true`, divided by 17); `pr b m` its price.  `Ok b a t r`: in the base `t` the ray `a` can
save `r`.  `base_save`: the savings of a base sum to `saving b G T t`; `centre_ok`: a centre pays only its price.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule
open SixCycles (savS savS_nonneg star_savS)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

noncomputable def cost (b : Bool) (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : ℝ :=
  mass (StarS G T x v) + if b then 8 / 17 * cc G T x v else 0

noncomputable def pr (b : Bool) (m : ℕ) : ℝ := if b then 25 * (145450 * m - 2540 * (m - 2 : ℕ)) / 17 else vv m

/-- The kind of a centre `a` in the base `t`. -/
noncomputable def kd (T : Finset (Finset V)) (t : Finset V) (a : V) : Kind :=
  if (sharedIn T t).card = 1 then .one (far T t a) else .two (far T t a)

/-- A centre `a` takes an offer in the base `t`, or nothing. -/
def Rew (b : Bool) (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a : V) (t : Finset V) (r : ℝ) : Prop :=
  r = 0 ∨ ∃ J, (sharedIn T t).card ≤ 2 ∧ Offer G T x a t J ∧ r = save b (kd T t a) J

/-- The ray `a` of the base `t` can save `r`. -/
def Ok (b : Bool) (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a : V) (t : Finset V) (r : ℝ) : Prop :=
  ((through T a).card = 1 → cost b G T x a + r ≤ pr b (ex G T a)) ∧ (Shared T a → Rew b G T x a t r)

lemma save_nonneg (b : Bool) (k : Kind) (J : ℝ) : 0 ≤ save b k J := by
  unfold save; split <;> exact div_nonneg (le_max_left _ _) zero_le_two

/-- The two bounds in the table of a centre. -/
def c1 : ℕ → ℕ → ℕ
  | 0, 0 => 79414
  | 1, 0 => 71452
  | 1, 1 => 155524
  | _, _ => 0
def c2 : ℕ → ℕ → ℕ
  | 0, 0 => 158827
  | 0, 1 => 226976
  | 0, _ => 311048
  | _, 0 => 208697
  | _, 1 => 223952
  | _, _ => 311048

lemma price_num {i j m : ℕ} (hi : i ≤ 2) (hj : j ≤ 1) (hm : i + j ≤ 1 → 1 ≤ m) :
    (m + i ≤ 1 → c1 j i + vv (m + j) ≤ price (max i j) (min i j) m) ∧ (2 ≤ m + i → c2 j i + vv (m + j) ≤ price (max i j) (min i j) m) := by
  by_cases h : 4 ≤ m
  · refine ⟨fun _ => by omega, fun _ => ?_⟩
    interval_cases i <;> interval_cases j <;> simp only [price, vv, c2] <;> norm_num <;> (try rw [uu_big (by omega)]) <;> omega
  · have h : m < 4 := by omega
    interval_cases m <;> interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | decide

lemma half_max {y X : ℝ} (h : y ≤ X) (h0 : 0 ≤ X) : max 0 y / 2 ≤ X / 2 := div_le_div_of_nonneg_right (max_le h0 h) zero_le_two

/-- What a centre saves in one of its bases, in numbers: `O` the mass of `On`, `S` the saving, `P` the raw cost. -/
lemma centre_num {b : Bool} {i j m : ℕ} (hi : i ≤ 2) (hj : j ≤ 1) (hm : i + j ≤ 1 → 1 ≤ m) {O S P J : ℝ} (hO : P - vv (m + j) ≤ O)
    (h1 : O - J ≤ 2 * S) (h2 : m + i ≤ 1 → O - J / 2 ≤ 2 * S) (S0 : 0 ≤ S) (hP : P ≤ price (max i j) (min i j) m) :
    save b (if j + 1 = 1 then Kind.one i else Kind.two i) J ≤ S + (price (max i j) (min i j) m - P) / 2 := by
  obtain ⟨n1, n2⟩ := price_num hi hj hm
  generalize price (max i j) (min i j) m = U at *
  have a1 : m + i ≤ 1 → c1 j i - J / 2 ≤ 2 * S + (U - P) := fun h => by
    have : (c1 j i : ℝ) + vv (m + j) ≤ U := by exact_mod_cast n1 h
    linarith [h2 h]
  have a2 : 2 ≤ m + i → c2 j i - J ≤ 2 * S + (U - P) := fun h => by
    have : (c2 j i : ℝ) + vv (m + j) ≤ U := by exact_mod_cast n2 h
    linarith
  have e : S + (U - P) / 2 = (2 * S + (U - P)) / 2 := by ring
  have X0 : 0 ≤ 2 * S + (U - P) := by linarith
  rw [e]
  rcases Nat.lt_or_ge (m + i) 2 with h | h
  · have a1 := a1 (by omega)
    interval_cases j <;> interval_cases i <;> first | (exfalso; omega) | skip
    all_goals
      norm_num [c1] at a1
      norm_num [save]
      exact half_max ((min_le_left _ _).trans (by linarith)) X0
  · have a2 := a2 h
    interval_cases j <;> interval_cases i <;> norm_num [c2] at a2 <;> norm_num [save] <;>
      first
      | exact half_max ((min_le_right _ _).trans (by linarith)) X0
      | exact half_max (by linarith) X0

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

omit hx in
lemma far_eq {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t}) : far T t a = cm T s a := by
  unfold far; rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm), Finset.sum_singleton]

/-- **A centre takes one offer in each of its bases.** -/
theorem centre_ok {b : Bool} {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t})
    (hm : cm T s a + cm T t a ≤ 1 → 1 ≤ ex G T a) {r r' : ℝ} (h1 : Rew b G T x a s r) (h2 : Rew b G T x a t r') :
    mass (StarS G T x a) + r + r' ≤ price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have key : ∀ {s t : Finset V} {r : ℝ}, s ≠ t → through T a = {s, t} → (cm T s a + cm T t a ≤ 1 → 1 ≤ ex G T a) → Rew b G T x a t r →
      mass (Lo G T x a) ≤ price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) →
      r ≤ savS G T x a t + (price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) - mass (Lo G T x a)) / 2 := by
    intro s t r hst h hm hr hU
    have hs : s ∈ through T a := by rw [h]; simp
    have ht : t ∈ through T a := by rw [h]; simp
    have sh : Shared T a := shared_iff.2 (by rw [h, Finset.card_pair hst])
    have S0 := savS_nonneg (G := G) (T := T) (x := x) a t
    rcases hr with rfl | ⟨J, q, ⟨o1, o2⟩, rfl⟩
    · linarith
    have cj : cm T t a + 1 = (sharedIn T t).card := by
      have := card_mt ht sh
      have p : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, sh⟩⟩
      show (mt T t a).card + 1 = _; omega
    have bc : (blk G T a ((through T a).erase t)).card = ex G T a + cm T s a := by
      rw [card_blk hL (Finset.erase_subset _ _), h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm), Finset.sum_singleton]; rfl
    rw [bc] at o2
    unfold kd
    rw [far_eq hT hst h, ← cj]
    exact centre_num (HighMultiplicity.cm_le_two hT sh hs) (by omega) hm (on_ge hP hT hL hst h) o1 o2 S0 hU
  have U : mass (Lo G T x a) ≤ price (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) := by
    rcases le_total (cm T t a) (cm T s a) with g | g
    · rw [max_eq_left g, min_eq_right g]; exact lo_price hP hT hL ⟨s, t, hst, h, rfl, rfl⟩ g
    · rw [max_eq_right g, min_eq_left g]; exact lo_price hP hT hL ⟨t, s, hst.symm, h.trans (Finset.pair_comm _ _), rfl, rfl⟩ g
  have k2 := key hst h hm h2 U
  have k1 := key hst.symm (h.trans (Finset.pair_comm _ _)) (by rwa [add_comm]) h1 (by rwa [max_comm, min_comm])
  rw [max_comm, min_comm] at k1
  have := star_savS hT hL (G := G) (x := x) hst (show s ∈ through T a by rw [h]; simp)
  linarith

/-! ### The private rays -/

lemma star_private {v : V} {t : Finset V} (ht : t ∈ through T v) (pv : (through T v).card = 1) :
    mass (StarS G T x v) + savS G T x v t = mass (Lo G T x v) := by
  unfold savS
  rw [on_private ht pv, Set.inter_eq_left.2 ((star_sub hT (linear_of_embedding hx hT) v).trans fun _ h => h.1)]; ring

/-- The raw cost of a private ray is at most its price. -/
lemma raw_le (b : Bool) {v : V} (pv : (through T v).card = 1) :
    mass (Lo G T x v) + (if b then 8 / 17 * cc G T x v else 0) ≤ pr b (ex G T v) := by
  cases b
  · have := lo_private (pos_of hx) hT (linear_of_embedding hx hT) pv
    change _ ≤ ((vv (ex G T v) : ℕ) : ℝ) at this
    simpa [pr] using this
  · have := cost3 hx hT (x := x) pv
    change _ ≤ 25 * (145450 * (ex G T v : ℝ) - 2540 * (ex G T v - 2 : ℕ)) at this
    simp only [pr, ite_true]
    rw [le_div_iff₀ (by norm_num)]; linarith

lemma ok_zero (b : Bool) {a : V} {t : Finset V} (ht : t ∈ T) (at' : a ∈ t) : Ok b G T x a t 0 := by
  refine ⟨fun pa => ?_, fun _ => Or.inl rfl⟩
  have := raw_le hx hT (x := x) b pa
  have := star_private hx hT (x := x) (mem_through.2 ⟨ht, at'⟩) pa
  have := savS_nonneg (G := G) (T := T) (x := x) a t
  unfold cost; linarith

/-- The kind of a ray with `m ≠ 1`. -/
noncomputable def kind (T : Finset (Finset V)) (t : Finset V) (a : V) : Kind := if Shared T a then kd T t a else .many

/-- A ray that is not private with `m = 1` takes an offer. -/
lemma ok_take (b : Bool) {a : V} {t : Finset V} (ht : t ∈ T) (at' : a ∈ t) (hm : ∀ v ∈ priv T, 1 ≤ ex G T v)
    (h1 : (through T a).card = 1 → ex G T a ≠ 1) (hq : (sharedIn T t).card ≤ 2) {J : ℝ} (hJ : Offer G T x a t J) :
    Ok b G T x a t (save b (kind T t a) J) := by
  refine ⟨fun pa => ?_, fun sa => Or.inr ⟨J, hq, hJ, by unfold kind; rw [if_pos sa]⟩⟩
  have m2 : 2 ≤ ex G T a := by have := hm a (mem_priv.2 pa); have := h1 pa; omega
  have ns : ¬Shared T a := (priv_of pa).2
  have ta := mem_through.2 ⟨ht, at'⟩
  have st := star_private hx hT (x := x) ta pa
  have r := raw_le hx hT (x := x) b pa
  have S0 := savS_nonneg (G := G) (T := T) (x := x) a t
  have o := hJ.1
  rw [on_private ta pa] at o
  have big : (if b then 159764 else 311048 : ℝ) ≤ pr b (ex G T a) - if b then 8 / 17 * cc G T x a else 0 := by
    cases b
    · have := vv_ge m2; simpa [pr] using this
    · have := cost4 hx hT (x := x) pa (show 1 ≤ (ext G T a).card from hm a (mem_priv.2 pa))
      change _ ≤ 446582 * (ex G T a : ℝ) - 323600 at this
      simp only [pr, ite_true]
      rw [Nat.cast_sub m2, le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
      have : (2:ℝ) ≤ ex G T a := by exact_mod_cast m2
      push_cast; linarith
  unfold cost kind
  rw [if_neg ns]
  unfold save
  generalize (if b then 8 / 17 * cc G T x a else 0 : ℝ) = C at *
  generalize (if b then 159764 else 311048 : ℝ) = K at *
  have : max 0 (K - J) / 2 ≤ (2 * savS G T x a t + (pr b (ex G T a) - C - mass (Lo G T x a))) / 2 := half_max (by linarith) (by linarith)
  linarith

/-- A private ray with `m = 1` has its own saving. -/
lemma ok_own (b : Bool) {v : V} {t : Finset V} (ht : t ∈ T) (vt : v ∈ t) (pv : (through T v).card = 1) (h1 : ex G T v = 1) {θ : ℝ}
    (hl : mass (Lo G T x v) = LL θ) (hc : cc G T x v = CC θ) {r : ℝ} (hr : r ≤ savS G T x v t) : Ok b G T x v t (own b θ + r) := by
  refine ⟨fun _ => ?_, fun sv => absurd sv (priv_of pv).2⟩
  have st := star_private hx hT (x := x) (mem_through.2 ⟨ht, vt⟩) pv
  unfold cost own
  rw [h1, hc]
  cases b <;> norm_num [pr, vv] <;> linarith

/-- A private ray with `m = 1` takes the offer of another one. -/
lemma sav_one {v : V} {t : Finset V} (ht : t ∈ T) (vt : v ∈ t) (pv : (through T v).card = 1) (h1 : ex G T v = 1) {θ J : ℝ}
    (hl : mass (Lo G T x v) = LL θ) (hJ : Offer G T x v t J) : max 0 (LL θ - J / 2) / 2 ≤ savS G T x v t := by
  have tv := mem_through.2 ⟨ht, vt⟩
  have o := hJ.2 (by rw [through_one pv tv, Finset.erase_singleton, blk_empty]; exact h1.le)
  rw [on_private tv pv, hl] at o
  have := half_max (X := 2 * savS G T x v t) o (by have := savS_nonneg (G := G) (T := T) (x := x) v t; linarith)
  linarith
end

end BlockedCandidates
