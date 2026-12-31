import FourTiesColour.Total

/-!
# The two counts  (sections 1, 3 and 4)

`Cn`: the four centres, `Wn`: the 16 wings, `Ln`: the nine loose rays.
-/

open Classical TriangleRules

namespace FourTiesColour

open WeightedWinners EndPrices
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-! ### The types of the centres -/

/-- The nine types `(m, q)` of a centre. -/
def types : Finset (ℕ × ℕ) := {(0,0), (1,0), (1,1), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)}

/-- The number of centres of a type. -/
noncomputable def nn (G : SimpleGraph V) (m q : ℕ) : ℕ := {v ∈ Cn G | (mm G v, qq G v) = (m, q)}.card

theorem types_mem : ∀ m q : ℕ, q ≤ m → m + q ≤ 4 → (m, q) ∈ types := by
  intro m q h1 h2
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first | omega | decide

/-- A sum over the centres, by types. -/
theorem sum_types {M : Type} [AddCommMonoid M] (hk : ∀ v ∈ Cn G, mm G v + qq G v ≤ 4) (f : ℕ → ℕ → M) :
    ∑ v ∈ Cn G, f (mm G v) (qq G v) = nn G 0 0 • f 0 0 + (nn G 1 0 • f 1 0 + (nn G 1 1 • f 1 1 + (nn G 2 0 • f 2 0 +
      (nn G 2 1 • f 2 1 + (nn G 2 2 • f 2 2 + (nn G 3 0 • f 3 0 + (nn G 3 1 • f 3 1 + nn G 4 0 • f 4 0))))))) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Cn G) (t := types) (g := fun v => (mm G v, qq G v))
    fun v hv => types_mem _ _ (qq_le v) (hk v hv)]
  have : ∀ p ∈ types, ∑ v ∈ Cn G with (mm G v, qq G v) = p, f (mm G v) (qq G v) = nn G p.1 p.2 • f p.1 p.2 := by
    rintro ⟨m, q⟩ _
    rw [nn, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.1 hv).2
    rw [h1, h2]
  rw [Finset.sum_congr rfl this]
  simp [types]

theorem nn_pos {m q : ℕ} {v : V} (hv : IsShared G v) (h1 : mm G v = m) (h2 : qq G v = q) : 0 < nn G m q :=
  Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_Cn.2 hv, by rw [h1, h2]⟩⟩

section
variable (S : Sys G x)
include S

theorem kk_priv' {v : V} (hv : ¬IsShared G v) : zz G v + mm G v + qq G v ≤ 5 := CentreDegrees.kk_private S hv

theorem zz_centre {v : V} (hv : IsShared G v) : zz G v = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ hu hs => WeightedWinners.Sys.mate_private S hv hu hs)

theorem centre_k {v : V} (hv : IsShared G v) : mm G v + qq G v ≤ 4 := by
  have := WeightedWinners.Bows.kk_shared S hv
  unfold kk at this; omega

theorem hkC : ∀ v ∈ Cn G, mm G v + qq G v ≤ 4 := fun _ hv => centre_k S (mem_Cn.1 hv)

/-- **At most 38 extra right angles** (021). -/
theorem le_38 : numExtra G ≤ 38 := by
  have := bowties_graph (WeightedWinners.Bows.sq S) S.flat (pairTheorem G x S.emb S.unc S.flat) S.one
    (by have := S.rays; omega) S.eleven
  omega

/-- Every centre of type 31 or 22 has its centre neighbours among those of type 11 and 21. -/
theorem mates_of_high : nn G 3 1 + 2 * nn G 2 2 ≤ nn G 1 1 + nn G 2 1 := by
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ IsShared G v ∧ mm G v + qq G v = 4 := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : V → Prop, ∀ v, Q v ↔ IsShared G v ∧ mm G v + qq G v ≤ 3 := ⟨_, fun _ => Iff.rfl⟩
  have key := sum_ends (G := G) P Q
  have h1 : ∑ v ∈ Cn G, (fun m q => if m + q = 4 then q else 0) (mm G v) (qq G v) ≤ ∑ v with P v, {u ∈ partners G v | Q u}.card := by
    rw [Cn, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only
    by_cases hv : IsShared G v
    swap
    · rw [ite_eq_right hv]; exact Nat.zero_le _
    rw [ite_eq_left hv]
    by_cases h : mm G v + qq G v = 4
    · rw [ite_eq_left h, ite_eq_left ((hP v).2 ⟨hv, h⟩)]
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
      have := WeightedWinners.Bows.pair S (mem_partners.1 a)
      unfold kk at this
      exact Finset.mem_filter.2 ⟨a, (hQ u).2 ⟨b, by omega⟩⟩
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have h2 : ∑ v with Q v, {u ∈ partners G v | P u}.card ≤ ∑ v ∈ Cn G, (fun m q => if m + q ≤ 3 then q else 0) (mm G v) (qq G v) := by
    rw [Cn, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only
    by_cases h : Q v
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    obtain ⟨h1, h2⟩ := (hQ v).1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨a, ((hP u).1 b).1⟩
  rw [sum_types (hkC S) fun m q => if m + q = 4 then q else 0] at h1
  rw [sum_types (hkC S) fun m q => if m + q ≤ 3 then q else 0] at h2
  norm_num at h1 h2
  omega

/-- The wings of type 11. -/
noncomputable def W11 (G : SimpleGraph V) : Finset V := {v ∈ Wn G | mm G v = 1 ∧ qq G v = 1}

/-- Every centre of type 40 has a wing of type 11 as a neighbour, and different ones have different wings. -/
theorem n40_le : nn G 4 0 ≤ (W11 G).card := by
  have ex : ∀ v, ∃ u, v ∈ {v ∈ Cn G | (mm G v, qq G v) = (4, 0)} → u ∈ W11 G ∧ Partner G v u := by
    intro v
    by_cases h : v ∈ {v ∈ Cn G | (mm G v, qq G v) = (4, 0)}
    swap
    · exact ⟨v, fun h' => absurd h' h⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    have h1 := mem_Cn.1 h1
    obtain ⟨m4, q0⟩ := Prod.mk.inj h2
    have t := WeightedWinners.Sys.mm_three S v
    have l : nb G (Lo G) v ≤ 3 := by
      have := WeightedWinners.Bows.loose_le S v
      unfold nb Lo; convert this
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < nb G (Wing G) v by omega)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
    have a := mem_partners.1 a
    have k := WeightedWinners.Bows.pair S a
    have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm a), h1⟩⟩
    have := qq_le (G := G) u
    have := b.2
    unfold kk at k
    exact ⟨u, fun _ => ⟨Finset.mem_filter.2 ⟨mem_Wn.2 b, by omega, by omega⟩, a⟩⟩
  choose f hf using ex
  refine Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1) fun v hv w hw e => ?_
  obtain ⟨a, b⟩ := hf v hv
  obtain ⟨-, d⟩ := hf w hw
  have q1 : qq G (f v) = 1 := (Finset.mem_filter.1 a).2.2
  have hv := mem_Cn.1 (Finset.mem_filter.1 hv).1
  have hw := mem_Cn.1 (Finset.mem_filter.1 hw).1
  exact Finset.card_le_one.1 (le_of_eq q1) v (Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm b), hv⟩) w
    (Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm (e ▸ d)), hw⟩)

/-- **Two centres have one common normal**: `b + t + r ≤ 6`, `t` the wings' centre neighbours, `r` the loose rays with two. -/
theorem normals : ∑ v ∈ Cn G, qq G v + 2 * ∑ v ∈ Wn G, qq G v + 2 * {v ∈ Ln G | 2 ≤ qq G v}.card ≤ 12 := by
  obtain ⟨p1, -, p3, -⟩ := pathsTheorem G x S.emb S.flat
  have h4 : numShared G = 4 := WeightedWinners.Sys.card_C S
  rw [h4] at p3
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsShared G), WeightedWinners.Sys.sum_private S] at p3
  have a1 : ((∑ v ∈ Cn G, qq G v : ℕ) : ℤ) ≤ ∑ v with IsShared G v,
      ((sharedNbrs G v : ℤ) * (sharedNbrs G v - 1) + if IsShared G v then (qq G v : ℤ) else 0) := by
    push_cast
    refine Finset.sum_le_sum fun v hv => ?_
    rw [ite_eq_left (Finset.mem_filter.1 hv).2]
    have : 0 ≤ (sharedNbrs G v : ℤ) * (sharedNbrs G v - 1) := by
      rcases Nat.eq_zero_or_pos (sharedNbrs G v) with h | h
      · rw [h]; simp
      · exact mul_nonneg (by positivity) (by omega)
    linarith
  have a2 : ((2 * ∑ v ∈ Wn G, qq G v : ℕ) : ℤ) ≤ ∑ v ∈ Wn G,
      ((sharedNbrs G v : ℤ) * (sharedNbrs G v - 1) + if IsShared G v then (qq G v : ℤ) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨b, c⟩ := mem_Wn.1 hv
    rw [ite_eq_right b, p1, c]
    push_cast
    have : 0 ≤ (qq G v : ℤ) * (qq G v - 1) := by
      rcases Nat.eq_zero_or_pos (qq G v) with h | h
      · rw [h]; simp
      · exact mul_nonneg (by positivity) (by omega)
    nlinarith
  have a3 : ((2 * {v ∈ Ln G | 2 ≤ qq G v}.card : ℕ) : ℤ) ≤ ∑ v ∈ Ln G,
      ((sharedNbrs G v : ℤ) * (sharedNbrs G v - 1) + if IsShared G v then (qq G v : ℤ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨b, c⟩ := mem_Ln.1 hv
    rw [ite_eq_right b, p1, c]
    push_cast
    split_ifs with h
    · have : (2 : ℤ) ≤ qq G v := by exact_mod_cast h
      nlinarith
    · rcases Nat.eq_zero_or_pos (qq G v) with h | h
      · rw [h]; simp
      · have := mul_nonneg (show (0:ℤ) ≤ qq G v by positivity) (show (0:ℤ) ≤ qq G v - 1 by omega)
        linarith
  have : ((∑ v ∈ Cn G, qq G v + 2 * ∑ v ∈ Wn G, qq G v + 2 * {v ∈ Ln G | 2 ≤ qq G v}.card : ℕ) : ℤ) ≤ 12 := by
    rw [Nat.cast_add, Nat.cast_add]
    have e : ((4 : ℕ) : ℤ) * (((4 : ℕ) : ℤ) - 1) = 12 := by norm_num
    rw [e] at p3
    linarith
  exact_mod_cast this

/-- The sums of `m` and `q` over the three classes. -/
theorem sums : ∃ c : ℕ,
    ∑ v ∈ Cn G, mm G v + (∑ v ∈ Wn G, mm G v + ∑ v ∈ Ln G, mm G v) = 2 * numExtra G ∧
    ∑ v ∈ Cn G, mm G v = ∑ v ∈ Cn G, qq G v + ∑ v ∈ Wn G, qq G v + ∑ v ∈ Ln G, qq G v ∧
    ∑ v ∈ Ln G, mm G v ≤ ∑ v ∈ Ln G, qq G v + c + 6 ∧ c + 2 * ∑ v ∈ Ln G, qq G v ≤ 24 := by
  have y1 : ∑ v ∈ Ln G, qq G v = ∑ v ∈ Cn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (IsShared G)
  refine ⟨∑ v ∈ Wn G, nb G (Lo G) v, ?_, ?_, ?_, ?_⟩
  · have tot := WeightedWinners.Bows.sum_mm_split S
    rw [WeightedWinners.Sys.sum_private S] at tot
    exact tot
  · have y2 : ∑ v ∈ Wn G, qq G v = ∑ v ∈ Cn G, nb G (Wing G) v := sum_ends (G := G) (Wing G) (IsShared G)
    rw [Finset.sum_congr rfl fun v _ => WeightedWinners.Sys.mm_three S v, Finset.sum_add_distrib, Finset.sum_add_distrib, y1, y2]
  · have y3 : ∑ v ∈ Ln G, nb G (Wing G) v = ∑ v ∈ Wn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (Wing G)
    have := CentreDegrees.ll_le S
    rw [Finset.sum_congr rfl fun v _ => WeightedWinners.Sys.mm_three S v, Finset.sum_add_distrib, Finset.sum_add_distrib, y3]
    omega
  · rw [y1]; exact WeightedWinners.Sys.loose_total S

/-- The number of high ends (`k ≥ 4`) of extra pairs of private rays is at most the number of these pairs. -/
theorem high_ends : 2 * ∑ v with ¬IsShared G v ∧ 4 ≤ kk G v, (mm G v - qq G v) ≤ ∑ v with ¬IsShared G v, (mm G v - qq G v) := by
  have pe : ∀ v, {u ∈ partners G v | ¬IsShared G u}.card = mm G v - qq G v := fun v => by
    have := card_not (partners G v) (IsShared G); unfold mm qq; omega
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ ¬IsShared G v ∧ 4 ≤ kk G v := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : V → Prop, ∀ v, Q v ↔ ¬IsShared G v ∧ ¬4 ≤ kk G v := ⟨_, fun _ => Iff.rfl⟩
  have h := sum_ends (G := G) P Q
  have h1 : ∑ v with ¬IsShared G v ∧ 4 ≤ kk G v, (mm G v - qq G v) ≤ ∑ v with P v, {u ∈ partners G v | Q u}.card := by
    rw [show Finset.univ.filter P = Finset.univ.filter fun v => ¬IsShared G v ∧ 4 ≤ kk G v by ext; simp [hP]]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← pe]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
    have := WeightedWinners.Bows.pair S (mem_partners.1 a)
    have := (Finset.mem_filter.1 hv).2.2
    exact Finset.mem_filter.2 ⟨a, (hQ u).2 ⟨b, by omega⟩⟩
  have h2 : ∑ v with Q v, {u ∈ partners G v | P u}.card ≤ ∑ v with ¬IsShared G v ∧ ¬4 ≤ kk G v, (mm G v - qq G v) := by
    rw [show Finset.univ.filter Q = Finset.univ.filter fun v => ¬IsShared G v ∧ ¬4 ≤ kk G v by ext; simp [hQ]]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← pe]
    exact Finset.card_le_card fun u hu => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨a, ((hP u).1 b).1⟩
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v => ¬IsShared G v) (fun v => 4 ≤ kk G v)
    (fun v => mm G v - qq G v)
  rw [Finset.filter_filter, Finset.filter_filter] at h3
  have h := h1.trans (h.le.trans h2)
  generalize ∑ v with ¬IsShared G v ∧ 4 ≤ kk G v, (mm G v - qq G v) = a at *
  generalize ∑ v with ¬IsShared G v ∧ ¬4 ≤ kk G v, (mm G v - qq G v) = b at *
  generalize ∑ v with ¬IsShared G v, (mm G v - qq G v) = c at *
  omega

end

/-! ### The final count -/

/-- What the average leaves (section 3): the centres are of the types 30, 40, 31 and 21, all private rays have `m ≥ 2`
except wings of type 11, and `E ≥ 37`. -/
structure Left (G : SimpleGraph V) : Prop where
  few : nn G 0 0 = 0 ∧ nn G 1 0 = 0 ∧ nn G 1 1 = 0 ∧ nn G 2 0 = 0 ∧ nn G 2 2 = 0
  same : nn G 2 1 = nn G 3 1
  low : ∀ v, ¬IsShared G v → 2 ≤ mm G v ∨ v ∈ W11 G
  num : numExtra G = 37 ∧ nn G 3 1 = 0 ∨ numExtra G = 38 ∧ nn G 3 1 ≤ 1

/-- **Section 3.**  `hT` is inequality (3) with the tables. -/
theorem left_of (S : Sys G x)
    (hT : 2 * (10 : ℤ) ^ 7 ≤ 2 * (∑ v ∈ Cn G, capC (mm G v) (qq G v) + ∑ v ∈ Wn G, capW (mm G v) (qq G v)
        + ∑ v ∈ Ln G, capL (mm G v) (qq G v))
      + 10752 * (102 - 2 * numExtra G - 2 * (∑ v ∈ Cn G, mm G v : ℕ) - (∑ v ∈ Cn G, qq G v : ℕ)) + 2 * 58212) : Left G := by
  have hk := hkC S
  have c4 : (Cn G).card = 4 := WeightedWinners.Sys.card_C S
  have e38 := le_38 S
  have hm := mates_of_high S
  have h40 := n40_le S
  have hn := normals S
  obtain ⟨c, s1, s2, s3, s4⟩ := sums S
  have tC := sum_types hk capC
  have tM := sum_types hk fun m _ => m
  have tQ := sum_types hk fun _ q => q
  have t1 := sum_types hk fun _ _ => 1
  rw [Finset.sum_const, smul_eq_mul, mul_one, c4] at t1
  obtain ⟨b, hb⟩ : ∃ b, ∑ v ∈ Cn G, qq G v = 2 * b := even_ends (G := G) (IsShared G)
  rw [hb] at tQ
  -- the lack
  set dW := ∑ v ∈ Wn G, (2 - mm G v) with hdW
  set dL := ∑ v ∈ Ln G, (2 - mm G v) with hdL
  have tW : ∑ v ∈ Wn G, capW (mm G v) (qq G v) = 16 * 199800 + 28500 * (∑ v ∈ Wn G, mm G v : ℕ)
      + 89850 * (∑ v ∈ Wn G, qq G v : ℕ) - 95000 * (dW : ℤ) := by
    have : (Wn G).card = 16 := WeightedWinners.Sys.card_W S
    rw [hdW]
    unfold capW
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, this]
    push_cast; ring
  have tL : ∑ v ∈ Ln G, capL (mm G v) (qq G v) = 9 * 213650 + 41050 * (∑ v ∈ Ln G, mm G v : ℕ)
      + 93500 * (∑ v ∈ Ln G, qq G v : ℕ) - 95000 * (dL : ℤ) := by
    have : (Ln G).card = 9 := WeightedWinners.Sys.card_L S
    rw [hdL]
    unfold capL
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, this]
    push_cast; ring
  have d11 : (W11 G).card ≤ dW := by
    rw [hdW, W11, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with h <;> omega
  rw [tC, tW, tL] at hT
  norm_num [capC] at hT tM tQ t1
  clear_value dW dL
  have red : 0 ≤ 46248 * ((numExtra G : ℤ) - 36) - 5782 - 532710 * nn G 0 0 - 301596 * nn G 1 0 - 272372 * nn G 1 1
      - 99898 * nn G 2 0 - 76774 * nn G 2 1 - 31450 * nn G 2 2 + 32774 * nn G 3 1 + 92998 * nn G 4 0
      - 95000 * ((dW : ℤ) + dL) := by
    zify at t1 tM tQ hn s1 s2 s3 s4
    linarith
  have key : dW + dL = nn G 4 0 ∧ (nn G 0 0 = 0 ∧ nn G 1 0 = 0 ∧ nn G 1 1 = 0 ∧ nn G 2 0 = 0 ∧ nn G 2 2 = 0) ∧
      nn G 2 1 = nn G 3 1 ∧ (numExtra G = 37 ∧ nn G 3 1 = 0 ∨ numExtra G = 38 ∧ nn G 3 1 ≤ 1) := by
    clear hT tM tW tL hn s1 s2 s3 s4 tC hdW hdL
    generalize nn G 0 0 = n00 at *; generalize nn G 1 0 = n10 at *; generalize nn G 1 1 = n11 at *
    generalize nn G 2 0 = n20 at *; generalize nn G 2 1 = n21 at *; generalize nn G 2 2 = n22 at *
    generalize nn G 3 0 = n30 at *; generalize nn G 3 1 = n31 at *; generalize nn G 4 0 = n40 at *
    have hd : n40 ≤ dW + dL := by omega
    have z1 : n00 = 0 := by omega
    have z2 : n10 = 0 := by omega
    have z3 : n11 = 0 := by omega
    have z4 : n20 = 0 := by omega
    have z5 : n22 = 0 := by omega
    subst z1 z2 z3 z4 z5
    have z6 : n21 = n31 := by omega
    subst z6
    exact ⟨by omega, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, by omega⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨k2, k3, fun v hv => ?_, k4⟩
  have e1 : dW = (W11 G).card := by omega
  have e2 : dL = 0 := by omega
  have z := WeightedWinners.Bows.zz_private S hv
  by_cases hz : zz G v = 1
  · by_contra hn
    push Not at hn
    obtain ⟨n1, n2⟩ := hn
    have hvW : v ∈ Wn G := mem_Wn.2 ⟨hv, hz⟩
    have : (W11 G).card < dW := by
      rw [hdW, W11, Finset.card_filter]
      refine Finset.sum_lt_sum (fun u _ => by split_ifs <;> omega) ⟨v, hvW, ?_⟩
      rw [ite_eq_right fun h => n2 (Finset.mem_filter.2 ⟨hvW, h⟩)]; omega
    omega
  · left
    have := (Finset.sum_eq_zero_iff.1 (hdL ▸ e2)) v (mem_Ln.2 ⟨hv, by omega⟩)
    omega

/-- **Section 4.** -/
theorem not_left (S : Sys G x) (L : Left G) : False := by
  have hk := hkC S
  have c4 : (Cn G).card = 4 := WeightedWinners.Sys.card_C S
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, low, hE⟩ := L
  -- every centre has `k ≥ 3`
  have k3 : ∀ u, IsShared G u → 3 ≤ kk G u := by
    intro u hu
    by_contra hn
    push Not at hn
    have h1 := qq_le (G := G) u
    have h2 := centre_k S hu
    unfold kk at hn
    have m3 : mm G u ≤ 2 := by omega
    have q3 : qq G u ≤ 2 := by omega
    have no : ∀ m q, nn G m q = 0 → ¬(mm G u = m ∧ qq G u = q) := fun m q h ⟨h1, h2⟩ => (nn_pos hu h1 h2).ne' h
    have := no _ _ a1; have := no _ _ a2; have := no _ _ a3; have := no _ _ a4
    omega
  -- no private ray has `k = 5`
  have k4 : ∀ v, ¬IsShared G v → kk G v ≤ 4 := by
    intro v hv
    by_contra hn
    push Not at hn
    have k5 := kk_priv' S hv
    have hp : ∀ u ∈ partners G v, ¬IsShared G u ∧ zz G u = 0 := by
      intro u hu
      have p := WeightedWinners.Bows.pair S (mem_partners.1 hu)
      have hs : ¬IsShared G u := fun hs => by have := k3 u hs; omega
      refine ⟨hs, ?_⟩
      rcases low u hs with h | h
      · unfold kk at *; omega
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h
        have := (mem_Wn.1 h1).2
        unfold kk at *; omega
    have q0 : qq G v = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu => (hp u hu).1)
    have e : ({u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}).card = mm G v := by
      unfold mm; rw [Finset.filter_true_of_mem hp]
    have l3 := WeightedWinners.Bows.loose_le S v
    have z := WeightedWinners.Bows.zz_private S hv
    unfold kk at *; omega
  have h11 := n40_le S
  have hn := normals S
  obtain ⟨c, s1, s2, s3, s4⟩ := sums S
  have tM := sum_types hk fun m _ => m
  have tQ := sum_types hk fun _ q => q
  have t1 := sum_types hk fun _ _ => 1
  rw [Finset.sum_const, smul_eq_mul, mul_one, c4] at t1
  have hh := high_ends S
  rw [← Finset.filter_filter, Finset.sum_filter (p := fun v => 4 ≤ kk G v), WeightedWinners.Sys.sum_private S,
    WeightedWinners.Sys.sum_private S] at hh
  have q1 : ∑ v ∈ Wn G, (mm G v - qq G v) + ∑ v ∈ Wn G, qq G v = ∑ v ∈ Wn G, mm G v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by have := qq_le (G := G) v; omega
  have q2 : ∑ v ∈ Ln G, (mm G v - qq G v) + ∑ v ∈ Ln G, qq G v = ∑ v ∈ Ln G, mm G v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by have := qq_le (G := G) v; omega
  -- the high ends at the wings
  have hW : 3 * ∑ v ∈ Wn G, mm G v + ∑ v ∈ Wn G, qq G v + 2 * (W11 G).card ≤
      ∑ v ∈ Wn G, (if 4 ≤ kk G v then mm G v - qq G v else 0) + 6 * 16 := by
    have : (Wn G).card = 16 := WeightedWinners.Sys.card_W S
    rw [W11, Finset.card_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← this,
      mul_comm 6, ← smul_eq_mul (Wn G).card, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨b, z⟩ := mem_Wn.1 hv
    have k := k4 v b
    have q := qq_le (G := G) v
    have m := low v b
    have m : 2 ≤ mm G v ∨ mm G v = 1 ∧ qq G v = 1 := m.imp id fun h => (Finset.mem_filter.1 (show v ∈ (Wn G).filter _ from h)).2
    unfold kk at *
    split_ifs <;> omega
  have hL : 2 * ∑ v ∈ Ln G, mm G v + 2 * ∑ v ∈ Ln G, qq G v ≤
      ∑ v ∈ Ln G, (if 4 ≤ kk G v then mm G v - qq G v else 0) + 2 * {v ∈ Ln G | 2 ≤ qq G v}.card + 6 * 9 := by
    have : (Ln G).card = 9 := WeightedWinners.Sys.card_L S
    rw [Finset.card_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← this, mul_comm 6, ← smul_eq_mul (Ln G).card, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨b, z⟩ := mem_Ln.1 hv
    have k := k4 v b
    have q := qq_le (G := G) v
    have m : 2 ≤ mm G v := (low v b).resolve_right fun h => by
      have := (mem_Wn.1 (Finset.mem_filter.1 h).1).2; omega
    unfold kk at *
    split_ifs <;> omega
  norm_num at tM tQ t1
  omega

end FourTiesColour
