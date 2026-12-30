import PromotedCentres.Gain

/-!
# The count at 34 extra right angles  (math-model 043, sections 3 and 4)

`at_33`: all centres have three private extra neighbours; `at_23`: one centre has two.
-/

open Classical TriangleRules

namespace PromotedCentres

open EndPrices WeightedWinners
open ThreeLoose (numExtra)
open CentreDegrees (cen twoCC lack Deg)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

section
variable (S : Sys G x)
include S

/-- **The savings of the pairs are part of the savings of the wings.** -/
lemma save_le (c : V → V) (hc : ∀ X v, IsShared G X → v ∈ mates G X → c v = X) :
    ∑ p ∈ (Cn G).offDiag, TG G x p.1 p.2 ≤ ∑ v ∈ Wn G, ∑ u ∈ partners G v, Gn G x (c v) u := by
  let A : V × V → Finset (V × V) := fun p => RR G p.1 p.2 ∪ (Arr G p.1 p.2) ×ˢ {p.2}
  have mA : ∀ p ∈ (Cn G).offDiag, ∀ z ∈ A p, z.1 ∈ mates G p.1 ∧ z.2 ∈ insert p.2 (mates G p.2) ∧ Partner G z.1 z.2 := by
    rintro ⟨X, Y⟩ hp ⟨v, u⟩ hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨h1, h2, h3⟩ := mem_RR.1 hz
      exact ⟨h1, Finset.mem_insert_of_mem h2, h3⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz
      obtain rfl : u = Y := by simpa using h2
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      exact ⟨h3, Finset.mem_insert_self _ _, h4⟩
  have e : ∀ p ∈ (Cn G).offDiag, TG G x p.1 p.2 = ∑ z ∈ A p, Gn G x (c z.1) z.2 := by
    rintro ⟨X, Y⟩ hp
    obtain ⟨hX, hY, hne⟩ := Finset.mem_offDiag.1 hp
    have hX := mem_Cn.1 hX; have hY := mem_Cn.1 hY
    rw [Finset.sum_union, Finset.sum_product]
    · unfold TG
      refine congr_arg₂ _ (Finset.sum_congr rfl fun z hz => ?_) (Finset.sum_congr rfl fun z hz => ?_)
      · rw [hc X z.1 hX (mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from hz)).1]
      · rw [Finset.sum_singleton, hc X z hX (Finset.mem_filter.1 hz).1]
    · refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      have h1 := (mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from h1)).2.1
      have h2 : z.2 = Y := by simpa using (Finset.mem_product.1 h2).2
      rw [h2] at h1
      exact (mem_mates.1 h1).1.ne rfl
  rw [Finset.sum_congr rfl e, ← Finset.sum_biUnion, Finset.sum_sigma']
  · have i : ∑ q ∈ (Wn G).sigma (fun v => partners G v), Gn G x (c q.1) q.2 =
        ∑ z ∈ ((Wn G).sigma fun v => partners G v).image (fun q => (q.1, q.2)), Gn G x (c z.1) z.2 := by
      rw [Finset.sum_image]
      rintro ⟨p1, p2⟩ _ ⟨q1, q2⟩ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    rw [i]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => Gn_nonneg _ _
    obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨h1, h2, h3⟩ := mA p hp z hz
    refine Finset.mem_image.2 ⟨⟨z.1, z.2⟩, Finset.mem_sigma.2 ⟨mem_Wn.2 (WeightedWinners.Sys.wing_of S (mem_Cn.1 (Finset.mem_offDiag.1 hp).1) h1),
      mem_partners.2 h3⟩, rfl⟩
  · intro p hp q hq hne
    refine Finset.disjoint_left.2 fun z h1 h2 => hne ?_
    obtain ⟨a1, a2, -⟩ := mA p hp z h1
    obtain ⟨b1, b2, -⟩ := mA q hq z h2
    obtain ⟨p1, p2, -⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨q1, q2, -⟩ := Finset.mem_offDiag.1 hq
    obtain ⟨c1, c2⟩ := WeightedWinners.Sys.pair_unique S (mem_Cn.1 p1) (mem_Cn.1 p2) (mem_Cn.1 q1) (mem_Cn.1 q2) a1 a2 b1 b2
    exact Prod.ext c1 c2

/-- **The savings of all pairs.** -/
lemma save_total (P : Projection) {β : ℝ} (L0 : 14700 ≤ β) (L1 : β ≤ 30300) :
    40400 * ((∑ v ∈ Wn G, qq G v : ℕ) : ℝ) + β * (((∑ v ∈ Wn G, nb G (Wing G) v : ℕ) : ℝ) - 24) ≤
      ∑ p ∈ (Cn G).offDiag, TG G x p.1 p.2 := by
  have sw : ∀ (f : V → V → ℝ), ∑ p ∈ (Cn G).offDiag, f p.2 p.1 = ∑ p ∈ (Cn G).offDiag, f p.1 p.2 := fun f => by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_) fun _ _ => rfl
    · obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
    · obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 hp
      exact ⟨(p.2, p.1), Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, rfl⟩
  have key : ∀ p ∈ (Cn G).offDiag, 2 * (20200 * (((Arr G p.1 p.2).card : ℝ) + (Arr G p.2 p.1).card) +
      β * ((RR G p.1 p.2).card - 2)) ≤ TG G x p.1 p.2 + TG G x p.2 p.1 := by
    rintro ⟨X, Y⟩ hp
    obtain ⟨hX, hY, hne⟩ := Finset.mem_offDiag.1 hp
    have hX := mem_Cn.1 hX; have hY := mem_Cn.1 hY
    obtain ⟨w, u, H⟩ := WeightedWinners.Sys.two S hX hY hne
    exact save_pair P S.emb H (fun v hv => WeightedWinners.Sys.mate_private S hY hv)
      (fun v hv => WeightedWinners.Sys.mate_private S hX hv) hX hY L0 L1
  have s := Finset.sum_le_sum key
  have c12 : (Cn G).offDiag.card = 12 := by rw [Finset.offDiag_card, WeightedWinners.Sys.card_C S]
  have w1 := sw fun X Y => ((Arr G X Y).card : ℝ)
  have w3 := sw fun X Y => TG G x X Y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, c12, nsmul_eq_mul] at s
  rw [w1, w3] at s
  have a1 : ((∑ v ∈ Wn G, qq G v : ℕ) : ℝ) ≤ ∑ p ∈ (Cn G).offDiag, ((Arr G p.1 p.2).card : ℝ) := by
    exact_mod_cast WeightedWinners.Sys.wc_le S
  have a2 : ((∑ v ∈ Wn G, nb G (Wing G) v : ℕ) : ℝ) ≤ ∑ p ∈ (Cn G).offDiag, ((RR G p.1 p.2).card : ℝ) := by
    exact_mod_cast WeightedWinners.Sys.ww_le S
  have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ β)
  push_cast at *
  linarith

/-! ### Degrees -/

lemma two_le (hl : lack G = 0) {v : V} (hv : ¬IsShared G v) : 2 ≤ mm G v := by
  have := (Finset.sum_eq_zero_iff.1 hl) v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
  omega

/-- Many private neighbours with `k ≤ 2` are too many loose ones. -/
lemma low_loose (hl : lack G = 0) {v : V} (h5 : 5 ≤ kk G v) :
    mm G v ≤ qq G v + {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}.card := by
  have h := card_not (partners G v) (IsShared G)
  have : {u ∈ partners G v | ¬IsShared G u}.card ≤ {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}.card := by
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have := WeightedWinners.Bows.pair S (mem_partners.1 h1)
    have := two_le S hl h2
    exact Finset.mem_filter.2 ⟨h1, h2, by unfold kk at *; omega⟩
  unfold mm qq; omega

/-- The degrees of a wing; the second part if every centre has `k ≥ 3`. -/
lemma wing_deg (hl : lack G = 0) {v : V} (hv : Wing G v) :
    (mm G v = 2 ∨ mm G v = 3 ∧ qq G v ≤ 1) ∧
    ((∀ u, IsShared G u → 3 ≤ kk G u) → mm G v = 2 ∨ qq G v = 0) := by
  have m2 := two_le S hl hv.1
  have k5 := CentreDegrees.kk_private S hv.1
  have z := hv.2
  have l3 := WeightedWinners.Bows.loose_le S v
  have low : 5 ≤ kk G v → _ := fun h => low_loose S hl h
  refine ⟨?_, fun h3 => ?_⟩
  · unfold kk at *; omega
  · by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.2)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
    have := WeightedWinners.Bows.pair S (mem_partners.1 a)
    have := h3 u b
    unfold kk at *; omega

lemma loose_deg (hl : lack G = 0) (h3 : ({u | IsShared G u ∧ kk G u ≤ 2} : Finset V).card ≤ 1) {v : V} (hv : Lo G v) :
    mm G v = 2 ∨ mm G v = 3 ∧ qq G v ≤ 1 ∨ qq G v = 0 := by
  have m2 := two_le S hl hv.1
  have k5 := CentreDegrees.kk_private S hv.1
  have z := hv.2
  have l2 := CentreDegrees.Bows.loose_two S rfl hv.1 hv.2
  have low : 5 ≤ kk G v → _ := fun h => low_loose S hl h
  have q2 : 5 ≤ kk G v → qq G v ≤ 1 := fun h => by
    refine le_trans (Finset.card_le_card fun u hu => ?_) h3
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
    have := WeightedWinners.Bows.pair S (mem_partners.1 a)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, by omega⟩
  unfold kk at *; omega

/-- The sums over the wings and over the loose rays. -/
lemma counts (hl : lack G = 0) (h34 : numExtra G = 34) : ∃ c : ℕ,
    32 ≤ ∑ v ∈ Wn G, mm G v ∧ 18 ≤ ∑ v ∈ Ln G, mm G v ∧
    ∑ v ∈ Cn G, mm G v + (∑ v ∈ Wn G, mm G v + ∑ v ∈ Ln G, mm G v) = 68 ∧
    ∑ v ∈ Cn G, mm G v = twoCC G + ∑ v ∈ Wn G, qq G v + ∑ v ∈ Ln G, qq G v ∧
    ∑ v ∈ Wn G, mm G v = ∑ v ∈ Wn G, qq G v + ∑ v ∈ Wn G, nb G (Wing G) v + c ∧
    ∑ v ∈ Ln G, mm G v ≤ ∑ v ∈ Ln G, qq G v + c + 6 ∧ c + 2 * ∑ v ∈ Ln G, qq G v ≤ 24 := by
  refine ⟨∑ v ∈ Wn G, nb G (Lo G) v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.sum_le_sum fun v (hv : v ∈ Wn G) => two_le S hl (mem_Wn.1 hv).1
    rw [Finset.sum_const, WeightedWinners.Sys.card_W S] at this; exact this
  · have := Finset.sum_le_sum fun v (hv : v ∈ Ln G) => two_le S hl (mem_Ln.1 hv).1
    rw [Finset.sum_const, WeightedWinners.Sys.card_L S] at this; exact this
  · have tot := WeightedWinners.Bows.sum_mm_split S
    rw [WeightedWinners.Sys.sum_private S, h34] at tot
    exact tot
  · have y1 : ∑ v ∈ Ln G, qq G v = ∑ v ∈ Cn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (IsShared G)
    have y2 : ∑ v ∈ Wn G, qq G v = ∑ v ∈ Cn G, nb G (Wing G) v := sum_ends (G := G) (Wing G) (IsShared G)
    rw [Finset.sum_congr rfl fun v _ => WeightedWinners.Sys.mm_three S v, Finset.sum_add_distrib, Finset.sum_add_distrib, y1, y2]
    rfl
  · rw [Finset.sum_congr rfl fun v _ => WeightedWinners.Sys.mm_three S v, Finset.sum_add_distrib, Finset.sum_add_distrib]
  · have y3 : ∑ v ∈ Ln G, nb G (Wing G) v = ∑ v ∈ Wn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (Wing G)
    have := CentreDegrees.ll_le S
    rw [Finset.sum_congr rfl fun v _ => WeightedWinners.Sys.mm_three S v, Finset.sum_add_distrib, Finset.sum_add_distrib, y3]
    omega
  · have y1 : ∑ v ∈ Ln G, qq G v = ∑ v ∈ Cn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (IsShared G)
    rw [y1]; exact WeightedWinners.Sys.loose_total S

lemma split_cost : ∑ v, cost G x v = ∑ v ∈ Cn G, cost G x v + (∑ v ∈ Wn G, cost G x v + ∑ v ∈ Ln G, cost G x v) := by
  rw [← WeightedWinners.Sys.sum_private S, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsShared G)]; rfl

/-- A linear bound on every ray of a set. -/
lemma sum_lin {s : Finset V} {f g : V → ℝ} {a b c : ℝ} (h : ∀ v ∈ s, f v ≤ a + ((mm G v : ℝ) - 2) * b + c * qq G v - g v) :
    ∑ v ∈ s, f v ≤ a * s.card + b * ((∑ v ∈ s, mm G v : ℕ) - 2 * s.card) + c * (∑ v ∈ s, qq G v : ℕ) - ∑ v ∈ s, g v := by
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.sum_mul, nsmul_eq_mul]
  push_cast; ring

variable (A : Angular)
include A

lemma loose_sum (hl : lack G = 0) (h3 : ({u | IsShared G u ∧ kk G u ≤ 2} : Finset V).card ≤ 1) :
    ∑ v ∈ Ln G, cost G x v ≤ 27994320 + 262400 * ((∑ v ∈ Ln G, mm G v : ℕ) - 18) + 907180 * (∑ v ∈ Ln G, qq G v : ℕ) := by
  have := sum_lin S (s := Ln G) (f := cost G x) (g := fun _ => 0) (a := 3110480) (b := 262400) (c := 907180) fun v hv => by
    have hv := mem_Ln.1 hv
    obtain ⟨e, f, H, he⟩ := home S hv.1
    have := cost_loose S A H (fun h => by have := he.1 h; have := hv.2; omega) (loose_deg S hl h3 hv)
    linarith
  rw [WeightedWinners.Sys.card_L S, Finset.sum_const_zero] at this
  push_cast at *; linarith

/-- **All centres of type `(3, 0)`.** -/
theorem at_33 (P : Projection) (hl : lack G = 0) (h34 : numExtra G = 34) (hC : ∀ v, IsShared G v → mm G v = 3)
    (h0 : twoCC G = 0) : False := by
  have q0 : ∀ v ∈ Cn G, qq G v = 0 := fun v hv => Finset.sum_eq_zero_iff.1 h0 v hv
  have k3 : ∀ u, IsShared G u → 3 ≤ kk G u := fun u hu => by have := hC u hu; unfold kk; omega
  obtain ⟨n, c1, c2, c3, c4, c5, c6, c7⟩ := counts S hl h34
  have tc := CentreDegrees.tie_counts S
  rw [h0] at c4 tc
  have cC : ∑ v ∈ Cn G, mm G v = 12 := by
    rw [Finset.sum_congr rfl fun v hv => hC v (mem_Cn.1 hv), Finset.sum_const, WeightedWinners.Sys.card_C S]; rfl
  have bC : ∑ v ∈ Cn G, cost G x v ≤ 4 * 4498750 := by
    refine (Finset.sum_le_card_nsmul _ _ 4498750 fun v hv => ?_).trans (by rw [WeightedWinners.Sys.card_C S]; norm_num)
    have h3 := hC v (mem_Cn.1 hv)
    have := cost_centre S A (mem_Cn.1 hv) (Or.inr h3) (by rw [q0 v hv]; norm_num)
    rw [if_neg (by omega), q0 v hv] at this; push_cast at this; linarith
  have bL := loose_sum S A hl (by
    rw [Finset.card_eq_zero.2]; · norm_num
    refine Finset.filter_eq_empty_iff.2 fun v _ h => ?_
    have := k3 v h.1; omega)
  -- the centre of a wing
  have : ∀ v, ∃ X, ∀ X', IsShared G X' → v ∈ mates G X' → X = X' := fun v => by
    by_cases h : ∃ X, IsShared G X ∧ v ∈ mates G X
    · obtain ⟨X, a, b⟩ := h
      exact ⟨X, fun X' a' b' => WeightedWinners.Sys.mate_unique S a a' b b'⟩
    · exact ⟨v, fun X' a b => absurd ⟨X', a, b⟩ h⟩
  choose c hc using this
  have hc' : ∀ X v, IsShared G X → v ∈ mates G X → c v = X := fun X v a b => hc v X a b
  have bW := sum_lin S (s := Wn G) (f := cost G x) (g := fun v => ∑ u ∈ partners G v, Gn G x (c v) u) (a := 2624180) (b := 235620)
    (c := 843820) fun v hv => by
      have hv := mem_Wn.1 hv
      obtain ⟨e, f, H, he⟩ := home S hv.1
      have se := he.2 hv.2
      obtain ⟨d1, d2⟩ := wing_deg S hl hv
      have := (cost_wing S A H se d1).2 (d2 k3)
      rwa [hc' e v se (mem_mates.2 ⟨H.ve.symm, _, H.mem, by simp, by simp⟩)]
  have sv := save_le S c hc'
  have s1 := save_total S P (β := 14700) le_rfl (by norm_num)
  have s2 := save_total S P (β := 30300) (by norm_num) le_rfl
  have tot := cost_total S
  rw [split_cost S] at tot
  rw [WeightedWinners.Sys.card_W S] at bW
  generalize ∑ v ∈ Wn G, mm G v = MW at *
  generalize ∑ v ∈ Ln G, mm G v = ML at *
  generalize ∑ v ∈ Wn G, qq G v = QW at *
  generalize ∑ v ∈ Ln G, qq G v = QL at *
  generalize ∑ v ∈ Wn G, nb G (Wing G) v = WW at *
  rw [cC] at c3 c4
  have r1 : (10:ℝ) ^ 8 ≤ 4 * 4498750 + 27994320 + 262400 * ((ML : ℝ) - 18) + 907180 * QL + 2624180 * 16 +
      235620 * ((MW : ℝ) - 32) + 843820 * QW - (40400 * QW + 14700 * ((WW : ℝ) - 24)) := by push_cast at *; linarith
  have r2 : (10:ℝ) ^ 8 ≤ 4 * 4498750 + 27994320 + 262400 * ((ML : ℝ) - 18) + 907180 * QL + 2624180 * 16 +
      235620 * ((MW : ℝ) - 32) + 843820 * QW - (40400 * QW + 30300 * ((WW : ℝ) - 24)) := by push_cast at *; linarith
  have r1 : (10:ℤ) ^ 8 ≤ 4 * 4498750 + 27994320 + 262400 * ((ML : ℤ) - 18) + 907180 * QL + 2624180 * 16 +
      235620 * ((MW : ℤ) - 32) + 843820 * QW - (40400 * QW + 14700 * ((WW : ℤ) - 24)) := by exact_mod_cast r1
  have r2 : (10:ℤ) ^ 8 ≤ 4 * 4498750 + 27994320 + 262400 * ((ML : ℤ) - 18) + 907180 * QL + 2624180 * 16 +
      235620 * ((MW : ℤ) - 32) + 843820 * QW - (40400 * QW + 30300 * ((WW : ℤ) - 24)) := by exact_mod_cast r2
  have m1 : MW ≤ 38 := by omega
  interval_cases MW <;> omega

/-- **One centre with two extra neighbours**, three with three. -/
theorem at_23 (hl : lack G = 0) (h34 : numExtra G = 34) (hD : Deg G 1 3 0) (h0 : twoCC G ≤ 2) : False := by
  have cc : ({v ∈ Cn G | mm G v = 2}).card = 1 := by
    rw [← hD.1]; unfold cen Cn; rw [Finset.filter_filter]
  have c3 : ({v ∈ Cn G | mm G v = 3}).card = 3 := by
    have := hD.2.1; unfold cen at this; unfold Cn; rw [Finset.filter_filter]; exact this
  have hC : ∀ v ∈ Cn G, mm G v = 2 ∨ mm G v = 3 := by
    have : ({v ∈ Cn G | mm G v = 2} ∪ {v ∈ Cn G | mm G v = 3}) = Cn G := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      rw [Finset.card_union_of_disjoint, cc, c3, WeightedWinners.Sys.card_C S]
      refine Finset.disjoint_left.2 fun v a b => ?_
      have := (Finset.mem_filter.1 a).2; have := (Finset.mem_filter.1 b).2; omega
    intro v hv
    rw [← this] at hv
    rcases Finset.mem_union.1 hv with h | h
    · exact Or.inl (Finset.mem_filter.1 h).2
    · exact Or.inr (Finset.mem_filter.1 h).2
  have q1 : ∀ v ∈ Cn G, qq G v ≤ 1 := by
    intro v hv
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < qq G v by omega)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hu
    have pu := mem_partners.1 a
    have : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm pu), mem_Cn.1 hv⟩⟩
    have s := Finset.sum_le_sum_of_subset (f := fun v => qq G v) (show {v, u} ⊆ Cn G by
      intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl); exacts [hv, mem_Cn.2 b])
    rw [Finset.sum_pair pu.1.ne] at s
    have : ∑ v ∈ Cn G, qq G v = twoCC G := rfl
    omega
  have k1 : ({u | IsShared G u ∧ kk G u ≤ 2} : Finset V).card ≤ 1 := by
    rw [← cc]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hv
    have := hC v (mem_Cn.2 a)
    exact Finset.mem_filter.2 ⟨mem_Cn.2 a, by unfold kk at b; omega⟩
  have bC : ∑ v ∈ Cn G, cost G x v ≤ 3972300 + 3 * 4498750 + 1183350 * (twoCC G : ℝ) := by
    refine (Finset.sum_le_sum fun v hv => cost_centre S A (mem_Cn.1 hv) (hC v hv) (q1 v hv)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const, cc, ← Finset.mul_sum]
    have : ({v ∈ Cn G | ¬mm G v = 2}).card = 3 := by
      rw [← c3]; congr 1
      refine Finset.filter_congr fun v hv => ?_
      have := hC v hv; omega
    rw [this]
    have : ((∑ v ∈ Cn G, qq G v : ℕ) : ℝ) = twoCC G := rfl
    push_cast at this; rw [this]; norm_num
  have bL := loose_sum S A hl k1
  obtain ⟨n, c1, c2, c4, c5, c6, c7, c8⟩ := counts S hl h34
  have cC : ∑ v ∈ Cn G, mm G v = 11 := by
    have : ∀ v ∈ Cn G, mm G v = if mm G v = 2 then 2 else 3 := fun v hv => by
      rcases hC v hv with h | h <;> simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const, Finset.sum_const, cc]
    have : ({v ∈ Cn G | ¬mm G v = 2}).card = 3 := by
      rw [← c3]; congr 1
      refine Finset.filter_congr fun v hv => ?_
      have := hC v hv; omega
    rw [this]; rfl
  have bW := sum_lin S (s := Wn G) (f := cost G x) (g := fun _ => 0) (a := 2624180) (b := 195220)
    (c := 843820) fun v hv => by
      have hv := mem_Wn.1 hv
      obtain ⟨e, f, H, he⟩ := home S hv.1
      have := (cost_wing S A H (he.2 hv.2) (wing_deg S hl hv).1).1
      linarith
  rw [WeightedWinners.Sys.card_W S, Finset.sum_const_zero] at bW
  have tot := cost_total S
  rw [split_cost S] at tot
  generalize ∑ v ∈ Wn G, mm G v = MW at *
  generalize ∑ v ∈ Ln G, mm G v = ML at *
  generalize ∑ v ∈ Wn G, qq G v = QW at *
  generalize ∑ v ∈ Ln G, qq G v = QL at *
  rw [cC] at c4 c5
  have e1 : (MW : ℝ) + ML = 57 := by exact_mod_cast (show MW + ML = 57 by omega)
  have e2 : (twoCC G : ℝ) + QW + QL = 11 := by exact_mod_cast c5.symm
  have e3 : (twoCC G : ℝ) ≤ 2 := by exact_mod_cast h0
  have e4 : (32 : ℝ) ≤ MW := by exact_mod_cast c1
  have e5 : (0 : ℝ) ≤ QW := Nat.cast_nonneg _
  push_cast at *
  linarith

/-- **34 is impossible.** -/
theorem no_34 (P : Projection) : numExtra G ≠ 34 := fun h34 => by
  have f := CentreDegrees.firstCount _ x S
  have t := (f.table (by omega)).resolve_right (CentreDegrees.secondStep _ x S)
  obtain ⟨hl, ⟨hD, h0⟩ | ⟨hD, h0⟩⟩ := t.at34 h34
  · exact at_23 S A hl h34 hD h0
  · refine at_33 S A P hl h34 (fun v hv => ?_) h0
    have : ({v ∈ Cn G | mm G v = 3}) = Cn G := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      rw [WeightedWinners.Sys.card_C S, ← hD.2.1]; unfold cen Cn; rw [Finset.filter_filter]
    have hv := mem_Cn.2 hv
    rw [← this] at hv
    exact (Finset.mem_filter.1 hv).2

end

/-- **The main theorem from the two tables.** -/
theorem thirtyFive_of (A : Angular) (P : Projection) : ThirtyFiveGraph := fun G x S => by
  have h := WeightedWinners.Sys.thirtyFour S
  have := no_34 S A P
  omega

end PromotedCentres
