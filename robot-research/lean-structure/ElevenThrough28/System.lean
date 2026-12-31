import ElevenThrough28.Lab
import ElevenThrough28.Statement

/-!
# A numbered system satisfies `Valid`
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines
open SharedWinner (basesAt)
open ThreeLoose (numExtra)
open EndpointCaps (Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

local notation "𝔾" => orthGraph x

/-- `P` of the row `(m, q)` in a list of rows. -/
def look : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: l, m, q => if r.1 = m ∧ r.2.1 = q then r.2.2 else look l m q

theorem Flat11.of (S : Covered11 x) : ManyMates.Flat11 x := ⟨S.ks, S.flat, S.eleven⟩

/-- `Tri`: a base of three centres. -/
theorem tri_iff (S : Covered11 x) (L : Lab x es B ct) {c : ℕ} (hc : c ∈ es) : ManyMates.Tri x (ct c) ↔ deg es (c / 11) = 3 ∨ deg es (c % 11) = 3 := by
  obtain ⟨h1, h2, h3⟩ := L.lt hc
  obtain ⟨m1, m2⟩ := L.ct_mem c hc
  rw [L.deg_three S.square S.flat h1, L.deg_three S.square S.flat h2]
  constructor
  · rintro ⟨t, ht, hv, hall⟩
    rcases L.base_ct S.flat hc ht hv with rfl | rfl
    exacts [Or.inl hall, Or.inr hall]
  · rintro (h | h)
    exacts [⟨_, L.mem _ h1, m1, h⟩, ⟨_, L.mem _ h2, m2, h⟩]

/-- The real numbers behind the table `rows`. -/
theorem rows_real {a b m q : ℕ} (hab : b ≤ a) (ha : a ≤ 2) (hq : q ≤ m) (hk : a + b + m + q ≤ 4) :
    (m, q, look (rows a b) m q) ∈ rows a b ∧
    (if a + b = 4 then (614000 : ℝ) else if a = 2 then ManyMates.capC 2 (a + b - 2) m q else if a + b = 2 then ManyMates.capC 1 1 m q else ManyMates.capC (a + b) 0 m q)
      + ((m : ℝ) - q) * MarkedComparisons.pay (a + b + m + q) - 60770 * m - 7925 * q - 44920 * (a + b) - 73990 * m - 36995 * q ≤ look (rows a b) m q := by
  have : m ≤ 4 := by omega
  have : q ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | (refine ⟨by decide, ?_⟩; norm_num [ManyMates.capC, MarkedComparisons.capC, MarkedComparisons.pay, rows, look])

/-- The value `P` of a centre in the budget. -/
noncomputable def Pv (x : V → E) (es : List ℕ) (ct : ℕ → V) (c : ℕ) : ℕ := look (rowsOf es c) (mm (orthGraph x) (ct c)) (qq (orthGraph x) (ct c))

theorem row_ok (S : Covered11 x) (L : Lab x es B ct) {c : ℕ} (hc : c ∈ es) :
    (mm 𝔾 (ct c), qq 𝔾 (ct c), Pv x es ct c) ∈ rowsOf es c ∧
    rw' x (ct c) - 44920 * zz 𝔾 (ct c) - 73990 * mm 𝔾 (ct c) - 36995 * qq 𝔾 (ct c) ≤ Pv x es ct c := by
  obtain ⟨h1, h2, h3⟩ := L.lt hc
  have hs := L.shared_ct hc
  have hk := S.rules.centre _ hs
  have hz := L.zz_eq S.square S.flat hc
  have hq := qq_le (G := 𝔾) (ct c)
  have ht := tri_iff S L hc
  have d1 := L.deg_le S.square S.flat h1
  have d2 := L.deg_le S.square S.flat h2
  obtain ⟨p1, p2⟩ := L.deg_pos hc
  unfold kk at hk
  unfold zc at hz
  unfold Pv rw' capW ManyMates.capV rowsOf
  simp only [ht]
  unfold kk
  rw [hz] at hk ⊢
  generalize deg es (c / 11) = a at *
  generalize deg es (c % 11) = b at *
  have key : ∀ a' b' : ℕ, b' ≤ a' → a' ≤ 2 → a - 1 + (b - 1) = a' + b' → (a = 3 ∨ b = 3 ↔ a' = 2) → a' + b' + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 4 →
      (mm 𝔾 (ct c), qq 𝔾 (ct c), look (rows a' b') (mm 𝔾 (ct c)) (qq 𝔾 (ct c))) ∈ rows a' b' ∧
      (if a - 1 + (b - 1) = 4 then (614000 : ℝ) else if a = 3 ∨ b = 3 then ManyMates.capC 2 (a - 1 + (b - 1) - 2) (mm 𝔾 (ct c)) (qq 𝔾 (ct c))
        else if a - 1 + (b - 1) = 2 then ManyMates.capC 1 1 (mm 𝔾 (ct c)) (qq 𝔾 (ct c)) else ManyMates.capC (a - 1 + (b - 1)) 0 (mm 𝔾 (ct c)) (qq 𝔾 (ct c)))
        + ((mm 𝔾 (ct c) : ℝ) - qq 𝔾 (ct c)) * MarkedComparisons.pay (a - 1 + (b - 1) + mm 𝔾 (ct c) + qq 𝔾 (ct c)) - 60770 * mm 𝔾 (ct c) - 7925 * qq 𝔾 (ct c)
        - 44920 * ((a - 1 + (b - 1) : ℕ) : ℝ) - 73990 * mm 𝔾 (ct c) - 36995 * qq 𝔾 (ct c) ≤ look (rows a' b') (mm 𝔾 (ct c)) (qq 𝔾 (ct c)) := by
    intro a' b' g1 g2 g3 g4 g5
    have h := rows_real g1 g2 hq g5
    rw [g3]
    simp only [g4]
    push_cast
    exact h
  by_cases hab : b - 1 ≤ a - 1
  · rw [ite_eq_left hab]
    exact key _ _ hab (by omega) rfl (by omega) hk
  · rw [ite_eq_right hab]
    exact key _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem su_real (es : List ℕ) (f : ℕ → ℕ) : ((su es f : ℕ) : ℝ) = (es.map fun c => (f c : ℝ)).sum := by
  induction es with
  | nil => simp [su]
  | cons c es ih => rw [su_cons, List.map_cons, List.sum_cons, ← ih]; push_cast; ring

theorem range_image (L : Lab x es B ct) : (Finset.range 11).image B = bases 𝔾 := by
  ext t
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => h ▸ L.mem i hi, fun h => L.surj t h⟩

/-- **The budget (2)**, in natural numbers. -/
theorem budget_lack (S : Covered11 x) (L : Lab x es B ct) : 488280 * es.length + 73990 * (prs (Finset.range 11) (Lab.Miss x B)).card + 88940 * TurnsHarmonic.lack 𝔾 ≤ 1602085 + su es (Pv x es ct) +
    2860 * (su es (fun c => if zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 then 1 else 0) * (su es (fun c => if zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 then 1 else 0) - 1)) := by
  have F := Flat11.of S
  have hw := L.card_sh S.square S.flat
  obtain ⟨c1, c2⟩ := counts (G := 𝔾) S.flat
  have hr : 2 * (Sh 𝔾).card + numPrivate 𝔾 = 33 := by
    have : numShared 𝔾 = (Sh 𝔾).card := by unfold numShared Sh; congr
    rw [S.eleven] at c2; omega
  have hr' : (numPrivate 𝔾 : ℝ) = 33 - 2 * (Sh 𝔾).card := by have := congrArg (Nat.cast (R := ℝ)) hr; push_cast at this; linarith
  have h := total_count F (ManyMates.localBounds' TwoMoreLines.privateRest) rfl rfl
  have hU := ManyMates.untouched_eq F
  -- the contacts
  have hcon : ∑ v, TurnsHarmonic.conG x (bases 𝔾) (fun _ _ _ => 1) v = 2 * (numExtra 𝔾 : ℝ) + ∑ v ∈ Sh 𝔾, ((zz 𝔾 v : ℝ) + 2 * mm 𝔾 v + qq 𝔾 v) := by
    have hE : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
    have hQ : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
      have e1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
        intro v
        rw [Finset.sum_boole]
        congr 1; unfold qq; congr 1; ext u; simp only [Finset.mem_filter, partners, Finset.mem_univ, true_and, mem_Sh]; tauto
      have e2 : ∀ u, (mm 𝔾 u : ℝ) = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
        intro u
        rw [Finset.sum_boole]
        congr 1; unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨partner_symm, partner_symm⟩
      rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]
    have h1 : ∀ v, TurnsHarmonic.conG x (bases 𝔾) (fun _ _ _ => 1) v = (mm 𝔾 v : ℝ) + qq 𝔾 v + if IsShared 𝔾 v then (zz 𝔾 v : ℝ) + mm 𝔾 v + qq 𝔾 v else 0 := fun v => by
      rw [ManyMates.contacts_at F, TurnsHarmonic.mq_eq S.flat]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, Finset.sum_add_distrib, hE, hQ, ← Finset.sum_filter]
    have h2 : (Finset.univ.filter fun v => IsShared 𝔾 v) = Sh 𝔾 := by ext v; simp [mem_Sh]
    rw [h2, add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun v _ => by ring
  have hmid : ((MarkedComparisons.mid 𝔾).card : ℝ) ≤ ((MarkedComparisons.weak 𝔾).card.choose 2 : ℕ) := by exact_mod_cast ManyMates.mid_le F
  have hweak : (MarkedComparisons.weak 𝔾).card = su es (fun c => if zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 then 1 else 0) := by
    have h1 := L.sum_sh S.square S.flat fun v => if kk 𝔾 v ≤ 2 then 1 else 0
    rw [← Finset.card_filter] at h1
    refine Eq.trans (by unfold MarkedComparisons.weak; congr) (h1.trans ?_)
    unfold su
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    unfold kk; rw [L.zz_eq S.square S.flat hc]
  have hch : (5720 : ℝ) * ((MarkedComparisons.weak 𝔾).card.choose 2 : ℕ) = ((2860 * ((MarkedComparisons.weak 𝔾).card * ((MarkedComparisons.weak 𝔾).card - 1)) : ℕ) : ℝ) := by
    have h1 : 5720 * (MarkedComparisons.weak 𝔾).card.choose 2 = 2860 * ((MarkedComparisons.weak 𝔾).card * ((MarkedComparisons.weak 𝔾).card - 1)) := by
      rw [Nat.choose_two_right]
      have h2 := Nat.div_mul_cancel (Nat.even_mul_pred_self (MarkedComparisons.weak 𝔾).card).two_dvd
      omega
    exact_mod_cast h1
  have hP : ∑ v ∈ Sh 𝔾, (rw' x v - 44920 * zz 𝔾 v - 73990 * mm 𝔾 v - 36995 * qq 𝔾 v) ≤ (su es (Pv x es ct) : ℕ) := by
    rw [L.sum_sh S.square S.flat, su_real]
    exact List.sum_le_sum fun c hc => (row_ok S L hc).2
  rw [← L.card_miss (Finset.Subset.refl _), range_image L, ← hweak, ← hw]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hP hcon
  have goal : (488280 : ℝ) * (Sh 𝔾).card + 73990 * Turns.untouched x (bases 𝔾) + 88940 * TurnsHarmonic.lack 𝔾 ≤ 1602085 + (su es (Pv x es ct) : ℕ) +
      ((2860 * ((MarkedComparisons.weak 𝔾).card * ((MarkedComparisons.weak 𝔾).card - 1)) : ℕ) : ℝ) := by
    rw [← hch]
    rw [hr'] at h
    linarith
  exact_mod_cast goal

theorem budget_ok (S : Covered11 x) (L : Lab x es B ct) : 488280 * es.length + 73990 * (prs (Finset.range 11) (Lab.Miss x B)).card ≤ 1602085 + su es (Pv x es ct) +
    2860 * (su es (fun c => if zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 then 1 else 0) * (su es (fun c => if zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 then 1 else 0) - 1)) := by
  have := budget_lack S L; omega

/-! ### The base conditions -/

theorem mis_eq (L : Lab x es B ct) {i : ℕ} (hi : i < 11) : mis (Lab.Miss x B) i = (free 𝔾 (B i)).card := by
  unfold mis
  refine Finset.card_bij (fun j _ => B j) ?_ ?_ ?_
  · intro j hj
    have hj := (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨L.mem j hj.2.1, hj.2.2.2⟩
  · intro j hj j' hj' h
    exact L.inj _ (Finset.mem_filter.1 hj).2.2.1 _ (Finset.mem_filter.1 hj').2.2.1 h
  · intro s hs
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hs
    obtain ⟨j, hj, rfl⟩ := L.surj s h1
    refine ⟨j, Finset.mem_filter.2 ⟨by simpa using hj, hi, hj, fun e => ?_, h2, h3⟩, rfl⟩
    subst e
    obtain ⟨p, q, r, _, _, _, e⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 h1)
    exact Finset.disjoint_left.1 h2 (show p ∈ B i by rw [e]; simp) (by rw [e]; simp)

theorem three_ok (S : Covered11 x) (L : Lab x es B ct) {i : ℕ} (hi : i < 11) (hd : deg es i = 3) :
    13 ≤ mis (Lab.Miss x B) i + su (at' es i) fun c => zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) := by
  have h := free_ge S.square S.flat (L.mem i hi)
  rw [S.eleven, L.dd_eq S.square S.flat hi, hd] at h
  rw [mis_eq L hi]
  have h1 := L.sum_at S.square S.flat hi (kk 𝔾)
  rw [Finset.filter_true_of_mem ((L.deg_three S.square S.flat hi).1 hd)] at h1
  have h2 : su (at' es i) (fun c => kk 𝔾 (ct c)) = su (at' es i) fun c => zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) :=
    congrArg List.sum (List.map_congr_left fun c hc => by unfold kk; rw [L.zz_eq S.square S.flat (List.mem_of_mem_filter hc)])
  omega

/-- A base of two centres and a private ray. -/
theorem base_two (S : Covered11 x) (L : Lab x es B ct) {i : ℕ} (hi : i < 11) (hd : deg es i = 2) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B i = {a, b, c} ∧ IsShared 𝔾 a ∧ IsShared 𝔾 b ∧ ¬IsShared 𝔾 c := by
  have hd := (L.dd_eq S.square S.flat hi).trans hd
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 hd
  have ha : a ∈ ({u ∈ B i | IsShared 𝔾 u} : Finset V) := by rw [e]; simp
  have hb : b ∈ ({u ∈ B i | IsShared 𝔾 u} : Finset V) := by rw [e]; simp
  rw [Finset.mem_filter] at ha hb
  have h3 := (mem_bases.1 (L.mem i hi)).card_eq
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < (B i \ {a, b}).card by
    have := Finset.le_card_sdiff {a, b} (B i); rw [Finset.card_pair hab] at this; omega)
  obtain ⟨hc, hn⟩ := Finset.mem_sdiff.1 hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  refine ⟨a, b, c, hab, Ne.symm hn.1, Ne.symm hn.2, ?_, ha.2, hb.2, fun hs => ?_⟩
  · refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [ha.1, hb.1, hc]
    · rw [h3, Finset.card_eq_three.2 ⟨a, b, c, hab, Ne.symm hn.1, Ne.symm hn.2, rfl⟩]
  · have : c ∈ ({u ∈ B i | IsShared 𝔾 u} : Finset V) := Finset.mem_filter.2 ⟨hc, hs⟩
    rw [e] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto

/-- The centre mates of the private ray of such a base. -/
theorem mates_two (S : Covered11 x) {t : Finset V} {a b c : V} (ht : t ∈ bases 𝔾) (e : t = {a, b, c}) (hac : a ≠ c) (hbc : b ≠ c) (hc : ¬IsShared 𝔾 c) :
    mates 𝔾 c = {a, b} := by
  have hct : c ∈ t := by simp [e]
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hu
    have h := mates_adj hu
    rcases adj_cases h with h' | ⟨s, hs, h1, h2⟩
    · simp only [mates, Finset.mem_filter] at hu; exact absurd h' hu.2.2
    · have hn : numBases 𝔾 c = 1 := by rw [numBases_eq S.flat, ite_eq_right hc]
      rw [base_eq hn hs ht h1 hct, e] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      have := h.ne'; tauto
  · rintro (rfl | rfl)
    exacts [mem_mates ht hct (by simp [e]) hac.symm, mem_mates ht hct (by simp [e]) hbc.symm]

theorem need_le : ∀ A A' C : ℕ, 1 ≤ A → 1 ≤ A' → need ((if A = 1 then 1 else 0) + if A' = 1 then 1 else 0) ((if A = 2 then 1 else 0) + if A' = 2 then 1 else 0) C ≤
    if A - 1 ≤ 0 ∨ A' - 1 ≤ 0 ∨ C ≤ 0 then 4 else if 2 ≤ (if A - 1 ≤ 1 then 1 else 0) + (if A' - 1 ≤ 1 then 1 else 0) + (if C ≤ 1 then 1 else 0) then 3
      else if A - 1 ≤ 1 ∨ A' - 1 ≤ 1 ∨ C ≤ 1 then 2 else 0
  | 0, _, _, h, _ => by omega
  | _, 0, _, _, h => by omega
  | 1, A' + 1, C, _, _ => by simp only [need, force_eq]; simp
  | A + 1, 1, C, _, _ => by simp only [need, force_eq]; simp
  | A + 2, A' + 2, 0, _, _ => by simp [need, force_eq]
  | 2, 2, 1, _, _ => by decide
  | 2, 2, C + 2, _, _ => by simp [need, force_eq]
  | 2, A' + 3, 1, _, _ => by simp [need, force_eq]
  | 2, A' + 3, C + 2, _, _ => by simp [need, force_eq]
  | A + 3, 2, 1, _, _ => by simp [need, force_eq]
  | A + 3, 2, C + 2, _, _ => by simp [need, force_eq]
  | A + 3, A' + 3, 1, _, _ => by simp [need, force_eq]
  | A + 3, A' + 3, C + 2, _, _ => by simp [need, force_eq]

/-- A base with two centres; `v` is its private ray. -/
theorem two_ray (S : Covered11 x) (L : Lab x es B ct) {i : ℕ} (hi : i < 11) (hd : deg es i = 2) : ∃ v ∈ B i, ¬IsShared 𝔾 v ∧ (∀ u ∈ B i, u ≠ v → IsShared 𝔾 u) ∧ zz 𝔾 v = 2 ∧ ∃ mc qc,
    mc = mm 𝔾 v ∧ qc = qq 𝔾 v ∧ mc + qc ≤ 3 ∧ qc ≤ mc ∧
    su (at' es i) (fun c => zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c)) + mc + qc + need (su (at' es i) fun c => if mm 𝔾 (ct c) + zc es c = 1 then 1 else 0)
      (su (at' es i) fun c => if mm 𝔾 (ct c) + zc es c = 2 then 1 else 0) mc ≤ 10 ∧
    10 ≤ mis (Lab.Miss x B) i + su (at' es i) (fun c => zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c)) + mc + qc ∧
    (mc = 3 → es.length ≤ su (at' es i) fun c => zc es c + qq 𝔾 (ct c)) ∧
    (mc = 2 → qc = 1 → ∃ c ∈ es, Partner 𝔾 v (ct c) ∧ ¬(c / 11 = i ∨ c % 11 = i) ∧ zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 ∧ qq 𝔾 (ct c) < mm 𝔾 (ct c)) := by
  obtain ⟨a, b, c, hab, hac, hbc, e, ha, hb, hc⟩ := base_two S L hi hd
  have ht := L.mem i hi
  have hm := mates_two S ht e hac hbc hc
  have hz : zz 𝔾 c = 2 := by
    unfold zz; rw [hm, Finset.filter_true_of_mem (by simp [ha, hb]), Finset.card_pair hab]
  have hdd := (L.dd_eq S.square S.flat hi).trans hd
  have hf : (B i).filter (IsShared 𝔾) = {a, b} := by
    rw [e]; ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd h hc]
    · rintro (rfl | rfl)
      exacts [⟨by simp, ha⟩, ⟨by simp, hb⟩]
  -- sums over the two centres
  have hs : ∀ f : V → ℕ, ∀ g : ℕ → ℕ, (∀ d ∈ es, f (ct d) = g d) → su (at' es i) g = f a + f b := fun f g hfg => by
    rw [← Finset.sum_pair hab, ← hf, L.sum_at S.square S.flat hi]
    exact congrArg List.sum (List.map_congr_left fun d hd => (hfg d (List.mem_of_mem_filter hd)).symm)
  have zz_ct : ∀ d ∈ es, zz 𝔾 (ct d) = zc es d := fun d hd => L.zz_eq S.square S.flat hd
  rw [hs (kk 𝔾) _ fun d hd => by unfold kk; rw [zz_ct d hd],
    hs (fun v => if mm 𝔾 v + zz 𝔾 v = 1 then 1 else 0) _ fun d hd => by simp only [zz_ct d hd],
    hs (fun v => if mm 𝔾 v + zz 𝔾 v = 2 then 1 else 0) _ fun d hd => by simp only [zz_ct d hd],
    hs (fun v => zz 𝔾 v + qq 𝔾 v) _ fun d hd => by simp only [zz_ct d hd]]
  have hk5 := S.rules.private_ c hc
  have hkc : kk 𝔾 c = 2 + mm 𝔾 c + qq 𝔾 c := by unfold kk; rw [hz]
  have hB := S.rules.ruleB _ ht
  have hF := free_ge S.square S.flat ht
  have hsum : ∀ f : V → ℕ, ∑ v ∈ B i, f v = f a + f b + f c := fun f => by
    rw [e, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  rw [hsum, hdd] at hB hF
  rw [S.eleven] at hF
  rw [mis_eq L hi]
  have za : 1 ≤ zz 𝔾 a := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨mem_mates ht (by simp [e]) (by simp [e]) hab, hb⟩⟩
  have zb : 1 ≤ zz 𝔾 b := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨mem_mates ht (by simp [e]) (by simp [e]) hab.symm, ha⟩⟩
  refine ⟨c, by simp [e], hc, fun u hu hne => ?_, hz, mm 𝔾 c, qq 𝔾 c, rfl, rfl, by omega, qq_le c, ?_, by omega, fun h3 => ?_, fun h2 h1 => ?_⟩
  · rw [e] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [ha, hb, absurd rfl hne]
  · -- the table of Rule B
    have hneed : need ((if mm 𝔾 a + zz 𝔾 a = 1 then 1 else 0) + if mm 𝔾 b + zz 𝔾 b = 1 then 1 else 0)
        ((if mm 𝔾 a + zz 𝔾 a = 2 then 1 else 0) + if mm 𝔾 b + zz 𝔾 b = 2 then 1 else 0) (mm 𝔾 c) ≤ AtMost36.need 𝔾 (B i) := by
      have sa : AtMost36.side 𝔾 (B i) a = mm 𝔾 a + zz 𝔾 a - 1 := by unfold AtMost36.side; rw [hdd, ite_eq_left ha]; omega
      have sb : AtMost36.side 𝔾 (B i) b = mm 𝔾 b + zz 𝔾 b - 1 := by unfold AtMost36.side; rw [hdd, ite_eq_left hb]; omega
      have sc : AtMost36.side 𝔾 (B i) c = mm 𝔾 c := by unfold AtMost36.side; rw [hdd, ite_eq_right hc, hz]; omega
      have hcard : ({v ∈ B i | AtMost36.side 𝔾 (B i) v ≤ 1} : Finset V).card = (if mm 𝔾 a + zz 𝔾 a - 1 ≤ 1 then 1 else 0) + (if mm 𝔾 b + zz 𝔾 b - 1 ≤ 1 then 1 else 0) +
          if mm 𝔾 c ≤ 1 then 1 else 0 := by
        rw [Finset.card_filter, hsum fun v => if AtMost36.side 𝔾 (B i) v ≤ 1 then 1 else 0, sa, sb, sc]
      have hex : ∀ n, (∃ v ∈ B i, AtMost36.side 𝔾 (B i) v ≤ n) ↔ mm 𝔾 a + zz 𝔾 a - 1 ≤ n ∨ mm 𝔾 b + zz 𝔾 b - 1 ≤ n ∨ mm 𝔾 c ≤ n := fun n => by
        rw [← sa, ← sb, ← sc]
        generalize AtMost36.side 𝔾 (B i) = f
        rw [e]; simp
      have hex0 : (∃ v ∈ B i, AtMost36.side 𝔾 (B i) v = 0) ↔ mm 𝔾 a + zz 𝔾 a - 1 ≤ 0 ∨ mm 𝔾 b + zz 𝔾 b - 1 ≤ 0 ∨ mm 𝔾 c ≤ 0 := by
        rw [← hex 0]; simp
      unfold AtMost36.need
      rw [hcard]
      simp only [hex0, hex 1]
      exact need_le _ _ _ (by omega) (by omega)
    omega
  · -- every centre sees one of the two centres
    have hsub : Sh 𝔾 ⊆ ({u | (𝔾).Adj a u ∧ IsShared 𝔾 u} : Finset V) ∪ ({u | (𝔾).Adj b u ∧ IsShared 𝔾 u} : Finset V) := by
      intro y hy
      have hy := mem_Sh.1 hy
      obtain ⟨h, h1, h2⟩ := centre_near_mate S hc (by omega) (by omega) hy
      rw [hm] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h1 with rfl | rfl
      exacts [Or.inl ⟨h2.symm, hy⟩, Or.inr ⟨h2.symm, hy⟩]
    have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h5 := sharedNbrs_eq (G := 𝔾) a
    have h6 := sharedNbrs_eq (G := 𝔾) b
    rw [L.card_sh S.square S.flat] at h4
    unfold sharedNbrs at h5 h6
    omega
  · -- the centre that sees the private ray
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (show 0 < ({u ∈ partners 𝔾 c | IsShared 𝔾 u} : Finset V).card by change 0 < qq 𝔾 c; omega)
    obtain ⟨hp, hsh⟩ := Finset.mem_filter.1 hh
    have hp : Partner 𝔾 c h := by simpa [partners] using hp
    have h3 : h ∈ es.toFinset.image ct := by rw [← L.sh_image S.square S.flat]; exact mem_Sh.2 hsh
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h3
    have hd : d ∈ es := by simpa using hd
    refine ⟨d, hd, hp, fun hdi => ?_, ?_, ?_⟩
    · have := (L.ct_at S.flat hd hi).2 hdi
      exact (partner_iff.1 hp).2 ⟨B i, ht, by simp [e], this⟩
    · have := S.rules.pair _ _ hp
      rw [← zz_ct d hd]; unfold kk at this; rw [hz] at this; omega
    · -- `c` is private, so not all extra neighbours are centres
      unfold qq mm
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩)
      have : c ∈ partners 𝔾 (ct d) := by simpa [partners] using partner_symm hp
      rw [← h] at this
      exact hc (Finset.mem_filter.1 this).2

theorem two_ok (S : Covered11 x) (L : Lab x es B ct) {i : ℕ} (hi : i < 11) (hd : deg es i = 2) : ∃ mc qc, mc + qc ≤ 3 ∧ qc ≤ mc ∧
    su (at' es i) (fun c => zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c)) + mc + qc + need (su (at' es i) fun c => if mm 𝔾 (ct c) + zc es c = 1 then 1 else 0)
      (su (at' es i) fun c => if mm 𝔾 (ct c) + zc es c = 2 then 1 else 0) mc ≤ 10 ∧
    10 ≤ mis (Lab.Miss x B) i + su (at' es i) (fun c => zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c)) + mc + qc ∧
    (mc = 3 → es.length ≤ su (at' es i) fun c => zc es c + qq 𝔾 (ct c)) ∧
    (mc = 2 → qc = 1 → ∃ c ∈ es, ¬(c / 11 = i ∨ c % 11 = i) ∧ zc es c + mm 𝔾 (ct c) + qq 𝔾 (ct c) ≤ 2 ∧ qq 𝔾 (ct c) < mm 𝔾 (ct c)) := by
  obtain ⟨v, -, -, -, -, mc, qc, -, -, h1, h2, h3, h4, h5, h6⟩ := two_ray S L hi hd
  exact ⟨mc, qc, h1, h2, h3, h4, h5, fun a b => (h6 a b).imp fun c h => ⟨h.1, h.2.2⟩⟩

/-! ### Extra pairs of centres -/

theorem far_of_partner (S : Covered11 x) (L : Lab x es B ct) {c d : ℕ} (hc : c ∈ es) (hd : d ∈ es) (hp : Partner 𝔾 (ct c) (ct d)) {i j : ℕ} (hi : i < 11)
    (hj : j < 11) (h1 : ct c ∈ B i) (h2 : ct d ∈ B j) : Far es i j := by
  obtain ⟨hadj, hno⟩ := partner_iff.1 hp
  have hno : ∀ t ∈ bases 𝔾, ct c ∈ t → ct d ∉ t := fun t ht a b => hno ⟨t, ht, a, b⟩
  -- no third ray is at right angles to both
  have hthird : ∀ w, (𝔾).Adj w (ct c) → (𝔾).Adj w (ct d) → False := fun w a b =>
    hno _ (base_of a b hadj) (by simp) (by simp)
  have hdis : ∀ w, w ∈ B i → w ∈ B j → False := fun w a b => by
    by_cases e1 : w = ct c
    · exact hno _ (L.mem j hj) (e1 ▸ b) h2
    by_cases e2 : w = ct d
    · exact hno _ (L.mem i hi) h1 (e2 ▸ a)
    exact hthird w (adj_of (L.mem i hi) a h1 e1) (adj_of (L.mem j hj) b h2 e2)
  refine ⟨fun e => ?_, fun h => ?_, fun a ha h h' => ?_⟩
  · subst e; exact hno _ (L.mem i hi) h1 h2
  · obtain ⟨_, w, a, b⟩ := (L.adj i hi j hj).1 h; exact hdis w a b
  · obtain ⟨_, w, w1, w2⟩ := (L.adj i hi a ha).1 h
    obtain ⟨_, u, u1, u2⟩ := (L.adj a ha j hj).1 h'
    have huw : w ≠ u := fun e => hdis w w1 (e ▸ u2)
    have wu := adj_of (L.mem a ha) w2 u1 huw
    by_cases e1 : w = ct c <;> by_cases e2 : u = ct d
    · exact hno _ (L.mem a ha) (e1 ▸ w2) (e2 ▸ u1)
    · exact hthird u (e1 ▸ wu.symm) (adj_of (L.mem j hj) u2 h2 e2)
    · exact hthird w (adj_of (L.mem i hi) w1 h1 e1) (e2 ▸ wu)
    · refine S.square (ct c) u w (ct d) (fun e => hdis u (e ▸ h1) u2) (fun e => hdis w w1 (e ▸ h2)) ?_ hadj wu.symm (adj_of (L.mem j hj) u2 h2 e2)
      exact adj_of (L.mem i hi) h1 w1 (Ne.symm e1)

end ElevenThrough28
