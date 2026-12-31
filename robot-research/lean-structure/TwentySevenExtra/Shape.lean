import TwentySevenExtra.Tree
import TwentySevenExtra.Statement

/-!
# The second code list is the pentagon of section 3

The library of 056p lists the graphs of bases with six shared rays; the one with the codes `11 11 11 20 21 21` is number 2.  `core_of`: its bases and rays, labelled as in the text.
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules BlockedCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ElevenThrough28 (deg dec gr lv6 lv7)
open TenAway (Listed)

def eP : List ℕ := [61, 63, 75, 87, 98, 109]

theorem eP_eq : dec 6 (gr lv6 2) = eP := by decide +kernel

theorem pentagon_index : ∀ i < 27, codesOf (dec 6 (gr lv6 i)) = [0, 0, 3, 1, 2, 0] → i = 2 := by
  have h : ((List.range 27).all fun i => !(codesOf (dec 6 (gr lv6 i)) == [0, 0, 3, 1, 2, 0]) || i == 2) = true := by decide +kernel
  intro i hi g
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [g] at this; simpa using this

/-- The numbers of the bases that contain a core ray. -/
def place : Fin 12 → List ℕ := ![[9, 10], [8, 10], [5, 8], [5, 6], [6, 9], [7, 10], [8], [5], [6], [9], [7], [7]]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {B : ℕ → Finset V} {ct : ℕ → V}

omit [Fintype V] in
lemma third {A : Finset V} (hA : A.card = 3) {a b : V} (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b ∧ A = {a, b, c} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (A \ {a, b}).card = 1 by
    rw [Finset.card_sdiff_of_subset (by intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz; exacts [ha, Finset.mem_singleton.1 hz ▸ hb]), hA, Finset.card_pair ab])
  have m : c ∈ A \ {a, b} := by rw [hc]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at m
  exact ⟨c, m.2.1, m.2.2, three_eq hA ha hb m.1 ab (Ne.symm m.2.1) (Ne.symm m.2.2)⟩

/-- **The labels.** -/
theorem core_of (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (L : Lab T eP B ct) :
    ∃ (y f : Fin 5 → V) (u w : V) (M : Fin 6 → Finset V), Core T y f u w M := by
  have hL := linear_of_embedding hx hT
  have ne : ∀ c ∈ eP, ∀ d ∈ eP, c ≠ d → ct c ≠ ct d := fun c hc d hd n h => n (L.ct_inj hF hc hd h)
  have mm : ∀ c ∈ eP, ∀ i < 12, (c / 11 = i ∨ c % 11 = i) → ct c ∈ B i := fun c hc i hi h => (L.ct_at hF hc hi).2 h
  have c3 := fun i (hi : i < 12) => (hT _ (L.mem i hi)).card_eq
  -- the private ray of a ring base
  have pr : ∀ i < 12, ∀ c ∈ eP, ∀ d ∈ eP, c ≠ d → (c / 11 = i ∨ c % 11 = i) → (d / 11 = i ∨ d % 11 = i) → (∀ e ∈ eP, (e / 11 = i ∨ e % 11 = i) → e = c ∨ e = d) →
      ∃ z, B i = {ct c, ct d, z} ∧ ∀ j < 12, z ∈ B j ↔ j = i := by
    intro i hi c hc d hd cd h1 h2 o
    obtain ⟨z, zc, zd, e⟩ := third (c3 i hi) (mm c hc i hi h1) (mm d hd i hi h2) (ne c hc d hd cd)
    have zi : z ∈ B i := by rw [e]; simp
    refine ⟨z, e, fun j hj => ⟨fun h => ?_, by rintro rfl; exact zi⟩⟩
    by_contra n
    obtain ⟨q, hq, rfl⟩ := L.exists_code hL (L.shared_of hj hi n h zi)
    rcases o q hq ((L.ct_at hF hq hi).1 zi) with rfl | rfl
    exacts [zc rfl, zd rfl]
  obtain ⟨f1, e1, p1⟩ := pr 8 (by norm_num) 98 (by decide) 63 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨f2, e2, p2⟩ := pr 5 (by norm_num) 63 (by decide) 61 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨f3, e3, p3⟩ := pr 6 (by norm_num) 61 (by decide) 75 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨f4, e4, p4⟩ := pr 9 (by norm_num) 75 (by decide) 109 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e0 : B 10 = {ct 109, ct 98, ct 87} := three_eq (c3 10 (by norm_num)) (mm 109 (by decide) 10 (by norm_num) (by decide)) (mm 98 (by decide) 10 (by norm_num) (by decide))
    (mm 87 (by decide) 10 (by norm_num) (by decide)) (ne _ (by decide) _ (by decide) (by decide)) (ne _ (by decide) _ (by decide) (by decide)) (ne _ (by decide) _ (by decide) (by decide))
  -- the leaf base
  obtain ⟨u, w, uw, e5, pu⟩ : ∃ u w, u ≠ w ∧ B 7 = {ct 87, u, w} ∧ ∀ z, (z = u ∨ z = w) → ∀ j < 12, z ∈ B j ↔ j = 7 := by
    have m := mm 87 (by decide) 7 (by norm_num) (by decide)
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < ((B 7).erase (ct 87)).card by rw [Finset.card_erase_of_mem m, c3 7 (by norm_num)]; norm_num)
    obtain ⟨u1, u2⟩ := Finset.mem_erase.1 hu
    obtain ⟨w, w1, w2, e⟩ := third (c3 7 (by norm_num)) m u2 u1.symm
    refine ⟨u, w, w2.symm, e, fun z hz j hj => ?_⟩
    have z7 : z ∈ B 7 := by rw [e]; rcases hz with rfl | rfl <;> simp
    refine ⟨fun h => ?_, by rintro rfl; exact z7⟩
    by_contra n
    obtain ⟨q, hq, rfl⟩ := L.exists_code hL (L.shared_of hj (by norm_num) n h z7)
    have := (by decide : ∀ e ∈ eP, (e / 11 = 7 ∨ e % 11 = 7) → e = 87) q hq ((L.ct_at hF hq (by norm_num)).1 z7)
    subst this
    rcases hz with rfl | rfl
    exacts [u1 rfl, w1 rfl]
  let y : Fin 5 → V := ![ct 109, ct 98, ct 63, ct 61, ct 75]
  let f : Fin 5 → V := ![ct 87, f1, f2, f3, f4]
  let lo : Fin 6 → ℕ := ![0, 1, 2, 3, 4, 11]
  have lt : ∀ j, lo j < 12 := by decide
  have ctp : ∀ c ∈ eP, ∀ j < 12, ct c ∈ B j ↔ j ∈ [c / 11, c % 11] := fun c hc j hj => by
    rw [L.ct_at hF hc hj]; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h) <;> simp [h]
  have pl : ∀ k, ∀ j < 12, ray y f u w k ∈ B j ↔ j ∈ place k := by
    have one : ∀ {z i}, (∀ j < 12, z ∈ B j ↔ j = i) → ∀ j < 12, z ∈ B j ↔ j ∈ [i] := fun h j hj => by rw [h j hj]; simp
    have flip : ∀ (a b j : ℕ), j ∈ [a, b] ↔ j ∈ [b, a] := fun a b j => by simp [or_comm]
    intro k
    fin_cases k
    · exact ctp 109 (by decide)
    · exact ctp 98 (by decide)
    · exact ctp 63 (by decide)
    · exact ctp 61 (by decide)
    · exact ctp 75 (by decide)
    · exact ctp 87 (by decide)
    · exact one p1
    · exact one p2
    · exact one p3
    · exact one p4
    · exact one (pu u (Or.inl rfl))
    · exact one (pu w (Or.inr rfl))
  refine ⟨y, f, u, w, fun j => B (lo j), ⟨fun i => ?_, ?_, fun j => L.mem _ (lt j), fun t ht => ?_, fun i j h => ?_, fun j k h => ?_, fun i j h => ?_⟩⟩
  · fin_cases i
    · exact e0 ▸ L.mem 10 (by norm_num)
    · exact e1 ▸ L.mem 8 (by norm_num)
    · exact e2 ▸ L.mem 5 (by norm_num)
    · exact e3 ▸ L.mem 6 (by norm_num)
    · exact e4 ▸ L.mem 9 (by norm_num)
  · exact e5 ▸ L.mem 7 (by norm_num)
  · obtain ⟨i, hi, rfl⟩ := L.surj t ht
    interval_cases i
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · exact Or.inr (Or.inr ⟨2, rfl⟩)
    · exact Or.inr (Or.inr ⟨3, rfl⟩)
    · exact Or.inr (Or.inr ⟨4, rfl⟩)
    · exact Or.inl ⟨2, e2⟩
    · exact Or.inl ⟨3, e3⟩
    · exact Or.inr (Or.inl e5)
    · exact Or.inl ⟨1, e1⟩
    · exact Or.inl ⟨4, e4⟩
    · exact Or.inl ⟨0, e0⟩
    · exact Or.inr (Or.inr ⟨5, rfl⟩)
  · have g : ∀ q < 12, q ∈ place i ↔ q ∈ place j := fun q hq => by rw [← pl i q hq, ← pl j q hq, h]
    rcases (by decide +kernel : ∀ i j : Fin 12, (∀ q < 12, q ∈ place i ↔ q ∈ place j) → i = j ∨ (i = 10 ∧ j = 11) ∨ (i = 11 ∧ j = 10)) i j g with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd h uw
    · exact absurd h uw.symm
  · exact (by decide +kernel : ∀ (j : Fin 6) (k : Fin 12), (![0, 1, 2, 3, 4, 11] : Fin 6 → ℕ) j ∉ place k) j k ((pl k _ (lt j)).1 h)
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    have n : lo i ≠ lo j := fun e => h ((by decide : Function.Injective (![0, 1, 2, 3, 4, 11] : Fin 6 → ℕ)) e)
    obtain ⟨q, hq, rfl⟩ := L.exists_code hL (L.shared_of (lt i) (lt j) n h1 h2)
    have := (L.ct_at hF hq (lt i)).1 h1
    exact (by decide +kernel : ∀ q ∈ eP, ∀ i : Fin 6, ¬(q / 11 = (![0, 1, 2, 3, 4, 11] : Fin 6 → ℕ) i ∨ q % 11 = (![0, 1, 2, 3, 4, 11] : Fin 6 → ℕ) i)) q hq i this

end TwentySevenExtra
