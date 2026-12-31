import TwoDeletions.Graph
import TwoDeletions.Search

/-!
# From whole numbers to rays

`ray n L`: the rays with the integer coordinates `L`; `Good`: what the kernel checks of the tables (neighbours, bases, number of bases through a ray) against the coordinates; `row`: the checks give a row of the
table of the text.
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwoDeletions

/-- The rays. -/
noncomputable def ray (n : ℕ) (L : List (ℤ × ℤ × ℤ)) (i : Fin n) : E := !₂[((L.getD i (0, 0, 0)).1 : ℝ), ((L.getD i (0, 0, 0)).2.1 : ℝ), ((L.getD i (0, 0, 0)).2.2 : ℝ)]

def dotZ (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def crossZ (p q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

def tri {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}
def nums {n : ℕ} (bs : List (Fin n × Fin n × Fin n)) : List (ℕ × ℕ × ℕ) := bs.map fun t => (t.1.1, t.2.1.1, t.2.2.1)

/-- The set of a number. -/
def setOf {n : ℕ} (S : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => S.testBit v.1

theorem mem_setOf {n S : ℕ} {v : Fin n} : v ∈ setOf S ↔ S.testBit v.1 = true := by simp [setOf]

/-- The tables agree with the coordinates. -/
structure Good (n : ℕ) (L : List (ℤ × ℤ × ℤ)) (nb : ℕ → ℕ) (bs : List (Fin n × Fin n × Fin n)) (wt : ℕ → ℕ) : Prop where
  ne : ∀ i : Fin n, L.getD i (0, 0, 0) ≠ (0, 0, 0)
  cross : ∀ i j : Fin n, i ≠ j → crossZ (L.getD i (0, 0, 0)) (L.getD j (0, 0, 0)) ≠ (0, 0, 0)
  adj : ∀ i j : Fin n, (nb i).testBit j = true ↔ i ≠ j ∧ dotZ (L.getD i (0, 0, 0)) (L.getD j (0, 0, 0)) = 0
  sub : (bs.all fun t => (nb t.1).testBit t.2.1 && ((nb t.1).testBit t.2.2 && (nb t.2.1).testBit t.2.2)) = true
  all : ∀ a b : Fin n, (nb a).testBit b = true → ∀ c : Fin n, (nb a).testBit c = true → (nb b).testBit c = true → tri (a, b, c) ∈ bs.map tri
  nodup : (bs.map tri).Nodup
  wt : ∀ v : Fin n, wt v = (bs.filter fun t => v = t.1 ∨ v = t.2.1 ∨ v = t.2.2).length

section
variable {n : ℕ} {L : List (ℤ × ℤ × ℤ)} {nb : ℕ → ℕ} {bs : List (Fin n × Fin n × Fin n)} {wt : ℕ → ℕ} (H : Good n L nb bs wt)
include H

local notation "𝔾" => orthGraph (ray n L)

omit H in
theorem inner_ray (i j : Fin n) : ⟪ray n L i, ray n L j⟫_ℝ = (dotZ (L.getD i (0, 0, 0)) (L.getD j (0, 0, 0)) : ℝ) := by
  simp only [ray, dotZ, PiLp.inner_apply, Fin.sum_univ_three]
  simp; ring

theorem adj_iff (i j : Fin n) : (𝔾).Adj i j ↔ (nb i).testBit j = true := by
  rw [H.adj, orthGraph_adj, inner_ray]; norm_cast

theorem symm_bit (i j : Fin n) (h : (nb i).testBit j = true) : (nb j).testBit i = true := (adj_iff H j i).1 ((adj_iff H i j).2 h).symm

theorem bases_eq : bases 𝔾 = (bs.map tri).toFinset := by
  ext t
  rw [mem_bases, List.mem_toFinset, SimpleGraph.is3Clique_iff]
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, rfl⟩
    exact H.all a b ((adj_iff H _ _).1 h1) c ((adj_iff H _ _).1 h2) ((adj_iff H _ _).1 h3)
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2, h3⟩ := by have := List.all_eq_true.1 H.sub t ht; simpa only [Bool.and_eq_true] using this
    exact ⟨_, _, _, (adj_iff H _ _).2 h1, (adj_iff H _ _).2 h2, (adj_iff H _ _).2 h3, rfl⟩

theorem card_bases : (bases 𝔾).card = bs.length := by
  rw [bases_eq H, List.toFinset_card_of_nodup H.nodup, List.length_map]

theorem through_eq (v : Fin n) : through 𝔾 v = wt v := by
  unfold through
  have e : (bases 𝔾).filter (fun t => v ∈ t) = ((bs.map tri).filter fun t => v ∈ t).toFinset := by rw [bases_eq H]; ext t; simp
  rw [e, H.wt, List.toFinset_card_of_nodup (H.nodup.filter _), List.filter_map, List.length_map]
  congr 2; ext t
  simp [tri]

/-- **No KS colouring.** -/
theorem uncolourable {k : ℕ} {s s' : List ℕ} (h : ks nb (nums bs) k 0 s = some s') : GraphUncolourable 𝔾 (bases 𝔾) := by
  intro c hc
  by_contra hn
  push Not at hn
  refine ks_sound (o := fun v => ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ c) ?_ ?_ k 0 s s' h fun v hv => by simp at hv
  · rintro v w ⟨hv, cv⟩ ⟨hw, cw⟩ a
    exact hc _ cv _ cw ((adj_iff H ⟨v, hv⟩ ⟨w, hw⟩).2 a)
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨v, hv, cv⟩ := hn (tri u) (by rw [bases_eq H]; exact List.mem_toFinset.2 (List.mem_map_of_mem hu))
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl ⟨_, cv⟩, Or.inr (Or.inl ⟨_, cv⟩), Or.inr (Or.inr ⟨_, cv⟩)]

theorem isKS {k : ℕ} {s s' : List ℕ} (h : ks nb (nums bs) k 0 s = some s') : IsKS (ray n L) := by
  refine ⟨fun v e => H.ne v ?_, fun v w vw r e => H.cross v w vw ?_, fun c hc => ?_⟩
  · have c := fun i => congrFun (congrArg (fun u : E => (u : Fin 3 → ℝ)) e) i
    have c0 := c 0; have c1 := c 1; have c2 := c 2
    simp [ray] at c0 c1 c2
    exact Prod.ext c0 (Prod.ext c1 c2)
  · have c := fun i => congrFun (congrArg (fun u : E => (u : Fin 3 → ℝ)) e) i
    have c0 := c 0; have c1 := c 1; have c2 := c 2
    simp [ray] at c0 c1 c2
    unfold crossZ
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [List.getD_eq_getElem?_getD]; rw [← Int.cast_inj (α := ℝ)]; push_cast; simp only [c0, c1, c2]; ring)
  · obtain ⟨t, ht, h1⟩ := uncolourable H h c fun v hv w hw a => hc v hv w hw a.1 a.2
    obtain ⟨a, b, d, h2, h3, h4, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    exact ⟨a, b, d, h2.1, h3.1, h4.1, h2.2, h3.2, h4.2, h1 a (by simp), h1 b (by simp), h1 d (by simp)⟩

/-- **Ray-critical**: `cs` has a colouring for every ray left out. -/
theorem isCritical {k : ℕ} {s s' : List ℕ} (h : ks nb (nums bs) k 0 s = some s') {cs : List ℕ}
    (hc : ∀ v : Fin n, (cs.getD v 0).testBit v = false ∧ (∀ a : Fin n, (cs.getD v 0).testBit a = true → nb a &&& cs.getD v 0 = 0) ∧
      ∀ t ∈ bs, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 ∨ (cs.getD v 0).testBit t.1 = true ∨ (cs.getD v 0).testBit t.2.1 = true ∨ (cs.getD v 0).testBit t.2.2 = true) : Critical 𝔾 := by
  refine ⟨by have := uncolourable H h; unfold bases at this; convert this, fun v => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc v
  refine ⟨{a | (cs.getD v 0).testBit a.1 = true}, by simpa using h1, fun a ha b hb o => ?_, fun t ht vt => ?_⟩
  · have : (nb a &&& cs.getD v 0).testBit b = true := by rw [Nat.testBit_and, (adj_iff H a b).1 o, show (cs.getD v 0).testBit b = true from hb]; rfl
    rw [h2 a ha, Nat.zero_testBit] at this; cases this
  · have ht : t ∈ bases 𝔾 := mem_bases.2 (by simpa only [SimpleGraph.mem_cliqueFinset_iff] using ht)
    rw [bases_eq H, List.mem_toFinset] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simp only [tri, Finset.mem_insert, Finset.mem_singleton, not_or] at vt
    rcases h3 u hu with k | k | k | k | k | k
    exacts [absurd k vt.1, absurd k vt.2.1, absurd k vt.2.2, ⟨_, by simp [tri], k⟩, ⟨_, by simp [tri], k⟩, ⟨_, by simp [tri], k⟩]

/-- The classes `A`, `B`, `C` colour the vertices of `S` properly. -/
def Classes (n : ℕ) (nb : ℕ → ℕ) (S : ℕ) (c : ℕ × ℕ × ℕ) : Prop :=
  ∀ v : Fin n, S.testBit v = true → c.1.testBit v = true ∧ nb v &&& c.1 = 0 ∨ c.2.1.testBit v = true ∧ nb v &&& c.2.1 = 0 ∨ c.2.2.testBit v = true ∧ nb v &&& c.2.2 = 0

omit H in
instance (n : ℕ) (nb : ℕ → ℕ) (S : ℕ) (c : ℕ × ℕ × ℕ) : Decidable (Classes n nb S c) := inferInstanceAs (Decidable (∀ _ : Fin n, _))

theorem colour_part {S : ℕ} {c : ℕ × ℕ × ℕ} (h : Classes n nb S c) (P : Set (Fin n)) (hP : ∀ v ∈ P, S.testBit v.1 = true) : ((𝔾).induce P).Colorable 3 := by
  refine colorable_iff.2 ⟨fun v => if c.1.testBit v = true ∧ nb v &&& c.1 = 0 then 0 else if c.2.1.testBit v = true ∧ nb v &&& c.2.1 = 0 then 1 else 2, fun v hv w hw o e => ?_⟩
  have o := (adj_iff H v w).1 o
  have key : ∀ X : ℕ, nb v &&& X = 0 → X.testBit w = true → False := fun X h1 h2 => by
    have : (nb v &&& X).testBit w = true := by rw [Nat.testBit_and, o, h2]; rfl
    rw [h1, Nat.zero_testBit] at this; cases this
  have a := h v (hP v hv); have b := h w (hP w hw)
  by_cases p1 : c.1.testBit v = true ∧ nb v &&& c.1 = 0 <;> by_cases p2 : c.1.testBit w = true ∧ nb w &&& c.1 = 0
  · exact key _ p1.2 p2.1
  · simp only [if_pos p1, if_neg p2] at e; split_ifs at e <;> exact absurd e (by decide)
  · simp only [if_neg p1, if_pos p2] at e; split_ifs at e <;> exact absurd e (by decide)
  · simp only [if_neg p1, if_neg p2] at e
    by_cases q1 : c.2.1.testBit v = true ∧ nb v &&& c.2.1 = 0 <;> by_cases q2 : c.2.1.testBit w = true ∧ nb w &&& c.2.1 = 0
    · exact key _ q1.2 q2.1
    · rw [if_pos q1, if_neg q2] at e; exact absurd e (by decide)
    · rw [if_neg q1, if_pos q2] at e; exact absurd e (by decide)
    · have a := (a.resolve_left p1).resolve_left q1; have b := (b.resolve_left p2).resolve_left q2
      exact key _ a.2 b.1

/-- **What a finished search says.** -/
theorem no_part {S bud k : ℕ} {w : ℕ → ℕ} {s s' : List ℕ} (hS : S < 2 ^ n) (h : run n S nb w k 0 0 0 0 bud s = some s') {D : Finset (Fin n)}
    (hD : ((𝔾).induce {v | S.testBit v.1 = true ∧ v ∉ D}).Colorable 3) : bud < ∑ v ∈ D, w v := by
  obtain ⟨g, hg⟩ := colorable_iff.1 hD
  by_contra hb
  have lt : ∀ v, S.testBit v = true → v < n := fun v hv => by
    by_contra hn
    rw [Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hn)))] at hv; cases hv
  let f : ℕ → Fin 4 := fun v => if h : v < n then if (⟨v, h⟩ : Fin n) ∈ D then 3 else (g ⟨v, h⟩).castSucc else 0
  have z : ∀ v, (0 : ℕ).testBit v = true → S.testBit v = true ∧ False := fun v hv => by rw [Nat.zero_testBit] at hv; cases hv
  refine run_sound k 0 0 0 0 bud s s' h f (fun v u hv hu o e => ?_) ⟨fun v hv => (z v hv).2.elim, fun v hv => (z v hv).2.elim, fun v hv => (z v hv).2.elim, le_trans ?_ (not_lt.1 hb)⟩
  · have v1 := lt v hv; have u1 := lt u hu
    simp only [f, dif_pos v1, dif_pos u1] at e ⊢
    by_cases p : (⟨v, v1⟩ : Fin n) ∈ D
    · rw [if_pos p]
    rw [if_neg p] at e
    by_cases q : (⟨u, u1⟩ : Fin n) ∈ D
    · rw [if_pos q] at e; exact absurd e (Fin.castSucc_lt_last _).ne
    rw [if_neg q] at e
    exact absurd (Fin.castSucc_injective _ e) (hg _ ⟨hv, p⟩ _ ⟨hu, q⟩ ((adj_iff H ⟨v, v1⟩ ⟨u, u1⟩).2 o))
  · unfold rest
    change _ ≤ ∑ v ∈ D, w (Fin.valEmbedding v)
    rw [← Finset.sum_map D Fin.valEmbedding w]
    refine Finset.sum_le_sum_of_subset fun v hv => ?_
    obtain ⟨h1, -, h3, -⟩ := Finset.mem_filter.1 hv
    have v1 := Finset.mem_range.1 h1
    simp only [f, dif_pos v1] at h3
    split_ifs at h3 with p
    · exact Finset.mem_map.2 ⟨_, p, rfl⟩
    · exact absurd h3 (Fin.castSucc_lt_last _).ne

theorem no_deletes {bud k : ℕ} {w : ℕ → ℕ} {s s' : List ℕ} (h : run n (2 ^ n - 1) nb w k 0 0 0 0 bud s = some s') {D : Finset (Fin n)} (hD : Deletes 𝔾 D) : bud < ∑ v ∈ D, w v := by
  refine no_part H (by have := Nat.two_pow_pos n; omega) h ?_
  obtain ⟨f, hf⟩ := colorable_iff.1 hD
  exact colorable_iff.2 ⟨f, fun v hv w hw => hf v hv.2 w hw.2⟩

/-- A deletion set, from a colouring of the rest. -/
theorem deletes {D : ℕ} {c : ℕ × ℕ × ℕ} (h : Classes n nb ((2 ^ n - 1) ^^^ D) c) : Deletes 𝔾 (setOf D) := by
  refine colour_part H h _ fun v hv => ?_
  have hv : ¬D.testBit v.1 = true := fun k => hv (mem_setOf.2 k)
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true v.2]; simpa using hv

theorem obstruction {S k : ℕ} {s s' : List ℕ} (hS : S < 2 ^ n) (h : run n S nb (fun _ => 1) k 0 0 0 0 0 s = some s') : Obstruction 𝔾 (setOf S) := fun hc => by
  have := no_part H hS h (D := ∅) (by
    obtain ⟨f, hf⟩ := colorable_iff.1 hc
    exact colorable_iff.2 ⟨f, fun v hv w hw => hf v (mem_setOf.2 hv.1) w (mem_setOf.2 hw.1)⟩)
  simp at this

/-- **An inclusion-minimal obstruction**: `cs` has a proper colouring for every vertex left out. -/
theorem critical_obstruction {S k : ℕ} {s s' : List ℕ} (hS : S < 2 ^ n) (h : run n S nb (fun _ => 1) k 0 0 0 0 0 s = some s') {cs : List (ℕ × ℕ × ℕ)}
    (hc : ∀ v : Fin n, S.testBit v = true → Classes n nb (S ^^^ (1 <<< v.1)) (cs.getD v (0, 0, 0))) : CriticalObstruction 𝔾 (setOf S) := by
  refine ⟨obstruction H hS h, fun v hv => not_not.2 (colour_part H (hc v (mem_setOf.1 hv)) _ fun w hw => ?_)⟩
  obtain ⟨wv, hw⟩ := Finset.mem_erase.1 (show w ∈ (setOf S).erase v from hw)
  rw [Nat.testBit_xor, mem_setOf.1 hw, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simpa using fun e => wv (Fin.ext e).symm

/-- **A row of the table**; the case `w = 3` needs no search. -/
theorem row {T d w k : ℕ} {s s' s1 s1' s2 s2' cs : List ℕ} {D Dw : ℕ} {c cw : ℕ × ℕ × ℕ} (hT : bs.length = T) (h : ks nb (nums bs) k 0 s = some s')
    (hc : ∀ v : Fin n, (cs.getD v 0).testBit v = false ∧ (∀ a : Fin n, (cs.getD v 0).testBit a = true → nb a &&& cs.getD v 0 = 0) ∧
      ∀ t ∈ bs, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 ∨ (cs.getD v 0).testBit t.1 = true ∨ (cs.getD v 0).testBit t.2.1 = true ∨ (cs.getD v 0).testBit t.2.2 = true)
    (h1 : run n (2 ^ n - 1) nb (fun _ => 1) k 0 0 0 0 d s1 = some s1') (hD : Classes n nb ((2 ^ n - 1) ^^^ D) c) (cD : (setOf D : Finset (Fin n)).card = d + 1)
    (h2 : w = 3 ∨ run n (2 ^ n - 1) nb wt k 0 0 0 0 (w - 1) s2 = some s2') (hDw : Classes n nb ((2 ^ n - 1) ^^^ Dw) cw) (cDw : ∑ v ∈ (setOf Dw : Finset (Fin n)), wt v = w) :
    Row (ray n L) n T (d + 1) w := by
  refine ⟨Fintype.card_fin n, isKS H h, isCritical H h hc, (card_bases H).trans hT, ⟨⟨_, deletes H hD, cD⟩, ?_⟩, ⟨_, deletes H hDw, ?_⟩, ?_⟩
  · rintro k ⟨D, hD, rfl⟩
    have := no_deletes H h1 hD; simpa using this
  · unfold weight; rw [← cDw]; exact Finset.sum_congr rfl fun v _ => through_eq H v
  · rintro k ⟨D, hD, rfl⟩
    rcases h2 with rfl | h2
    · exact three_le_weight (uncolourable H h) hD
    · have := no_deletes H h2 hD
      unfold weight; rw [Finset.sum_congr rfl fun v _ => through_eq H v]; omega

/-- An edge of `H`. -/
theorem pair {a b : Fin n} (ab : a ≠ b) {c : ℕ × ℕ × ℕ} (h : Classes n nb ((2 ^ n - 1) ^^^ (1 <<< a.1 ||| 1 <<< b.1)) c) : (pairGraph 𝔾).Adj a b := by
  refine ⟨ab, ?_⟩
  have := deletes H h
  convert this using 1
  ext v
  simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [bit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [Fin.ext_iff, eq_comm]

end
end TwoDeletions
