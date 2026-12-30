import ThreeBowTies.First

/-!
# Triangles of bases, with sums over blocks

For the profile 334: every private ray has two extra neighbours, no end is omitted.
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices
open WeightedWinners

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ}

/-- Nothing omitted. -/
def noOm (_ _ : V) : Prop := False

/-- The two halves of the bow-ties. -/
structure Halves (G : SimpleGraph V) (c : Fin 3 → V) (B : Fin 3 → Fin 2 → Finset V) : Prop where
  un : ∀ i, mates G (c i) = B i 0 ∪ B i 1
  dj : ∀ i, Disjoint (B i 0) (B i 1)
  ba : ∀ i h, insert (c i) (B i h) ∈ bases G

lemma Halves.sub {c : Fin 3 → V} {B : Fin 3 → Fin 2 → Finset V} (h : Halves G c B) (i : Fin 3) (k : Fin 2) :
    B i k ⊆ mates G (c i) := by
  rw [h.un]; fin_cases k
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

lemma cn_union {A A' B : Finset V} (h : Disjoint A A') : cn G (A ∪ A') B = cn G A B + cn G A' B := Finset.sum_union h

lemma cn_mono {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : cn G A B ≤ cn G A' B' :=
  (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset h').trans (Finset.sum_le_sum_of_subset h)

section
variable (S : Fam 3 G x) {c : Fin 3 → V} {L : Fin 5 → Finset V} (N : Num G c L)
include S N

lemma exists_halves : ∃ B, Halves G c B := by
  choose w hw using fun i => S.bow (N.cs i)
  refine ⟨fun i h => {w i h 0, w i h 1}, fun i => ?_, fun i => ?_, fun i h => ?_⟩
  · ext v
    rw [(hw i).mem]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> exact absurd ((hw i).inj _ _ _ _ h2).1 (by decide)
  · exact base_of ((hw i).adj h 0) ((hw i).adj h 1) ((hw i).tri h 0 1 (by decide))

variable {B : Fin 3 → Fin 2 → Finset V} (hB : Halves G c B)
include hB

lemma half_priv {i h} {v : V} (hv : v ∈ B i h) : ¬IsShared G v := S.mate_private (N.cs i) (hB.sub i h hv)

lemma half_loose (i h t) : Disjoint (insert (c i) (B i h)) (L t) := Finset.disjoint_left.2 fun v h1 h2 => by
  rcases Finset.mem_insert.1 h1 with rfl | h1
  · exact (N.l0 t _ h2).1 (N.cs i)
  · exact wing_loose S N (hB.sub i h h1) h2

lemma half_half {i k : Fin 3} (h : i ≠ k) (a b) : Disjoint (insert (c i) (B i a)) (insert (c k) (B k b)) :=
  Finset.disjoint_left.2 fun v h1 h2 => by
    rcases Finset.mem_insert.1 h1 with rfl | h1 <;> rcases Finset.mem_insert.1 h2 with h2 | h2
    · exact h (N.ci h2)
    · exact half_priv S N hB h2 (N.cs i)
    · exact half_priv S N hB h1 (h2 ▸ N.cs k)
    · exact Finset.disjoint_left.1 (mates_disjoint S N h) (hB.sub i a h1) (hB.sub k b h2)

omit N in
lemma half_loose_le (i h) {t : Finset V} (ht : t ∈ bases G) : cn G (B i h) t ≤ 1 :=
  (cn_mono (Finset.subset_insert _ _) subset_rfl).trans (bb_le S (hB.ba i h) ht)

omit N in
lemma half_half_le (i h k l) : cn G (B i h) (B k l) ≤ 1 :=
  (cn_mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)).trans (bb_le S (hB.ba i h) (hB.ba k l))

end

section
variable (S : Fam 3 G x) (H : Gains G x g noOm) (hm : ∀ v, ¬IsShared G v → mm G v = 2)
include S H hm

/-- **A triangle of three bases by private rays.** -/
theorem tri_blocks {A B C A₀ B₀ C₀ : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hC : C ∈ bases G)
    (dAB : Disjoint A B) (dBC : Disjoint B C) (dCA : Disjoint C A) (sA : A₀ ⊆ A) (sB : B₀ ⊆ B) (sC : C₀ ⊆ C)
    (pA : ∀ v ∈ A₀, ¬IsShared G v) (pB : ∀ v ∈ B₀, ¬IsShared G v) (pC : ∀ v ∈ C₀, ¬IsShared G v)
    (h1 : 0 < cn G A₀ B₀) (h2 : 0 < cn G B₀ C₀) (h3 : 0 < cn G C₀ A₀) :
    530 ≤ 1000 * (pay G g A₀ B₀ + pay G g B₀ C₀ + pay G g C₀ A₀) := by
  obtain ⟨a', ha', b, hb, q1⟩ := cn_pos.1 h1
  obtain ⟨b', hb', c, hc, q2⟩ := cn_pos.1 h2
  obtain ⟨c', hc', a, ha, q3⟩ := cn_pos.1 h3
  have t := tri_all H S.emb (fun _ _ h => h) hm hA hB hC dAB dBC dCA (sA ha) (sA ha') (sB hb) (sB hb') (sC hc) (sC hc')
    q1 q2 q3 (pA _ ha) (pA _ ha') (pB _ hb) (pB _ hb') (pC _ hc) (pC _ hc')
  have r1 := pay_ge H.nonneg ha' hb q1
  have r2 := pay_ge H.nonneg hb' hc q2
  have r3 := pay_ge H.nonneg hc' ha q3
  linarith

/-- **A triangle with one end at a centre with four extra neighbours.** -/
theorem tri_blocks_centre {X : V} {B C A₀ : Finset V} (hX : IsShared G X) (m4 : mm G X = 4) (hA : insert X A₀ ∈ bases G)
    (hB : B ∈ bases G) (hC : C ∈ bases G)
    (dAB : Disjoint (insert X A₀) B) (dBC : Disjoint B C) (dCA : Disjoint C (insert X A₀))
    (pA : ∀ v ∈ A₀, ¬IsShared G v) (pB : ∀ v ∈ B, ¬IsShared G v) (pC : ∀ v ∈ C, ¬IsShared G v)
    (h1 : 0 < cn G A₀ B) (h2 : 0 < cn G B C) (h3 : 0 < cn G {X} C) :
    200 ≤ 1000 * (pay G g A₀ B + pay G g B C + pay G g {X} C) := by
  obtain ⟨a', ha', b, hb, q1⟩ := cn_pos.1 h1
  obtain ⟨b', hb', c, hc, q2⟩ := cn_pos.1 h2
  obtain ⟨a, ha, c', hc', q3⟩ := cn_pos.1 h3
  have ea := Finset.mem_singleton.1 ha
  subst ea
  have t := tri_centre H S.emb (fun _ _ h => h) hm hA hB hC dAB dBC dCA (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem ha') hb hb' hc hc' q1 q2 (partner_symm q3) hX m4 (pA _ ha') (pB _ hb) (pB _ hb') (pC _ hc) (pC _ hc')
  have r1 := pay_ge H.nonneg ha' hb q1
  have r2 := pay_ge H.nonneg hb' hc q2
  have r3 := pay_ge H.nonneg ha hc' q3
  linarith

/-- **Two loose bases at right angles to one centre and to each other.** -/
theorem common_blocks {X : V} {B C : Finset V} (hX : IsShared G X) (hB : B ∈ bases G) (hC : C ∈ bases G)
    (dBC : Disjoint B C) (pB : ∀ v ∈ B, ¬IsShared G v) (pC : ∀ v ∈ C, ¬IsShared G v)
    (h1 : 0 < cn G {X} B) (h2 : 0 < cn G {X} C) (h3 : 0 < cn G B C) :
    180 ≤ 1000 * (pay G g {X} B + pay G g {X} C + pay G g B C) := by
  obtain ⟨a, ha, r1, hr1, q1⟩ := cn_pos.1 h1
  obtain ⟨a', ha', r4, hr4, q4⟩ := cn_pos.1 h2
  obtain ⟨r2, hr2, r3, hr3, q2⟩ := cn_pos.1 h3
  have ea := Finset.mem_singleton.1 ha
  have ea' := Finset.mem_singleton.1 ha'
  subst ea; subst ea'
  have nBC : ∀ {u v}, u ∈ B → v ∈ C → u ≠ v := fun h h' e => Finset.disjoint_left.1 dBC h (e ▸ h')
  have mt : ∀ {t : Finset V} {u v : V}, t ∈ bases G → u ∈ t → v ∈ t → u ≠ v → v ∈ mates G u := fun ht hu hv h =>
    mem_mates.2 ⟨tri_adj ht hu hv h, _, ht, hu, hv⟩
  have n12 : r1 ≠ r2 := fun e => by
    subst e
    by_cases e' : r3 = r4
    · subst e'
      exact (partner_iff.1 q1).2 ⟨_, base_of q1.1 q4.1 q2.1, by simp, by simp⟩
    · exact S.sq a' r3 r1 r4 (fun e => pC _ hr3 (e ▸ hX)) (nBC hr1 hr4) q1.1 q4.1 q2.1.symm (tri_adj hC hr3 hr4 e')
  have n34 : r3 ≠ r4 := fun e => by
    subst e
    exact S.sq a' r2 r1 r3 (fun e => pB _ hr2 (e ▸ hX)) (nBC hr1 hr3) q1.1 q4.1 (tri_adj hB hr2 hr1 n12.symm) q2.1
  have t := common H S.emb (fun _ _ h => h) q1 (mt hB hr1 hr2 n12) q2 (mt hC hr3 hr4 n34) (partner_symm q4) (nBC hr1 hr4)
    (pB _ hr1) (pB _ hr2) (pC _ hr3) (pC _ hr4)
  have w1 := pay_ge H.nonneg ha hr1 q1
  have w2 := pay_ge H.nonneg ha hr4 q4
  have w3 := pay_ge H.nonneg hr2 hr3 q2
  have z1 := H.nonneg a' r4
  have z2 := H.nonneg a' r1
  linarith

end

end ThreeBowTies
