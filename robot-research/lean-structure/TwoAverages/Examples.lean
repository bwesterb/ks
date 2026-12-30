import TwoAverages.Main
import Exchange.Examples

/-!
# Controls

* `noChoice_met`: 18 bases on 41 rays (coordinates in -2..2) in which no choice of representatives avoids the contacts:
  the hypotheses of `ContactInequality` can be met.
* `cycles_matter`: the 17 bases of Conway and Kochen have no colouring, but a choice of one ray in each base avoids all
  contacts.  So `NoOddCycle` cannot be dropped in `Representatives`, not even for real rays.
* `uncolourable_needed`: `ThirtyFive` is false without `GraphUncolourable`, for one base.
* `charge_sharp`, `charge_needed`: two bases with one candidate each: with a contact the sum of the charges is exactly 1,
  without it 0.
* `local_met`: the hypotheses of `LocalBound` can be met with one ray in `Y`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples

namespace TwoAverages.Examples

/-! ### Bases with whole coordinates -/

section
variable {n : ℕ} (w : Fin n → ℤ × ℤ × ℤ)

/-- A base as a triple of indices, and an occurrence. -/
abbrev Tri (n : ℕ) := Fin n × Fin n × Fin n

def mem (t : Tri n) : List (Fin n) := [t.1, t.2.1, t.2.2]
def fs (t : Tri n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}
lemma mem_fs {t : Tri n} {v : Fin n} : v ∈ fs t ↔ v ∈ mem t := by simp [fs, mem]

/-- The rays, and the bases of a list. -/
noncomputable def ry (i : Fin n) : E := vec (w i)
def Ts (l : List (Tri n)) : Finset (Finset (Fin n)) := (l.map fs).toFinset

lemma mem_Ts {l : List (Tri n)} {A : Finset (Fin n)} : A ∈ Ts l ↔ ∃ t ∈ l, fs t = A := by simp [Ts]

lemma adj {i j : Fin n} : (orthGraph (ry w)).Adj i j ↔ i ≠ j ∧ dot (w i) (w j) = 0 := by
  change (i ≠ j ∧ ⟪vec (w i), vec (w j)⟫_ℝ = 0) ↔ _
  rw [inner_vec]; exact_mod_cast Iff.rfl

/-- In contact, for occurrences. -/
def con (a b : Tri n × Fin n) : Bool :=
  (mem a.1).all (fun i => !(mem b.1).contains i) && decide (a.2 ≠ b.2) && decide (dot (w a.2) (w b.2) = 0)

lemma con_iff {a b : Tri n × Fin n} : con w a b = true ↔ Disjoint (fs a.1) (fs b.1) ∧ (orthGraph (ry w)).Adj a.2 b.2 := by
  rw [adj, Finset.disjoint_left]
  simp only [con, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, mem_fs, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, and_assoc]

/-- Every way to choose one ray in each listed base, after the choices `one`, chooses both ends of a contact. -/
def lose : List (Tri n) → List (Tri n × Fin n) → Bool
  | [], _ => false
  | t :: ts, one =>
    ((one.any fun a => con w a (t, t.1)) || lose ts ((t, t.1) :: one)) &&
    ((one.any fun a => con w a (t, t.2.1)) || lose ts ((t, t.2.1) :: one)) &&
    ((one.any fun a => con w a (t, t.2.2)) || lose ts ((t, t.2.2) :: one))

lemma lose_sound (F : Tri n → Fin n) (all : List (Tri n)) (hF : ∀ t ∈ all, F t ∈ mem t) (ts : List (Tri n)) :
    ∀ one, lose w ts one = true → ts ⊆ all → (∀ a ∈ one, a.1 ∈ all ∧ a.2 = F a.1) →
      ∃ s ∈ all, ∃ t ∈ all, con w (s, F s) (t, F t) = true := by
  induction ts with
  | nil => intro one h; simp [lose] at h
  | cons t ts ih =>
    intro one h sub h1
    have ht : t ∈ all := sub List.mem_cons_self
    have go : ∀ v, ((one.any fun a => con w a (t, v)) || lose w ts ((t, v) :: one)) = true → F t = v →
        ∃ s ∈ all, ∃ t ∈ all, con w (s, F s) (t, F t) = true := by
      rintro v h rfl
      rw [Bool.or_eq_true, List.any_eq_true] at h
      rcases h with ⟨a, ha, h⟩ | h
      · obtain ⟨h2, h3⟩ := h1 a ha
        exact ⟨a.1, h2, t, ht, by rw [← h3]; exact h⟩
      · refine ih _ h (fun s hs => sub (List.mem_cons_of_mem _ hs)) fun a ha => ?_
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨ht, rfl⟩
        · exact h1 a ha
    simp only [lose, Bool.and_eq_true] at h
    have := hF t ht
    simp only [mem, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e
    · exact go _ h.1.1 e
    · exact go _ h.1.2 e
    · exact go _ h.2 e

theorem noChoice {l : List (Tri n)} (h : lose w l [] = true) : NoChoice (orthGraph (ry w)) (Ts l) := by
  intro f hf
  have hm : ∀ t ∈ l, fs t ∈ Ts l := fun t ht => mem_Ts.2 ⟨t, ht, rfl⟩
  let F : Tri n → Fin n := fun t => if h : fs t ∈ Ts l then f ⟨fs t, h⟩ else t.1
  have eF : ∀ t (ht : t ∈ l), F t = f ⟨fs t, hm t ht⟩ := fun t ht => dite_eq_left (hm t ht)
  obtain ⟨s, hs, t, ht, c⟩ := lose_sound w F l (fun t ht => by rw [eF t ht, ← mem_fs]; exact hf ⟨fs t, hm t ht⟩) l [] h
    (fun _ h => h) fun a ha => absurd ha List.not_mem_nil
  rw [con_iff, eF s hs, eF t ht] at c
  exact ⟨⟨fs s, hm s hs⟩, ⟨fs t, hm t ht⟩, c⟩

theorem rays_ok (h0 : ∀ v, dot (w v) (w v) ≠ 0)
    (h1 : ∀ v u, v ≠ u → dot (w v) (w v) * dot (w u) (w u) ≠ dot (w v) (w u) * dot (w v) (w u)) : BowTies.IsRays (ry w) := by
  constructor
  · intro v h
    have : ⟪ry w v, ry w v⟫_ℝ = 0 := by rw [h]; simp
    unfold ry at this; rw [inner_vec] at this
    exact h0 v (by exact_mod_cast this)
  · intro v u hvu r h
    have e : ⟪ry w v, ry w v⟫_ℝ * ⟪ry w u, ry w u⟫_ℝ = ⟪ry w v, ry w u⟫_ℝ * ⟪ry w v, ry w u⟫_ℝ := by
      rw [h]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
    unfold ry at e
    rw [inner_vec, inner_vec, inner_vec] at e
    exact h1 v u hvu (by exact_mod_cast e)

/-- Three different, pairwise orthogonal rays. -/
def isB (t : Tri n) : Bool := decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ dot (w t.1) (w t.2.1) = 0 ∧
  dot (w t.1) (w t.2.2) = 0 ∧ dot (w t.2.1) (w t.2.2) = 0)

theorem bases_ok {l : List (Tri n)} (h : l.all (isB w) = true) : Turns.Bases (ry w) (Ts l) := by
  intro A hA
  obtain ⟨t, ht, rfl⟩ := mem_Ts.1 hA
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_decide_eq_true (List.all_eq_true.1 h t ht)
  exact SimpleGraph.is3Clique_iff.2 ⟨t.1, t.2.1, t.2.2, (adj w).2 ⟨h1, h4⟩, (adj w).2 ⟨h2, h5⟩, (adj w).2 ⟨h3, h6⟩, rfl⟩

end

/-! ### A list in which no choice avoids the contacts -/

def list41 : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -2, -2), (1, -2, -1),
   (1, -2, 0), (1, -2, 2), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1),
   (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 2, -2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, -2, -1), (2, -2, 1),
   (2, -1, -2), (2, -1, 0), (2, -1, 1), (2, -1, 2), (2, 0, 1), (2, 1, -2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, -1), (2, 2, 1)]

def w41 (i : Fin 41) : ℤ × ℤ × ℤ := list41.getD i.1 (0, 0, 0)

def tri18 : List (Tri 41) :=
  [(0, 14, 22), (1, 7, 18), (8, 33, 39), (15, 17, 26), (3, 16, 34), (2, 13, 37), (14, 20, 23), (4, 21, 32), (2, 4, 18),
   (3, 17, 19), (9, 19, 21), (0, 10, 36), (11, 30, 40), (5, 6, 18), (24, 28, 38), (0, 25, 31), (12, 15, 22), (27, 29, 35)]

set_option maxRecDepth 100000 in
/-- The hypotheses of `ContactInequality` can be met. -/
theorem noChoice_met : BowTies.IsRays (ry w41) ∧ Turns.Bases (ry w41) (Ts tri18) ∧
    NoChoice (orthGraph (ry w41)) (Ts tri18) :=
  ⟨rays_ok w41 (by decide +kernel) (by decide +kernel), bases_ok w41 (by decide +kernel), noChoice w41 (by decide +kernel)⟩

/-- So these 18 bases have at least 35 contacts. -/
theorem met_contacts : 35 ≤ numContacts (ry w41) (Ts tri18) :=
  thirtyFive_of_noChoice noChoice_met.1 noChoice_met.2.1 noChoice_met.2.2

/-! ### The cycles matter -/

/-- One ray in each of the 17 bases of Conway and Kochen. -/
def pick : List (Tri 31 × Fin 31) :=
  [((0, 3, 15), 0), ((0, 10, 20), 10), ((0, 24, 27), 27), ((1, 7, 15), 1), ((2, 4, 15), 15), ((2, 21, 26), 2),
   ((10, 18, 21), 21), ((3, 13, 30), 30), ((3, 14, 16), 16), ((3, 17, 29), 17), ((4, 19, 28), 28), ((10, 19, 22), 22),
   ((5, 6, 15), 5), ((8, 11, 20), 11), ((11, 14, 25), 11), ((9, 12, 20), 12), ((9, 16, 23), 16)]

def rep (A : Finset (Fin 31)) : Fin 31 := ((pick.find? fun q => decide (fs q.1 = A)).map (·.2)).getD 0

set_option maxRecDepth 100000 in
/-- **Uncolourable, but the representatives can avoid all contacts**: the 17 bases of Conway and Kochen. -/
theorem cycles_matter : BowTies.IsRays (ry z) ∧ Turns.Bases (ry z) (Ts tris) ∧ GraphUncolourable (orthGraph (ry z)) (Ts tris) ∧
    ¬NoChoice (orthGraph (ry z)) (Ts tris) := by
  refine ⟨⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, bases_ok z (by decide +kernel), ?_, ?_⟩
  · intro c hc
    obtain ⟨t, ht, h1, h2, h3⟩ := fails_sound (c := c) (fun v hv u hu ne h => hc v hv u hu ((adj z).2 ⟨ne, h⟩)) tris [] fails_tris
      (fun i hi => absurd hi List.not_mem_nil)
    refine ⟨fs t, mem_Ts.2 ⟨t, ht, rfl⟩, fun v hv => ?_⟩
    simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro h
    have k0 : pick.map (·.1) = tris := by decide +kernel
    have k3 : (pick.all fun q => decide (rep (fs q.1) = q.2)) = true := by decide +kernel
    have k4 : (pick.all fun q => (mem q.1).contains q.2) = true := by decide +kernel
    have k5 : (pick.all fun q => pick.all fun r => !con z q r) = true := by decide +kernel
    have ex : ∀ t ∈ tris, (t, rep (fs t)) ∈ pick := fun t ht => by
      rw [← k0, List.mem_map] at ht
      obtain ⟨q, hq, rfl⟩ := ht
      rw [of_decide_eq_true (List.all_eq_true.1 k3 q hq)]; exact hq
    have k1 : ∀ t ∈ tris, rep (fs t) ∈ mem t := fun t ht => by
      simpa using List.all_eq_true.1 k4 _ (ex t ht)
    have k2 : ∀ s ∈ tris, ∀ t ∈ tris, con z (s, rep (fs s)) (t, rep (fs t)) = false := fun s hs t ht => by
      simpa using List.all_eq_true.1 (List.all_eq_true.1 k5 _ (ex s hs)) _ (ex t ht)
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, d, e⟩ := h (fun A => rep A.1) fun A => by
      obtain ⟨t, ht, e⟩ := mem_Ts.1 A.2
      rw [← e]; exact mem_fs.2 (k1 t ht)
    obtain ⟨s, hs, rfl⟩ := mem_Ts.1 hA
    obtain ⟨t, ht, rfl⟩ := mem_Ts.1 hB
    have := (con_iff z (a := (s, rep (fs s))) (b := (t, rep (fs t)))).2 ⟨d, e⟩
    rw [k2 s hs t ht] at this
    exact absurd this (by decide)

/-- So these bases have a cycle with an odd number of bases. -/
theorem ck_oddCycle : ¬NoOddCycle (Ts tris) := fun h =>
  have c := cycles_matter
  c.2.2.2 ((representatives _ _ (clique c.2.1) (separate_of_rays c.1 c.2.1) h).1 c.2.2.1)

/-- Without `GraphUncolourable` the number of contacts can be 0: one base. -/
theorem uncolourable_needed : BowTies.IsRays (ry z) ∧ Turns.Bases (ry z) (Ts [(0, 3, 15)]) ∧ NoOddCycle (Ts [((0, 3, 15) : Tri 31)]) ∧
    numContacts (ry z) (Ts [(0, 3, 15)]) = 0 := by
  have c1 : (Ts [((0, 3, 15) : Tri 31)]).card = 1 := by decide +kernel
  refine ⟨cycles_matter.1, bases_ok z (by decide +kernel), fun k k1 _ B v Bi _ hB _ => ?_, ?_⟩
  · have e : B 0 = B 1 := Finset.card_le_one.1 c1.le _ (hB 0) _ (hB 1)
    have := congrArg ZMod.val (Bi e)
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
  · unfold numContacts
    rw [Finset.powersetCard_eq_empty.2 (by rw [c1]; norm_num)]; rfl

/-! ### The charge and the local bound -/

/-- Two bases with one candidate each, in contact: the charge 1 is reached. -/
theorem charge_sharp : (∀ f : Fin 2 → Fin 1, (∀ i, f i ∈ (fun _ => {0} : Fin 2 → Finset (Fin 1)) i) →
    ∃ i j, (fun a b : Fin 2 × Fin 1 => a.1 ≠ b.1) (i, f i) (j, f j)) ∧
    ∑ i, ∑ v ∈ (fun _ => {0} : Fin 2 → Finset (Fin 1)) i, twiceCharge (fun _ => {0}) (fun a b => a.1 ≠ b.1) (i, v) = 2 := by
  refine ⟨fun f _ => ⟨0, 1, by simp⟩, ?_⟩
  simp [twiceCharge, load, Fin.sum_univ_two, Finset.filter_singleton]

/-- Without contacts the charge is 0. -/
theorem charge_needed : ∑ i, ∑ v ∈ (fun _ => {0} : Fin 2 → Finset (Fin 1)) i, twiceCharge (fun _ => {0}) (fun _ _ => False) (i, v) = 0 := by
  simp [twiceCharge, load]

/-- The hypotheses of `LocalBound` can be met with one ray. -/
theorem local_met {a b c : E} (h : Polygon.Frame a b c) : let y := Mates.at' b c (Real.pi / 4)
    ‖y‖ = 1 ∧ ⟪a, y⟫_ℝ = 0 ∧ ⟪b, y⟫_ℝ ≠ 0 ∧ ⟪c, y⟫_ℝ ≠ 0 := by
  have s : (0:ℝ) < √2 / 2 := by positivity
  have b1 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.nb]; norm_num
  have c1 : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.nc]; norm_num
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  intro y
  have ib : ⟪b, y⟫_ℝ = √2 / 2 := by
    simp only [y, Mates.at', inner_add_right, real_inner_smul_right, b1, h.bc, Real.cos_pi_div_four]; ring
  have ic : ⟪c, y⟫_ℝ = √2 / 2 := by
    simp only [y, Mates.at', inner_add_right, real_inner_smul_right, c1, cb, Real.sin_pi_div_four]; ring
  refine ⟨?_, by simp [y, Mates.at', inner_add_right, real_inner_smul_right, h.ab, h.ac], by rw [ib]; exact s.ne', by rw [ic]; exact s.ne'⟩
  have : ‖y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [show y = Mates.at' b c (Real.pi / 4) from rfl]
    simp only [Mates.at', inner_add_left, real_inner_smul_left, ib, ic, Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  nlinarith [norm_nonneg y]

end TwoAverages.Examples
