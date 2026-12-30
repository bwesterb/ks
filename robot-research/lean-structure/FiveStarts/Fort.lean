import FiveStarts.Main
import Fields.Moving

/-!
# A critical system that needs three further rays (math-model 034d, the row of 36 rays)

`moving36` (library `Fields`): 36 rays in whole numbers.  Here, by kernel computation: every ray is needed
(`critical36`), the 19 bases (`bases36`), and for every base the exact number of further rays that give everything
(`cost36`): two for 11 bases, three for 8 (`three_for_eight`).  A set that is closed, contains the base and is not
everything shows that starts inside it are not enough (its complement is a *fort*, math-model 034d).
-/

namespace FiveStarts

open TriangleRules SevenStarts Fields

/-- Exactly `k` further vertices are needed next to `B`: some `k` give everything, fewer never do. -/
def Needs {V : Type} (G : SimpleGraph V) (B : Finset V) (k : ℕ) : Prop :=
  (∃ D : Finset V, D.card = k ∧ ∀ v, Built G (B ∪ D : Set V) v) ∧
    ∀ D : Finset V, (∀ v, Built G (B ∪ D : Set V) v) → k ≤ D.card

/-- The set of a bit pattern. -/
def bits (m : ℕ) : Finset (Fin 36) := Finset.univ.filter fun v => m.testBit v = true

/-- One base: `k` the number of further rays, bit patterns of the base and of the starts. -/
structure Cert where
  k : ℕ
  B : ℕ
  D : ℕ
  order : List (ℕ × ℕ × ℕ)
  sets : List ℕ

/-- For every ray a set of rays with colour 1, for the system without it. -/
def cols : List ℕ :=
    [11393344132, 2769564817, 2769564817, 9279644354, 2769564803, 55906010261, 691287171, 675035203, 4976674890,
    689713347, 691286211, 675033283, 689709763, 11358307477, 691287171, 11393311365, 683423811, 682178627,
    11393311365, 950351939, 682440771, 2769564803, 11358307477, 9279644234, 55906010261, 11360019077, 691287171,
    4911662136, 682440771, 21554660408, 21554660408, 4911662136, 2772567189, 2772567189, 4911662136, 21554660408]

/-- A base, further starts, the order in which they give all rays (each with two known neighbours), and closed sets
that contain the base; every set of starts with one ray less lies in one of them. -/
def certs : List Cert :=
  [
   ⟨3, 265, 671088642,
    [(2, 1, 3), (5, 1, 2), (12, 2, 3), (13, 5, 8), (15, 0, 1), (17, 12, 13), (18, 15, 17), (22, 8, 13), (33, 12,
    22), (34, 27, 29), (35, 5, 29), (9, 12, 17), (10, 8, 9), (11, 5, 9), (14, 13, 17), (19, 8, 10), (21, 9, 22),
    (23, 14, 33), (24, 5, 11), (25, 10, 18), (26, 14, 21), (28, 17, 19), (30, 26, 29), (31, 27, 34), (32, 12,
    24), (4, 1, 9), (6, 2, 10), (7, 3, 11), (16, 3, 4), (20, 16, 17)],
    [32749125631, 49257906175, 53151334809, 19999555993, 1291878665, 34495070617, 3222339993, 36508336537]⟩,
   ⟨2, 38, 671088640,
    [(34, 27, 29), (35, 5, 29), (30, 29, 35), (31, 27, 34), (26, 27, 30), (6, 2, 26), (14, 6, 26), (13, 5, 14),
    (17, 13, 14), (12, 2, 17), (15, 1, 17), (18, 15, 17), (25, 6, 18), (32, 12, 25), (33, 12, 32), (3, 2, 12),
    (7, 3, 14), (8, 3, 13), (9, 12, 17), (10, 6, 8), (11, 5, 7), (16, 3, 7), (19, 8, 10), (20, 16, 17), (21, 9,
    26), (22, 8, 13), (23, 7, 14), (24, 5, 11), (28, 17, 19), (0, 3, 8), (4, 1, 9)],
    [49257906175, 32749125631]⟩,
   ⟨2, 4108, 1207959552,
    [(26, 27, 30), (6, 2, 26), (14, 6, 26), (17, 12, 14), (7, 3, 14), (9, 12, 17), (10, 6, 9), (11, 7, 9), (13,
    14, 17), (16, 3, 7), (20, 16, 17), (21, 9, 26), (22, 13, 21), (23, 7, 14), (25, 6, 10), (28, 17, 20), (32,
    12, 25), (33, 12, 22), (4, 9, 16), (5, 2, 11), (8, 3, 10), (18, 17, 25), (19, 8, 10), (24, 5, 11), (31, 27,
    32), (34, 27, 31), (35, 5, 30), (0, 3, 8), (1, 2, 4), (15, 0, 1), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨2, 65672, 1207959552,
    [(26, 27, 30), (14, 7, 26), (23, 7, 14), (6, 14, 26), (2, 3, 6), (12, 2, 3), (17, 12, 14), (20, 16, 17), (28,
    17, 20), (33, 12, 23), (9, 12, 17), (10, 6, 9), (11, 7, 9), (13, 14, 17), (19, 10, 28), (21, 9, 26), (22, 13,
    21), (24, 11, 28), (25, 6, 10), (32, 12, 24), (4, 9, 16), (5, 2, 11), (8, 3, 10), (18, 17, 25), (31, 27, 32),
    (34, 27, 31), (35, 5, 30), (0, 3, 8), (1, 2, 4), (15, 0, 1), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨3, 2097680, 671088642,
    [(26, 21, 27), (30, 26, 29), (34, 27, 29), (35, 29, 30), (5, 1, 35), (11, 5, 9), (24, 5, 11), (31, 27, 34),
    (32, 24, 31), (2, 1, 5), (6, 2, 26), (10, 6, 9), (12, 2, 9), (14, 6, 26), (17, 9, 12), (25, 6, 10), (28, 17,
    24), (33, 12, 32), (3, 2, 12), (7, 3, 11), (8, 3, 10), (13, 5, 8), (15, 1, 17), (16, 3, 4), (18, 15, 17),
    (19, 8, 10), (20, 16, 17), (22, 8, 13), (23, 7, 14), (0, 3, 8)],
    [32749125631, 49257906175, 55501128209]⟩,
   ⟨3, 16779296, 671088642,
    [(2, 1, 5), (34, 27, 29), (35, 5, 29), (30, 29, 35), (31, 27, 34), (32, 24, 31), (12, 2, 32), (26, 27, 30),
    (33, 12, 32), (3, 2, 12), (6, 2, 26), (7, 3, 11), (9, 11, 12), (10, 6, 9), (14, 6, 7), (16, 3, 7), (17, 9,
    12), (20, 16, 17), (21, 9, 26), (22, 21, 33), (23, 7, 14), (25, 6, 10), (28, 17, 20), (4, 1, 9), (8, 3, 10),
    (13, 5, 8), (15, 1, 17), (18, 15, 17), (19, 8, 10), (0, 3, 8)],
    [49257906175, 32749125631, 60079212577]⟩,
   ⟨3, 33555520, 671088641,
    [(8, 0, 10), (19, 8, 10), (26, 6, 27), (30, 26, 29), (34, 27, 29), (35, 29, 30), (3, 0, 8), (14, 6, 26), (31,
    27, 34), (32, 25, 31), (2, 3, 6), (5, 2, 35), (7, 3, 14), (11, 5, 7), (12, 2, 3), (13, 5, 8), (16, 3, 7),
    (17, 12, 13), (18, 17, 25), (20, 16, 17), (22, 8, 13), (23, 7, 14), (24, 5, 11), (28, 17, 19), (33, 12, 22),
    (1, 2, 5), (4, 1, 16), (9, 4, 10), (15, 0, 1), (21, 4, 9)],
    [32749125631, 49257906175, 59827569728]⟩,
   ⟨3, 67125312, 671088642,
    [(2, 1, 6), (5, 1, 2), (13, 5, 14), (17, 13, 14), (30, 26, 29), (34, 27, 29), (35, 5, 29), (12, 2, 17), (15,
    1, 17), (18, 15, 17), (25, 6, 18), (31, 27, 34), (32, 12, 25), (33, 12, 32), (3, 2, 12), (7, 3, 14), (8, 3,
    13), (9, 12, 17), (10, 6, 8), (11, 5, 7), (16, 3, 7), (19, 8, 10), (20, 16, 17), (21, 9, 26), (22, 8, 13),
    (23, 7, 14), (24, 5, 11), (28, 17, 19), (0, 3, 8), (4, 1, 9)],
    [49257906175, 32749125631, 55501144129]⟩,
   ⟨3, 8405120, 671088641,
    [(3, 0, 7), (8, 0, 3), (13, 8, 14), (16, 3, 7), (17, 13, 14), (20, 16, 17), (22, 8, 13), (26, 14, 27), (28,
    17, 20), (30, 26, 29), (33, 22, 23), (34, 27, 29), (35, 29, 30), (5, 13, 35), (6, 14, 26), (10, 6, 8), (11,
    5, 7), (12, 3, 17), (15, 0, 17), (18, 15, 17), (19, 8, 10), (21, 22, 26), (24, 5, 11), (25, 6, 10), (31, 27,
    34), (32, 12, 24), (1, 5, 15), (2, 1, 3), (4, 1, 16), (9, 4, 10)],
    [32749125631, 49257906175, 55509532864]⟩,
   ⟨2, 525568, 1207959552,
    [(26, 27, 30), (6, 10, 26), (14, 6, 26), (25, 6, 10), (13, 8, 14), (17, 13, 14), (18, 17, 25), (22, 8, 13),
    (28, 17, 19), (9, 10, 17), (11, 9, 10), (12, 9, 17), (15, 17, 18), (20, 17, 28), (21, 9, 22), (24, 11, 28),
    (32, 12, 24), (33, 12, 22), (0, 8, 15), (2, 6, 12), (3, 0, 2), (4, 9, 21), (5, 2, 11), (7, 3, 11), (16, 3,
    4), (23, 7, 14), (31, 27, 32), (34, 27, 31), (35, 5, 30), (1, 2, 4), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨2, 4202752, 1207959552,
    [(26, 27, 30), (14, 13, 26), (17, 13, 14), (21, 22, 26), (6, 14, 26), (9, 17, 21), (10, 6, 8), (11, 9, 10),
    (12, 9, 17), (19, 8, 10), (25, 6, 10), (28, 17, 19), (32, 12, 25), (33, 12, 22), (2, 6, 12), (3, 2, 8), (4,
    9, 21), (5, 2, 11), (7, 3, 11), (16, 3, 4), (18, 17, 25), (20, 16, 17), (23, 7, 14), (24, 5, 11), (31, 27,
    32), (34, 27, 31), (35, 5, 30), (0, 3, 8), (1, 2, 4), (15, 0, 1), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨2, 3584, 1207959552,
    [(26, 27, 30), (6, 10, 26), (14, 6, 26), (17, 9, 14), (21, 9, 26), (25, 6, 10), (4, 9, 21), (7, 11, 14), (12,
    9, 17), (13, 14, 17), (16, 4, 7), (18, 17, 25), (20, 16, 17), (22, 13, 21), (23, 7, 14), (28, 17, 20), (32,
    12, 25), (33, 12, 22), (2, 6, 12), (3, 2, 7), (5, 2, 11), (8, 3, 10), (15, 17, 18), (19, 8, 10), (24, 5, 11),
    (31, 27, 32), (34, 27, 31), (35, 5, 30), (0, 3, 8), (1, 2, 4), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨2, 135680, 1207959552,
    [(26, 27, 30), (14, 17, 26), (21, 9, 26), (4, 9, 21), (6, 14, 26), (10, 6, 9), (11, 9, 10), (13, 14, 17),
    (22, 13, 21), (25, 6, 10), (32, 12, 25), (33, 12, 22), (2, 6, 12), (3, 2, 12), (5, 2, 11), (7, 3, 11), (8, 3,
    10), (16, 3, 4), (18, 17, 25), (19, 8, 10), (20, 16, 17), (23, 7, 14), (24, 5, 11), (28, 17, 19), (31, 27,
    32), (34, 27, 31), (35, 5, 30), (0, 3, 8), (1, 2, 4), (15, 0, 1), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨3, 12884905984, 671088641,
    [(3, 0, 12), (8, 0, 3), (22, 8, 33), (31, 27, 32), (34, 27, 29), (2, 3, 12), (13, 8, 22), (17, 12, 13), (5,
    2, 13), (9, 12, 17), (10, 8, 9), (11, 5, 9), (14, 13, 17), (15, 0, 17), (18, 15, 17), (19, 8, 10), (21, 9,
    22), (23, 14, 33), (24, 5, 11), (25, 10, 18), (26, 14, 21), (28, 17, 19), (30, 26, 29), (35, 5, 29), (1, 2,
    5), (4, 1, 9), (6, 2, 10), (7, 3, 11), (16, 3, 4), (20, 16, 17)],
    [32749125631, 49257906175, 68384460800]⟩,
   ⟨2, 155648, 671088640,
    [(26, 14, 27), (30, 26, 29), (34, 27, 29), (35, 29, 30), (5, 13, 35), (6, 14, 26), (31, 27, 34), (2, 5, 6),
    (12, 2, 17), (32, 12, 31), (33, 12, 32), (1, 2, 5), (3, 2, 12), (7, 3, 14), (8, 3, 13), (9, 12, 17), (10, 6,
    8), (11, 5, 7), (15, 1, 17), (16, 3, 7), (18, 15, 17), (19, 8, 10), (20, 16, 17), (21, 9, 26), (22, 8, 13),
    (23, 7, 14), (24, 5, 11), (25, 6, 10), (28, 17, 19), (0, 3, 8), (4, 1, 9)],
    [49257906175, 32749125631]⟩,
   ⟨2, 425984, 1207959552,
    [(26, 27, 30), (14, 17, 26), (6, 14, 26), (13, 14, 17), (25, 6, 18), (10, 6, 25), (8, 10, 13), (9, 10, 17),
    (11, 9, 10), (12, 9, 17), (19, 8, 10), (21, 9, 26), (22, 8, 13), (28, 17, 19), (32, 12, 25), (33, 12, 22),
    (0, 8, 15), (2, 6, 12), (3, 0, 2), (4, 9, 21), (5, 2, 11), (7, 3, 11), (16, 3, 4), (20, 16, 17), (23, 7, 14),
    (24, 5, 11), (31, 27, 32), (34, 27, 31), (35, 5, 30), (1, 2, 4), (29, 30, 34)],
    [49257906175, 32749125631]⟩,
   ⟨3, 269615104, 1207959553,
    [(15, 0, 17), (18, 15, 17), (26, 27, 30), (14, 17, 26), (6, 14, 26), (13, 14, 17), (25, 6, 18), (8, 0, 13),
    (10, 6, 8), (19, 8, 10), (22, 8, 13), (3, 0, 8), (7, 3, 14), (9, 10, 17), (11, 7, 9), (12, 3, 9), (16, 3, 7),
    (21, 9, 22), (23, 7, 14), (24, 11, 28), (32, 12, 24), (33, 12, 22), (2, 3, 6), (4, 9, 16), (5, 2, 11), (31,
    27, 32), (34, 27, 31), (35, 5, 30), (1, 2, 4), (29, 30, 34)],
    [32749125631, 49257906175, 53453684737, 20268351491, 1544708160, 34797420545, 3491135491, 36777132033]⟩,
   ⟨2, 19461570560, 1073741826,
    [(26, 27, 30), (29, 30, 34), (35, 29, 30), (5, 1, 35), (2, 1, 5), (6, 2, 26), (14, 6, 26), (13, 5, 14), (17,
    13, 14), (12, 2, 17), (15, 1, 17), (18, 15, 17), (25, 6, 18), (32, 12, 25), (33, 12, 32), (3, 2, 12), (7, 3,
    14), (8, 3, 13), (9, 12, 17), (10, 6, 8), (11, 5, 7), (16, 3, 7), (19, 8, 10), (20, 16, 17), (21, 9, 26),
    (22, 8, 13), (23, 7, 14), (24, 5, 11), (28, 17, 19), (0, 3, 8), (4, 1, 9)],
    [32749125631, 55499063561]⟩,
   ⟨2, 35970351104, 134217730,
    [(5, 1, 35), (26, 27, 30), (34, 27, 29), (2, 1, 5), (6, 2, 26), (14, 6, 26), (31, 27, 34), (13, 5, 14), (17,
    13, 14), (12, 2, 17), (15, 1, 17), (18, 15, 17), (25, 6, 18), (32, 12, 25), (33, 12, 32), (3, 2, 12), (7, 3,
    14), (8, 3, 13), (9, 12, 17), (10, 6, 8), (11, 5, 7), (16, 3, 7), (19, 8, 10), (20, 16, 17), (21, 9, 26),
    (22, 8, 13), (23, 7, 14), (24, 5, 11), (28, 17, 19), (0, 3, 8), (4, 1, 9)],
    [49257906175, 55499063561]⟩]

/-- The graph of right angles of the 36 rays. -/
noncomputable abbrev G36 : SimpleGraph (Fin 36) := orthGraph fun v => intRay (moving36 v)

lemma adj36 (v w : Fin 36) : G36.Adj v w ↔ joined v w = true := by
  rw [orthGraph_adj, int_orth, inner_intRay, Fin.sum_univ_three]
  exact and_congr_right fun _ => by norm_cast

/-- Follow the order: each new ray has two different known neighbours. -/
def follow : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | (v, a, b) :: L, m =>
    if h : v < 36 ∧ a < 36 ∧ b < 36 then
      if m.testBit a && m.testBit b && a != b && joined ⟨v, h.1⟩ ⟨a, h.2.1⟩ && joined ⟨v, h.1⟩ ⟨b, h.2.2⟩ then
        follow L (m ||| 2 ^ v)
      else m
    else m

lemma follow_sound {K : Set (Fin 36)} : ∀ (L : List (ℕ × ℕ × ℕ)) (m : ℕ),
    (∀ v : Fin 36, m.testBit v = true → Built G36 K v) →
    ∀ v : Fin 36, (follow L m).testBit v = true → Built G36 K v := by
  intro L
  induction L with
  | nil => intro m h; exact h
  | cons s L ih =>
    obtain ⟨u, a, b⟩ := s
    intro m h
    unfold follow
    split_ifs with h1 h2
    · refine ih _ fun v hv => ?_
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      obtain ⟨⟨⟨⟨ha, hb⟩, ab⟩, ua⟩, ub⟩ := h2
      rw [Nat.testBit_or, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact h v hv
      · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hv
        have e : v = ⟨u, h1.1⟩ := Fin.ext hv.symm
        rw [e]
        exact .step (h ⟨a, h1.2.1⟩ ha) (h ⟨b, h1.2.2⟩ hb) (fun e => ab (congrArg Fin.val e)) ((adj36 _ _).2 ua)
          ((adj36 _ _).2 ub)
    · exact h
    · exact h

/-- `S` contains `B`, is closed, and is not everything. -/
def Stop (B S : ℕ) : Prop := (∀ v : Fin 36, B.testBit v = true → S.testBit v = true) ∧
  (∀ v : Fin 36, S.testBit v = true ∨
    (Finset.univ.filter fun i : Fin 36 => (joined v i && S.testBit i) = true).card ≤ 1) ∧
  ∃ v : Fin 36, S.testBit v = false

instance (B S : ℕ) : Decidable (Stop B S) := by unfold Stop; infer_instance

lemma Stop.closed {B S : ℕ} (h : Stop B S) : Closed G36 (bits S) := by
  intro a ha b hb v ab va vb
  simp only [bits, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  refine (h.2.1 v).resolve_right fun hc => ab (Finset.card_le_one.1 hc a ?_ b ?_)
  · simp [(adj36 _ _).1 va, ha]
  · simp [(adj36 _ _).1 vb, hb]

lemma Stop.not_all {B S : ℕ} (h : Stop B S) {D : Finset (Fin 36)} (hD : D ⊆ bits S) :
    ¬∀ v, Built G36 (bits B ∪ D : Set (Fin 36)) v := by
  intro hv
  obtain ⟨v, h0⟩ := h.2.2
  have := h.closed.built ((hv v).mono fun w hw => .known (by
    rcases hw with hw | hw
    · have : w ∈ bits B := hw
      simp only [bits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at this ⊢
      exact h.1 w this
    · exact hD hw))
  simp [bits, h0] at this

/-- What is checked for one base. -/
def Good (c : Cert) : Prop := (bits c.D).card = c.k ∧ follow c.order (c.B ||| c.D) = 2 ^ 36 - 1 ∧
  (∀ S ∈ c.sets, Stop c.B S) ∧
  (c.k = 3 ∧ (∀ a b : Fin 36, ∃ S ∈ c.sets, S.testBit a = true ∧ S.testBit b = true) ∨
    c.k = 2 ∧ ∀ a : Fin 36, ∃ S ∈ c.sets, S.testBit a = true)

instance (c : Cert) : Decidable (Good c) := by unfold Good; infer_instance

lemma Good.needs {c : Cert} (h : Good c) : Needs G36 (bits c.B) c.k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨bits c.D, h1, fun v => ?_⟩, fun D hD => ?_⟩
  · refine follow_sound c.order (c.B ||| c.D) (fun v hv => .known ?_) v ?_
    · rw [Nat.testBit_or, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact Or.inl (by simp [bits, hv])
      · exact Or.inr (by simp [bits, hv])
    · rw [h2, Nat.testBit_two_pow_sub_one]; simp
  · by_contra hlt
    push Not at hlt
    rcases h4 with ⟨k3, h4⟩ | ⟨k2, h4⟩
    · obtain ⟨a, b, hab⟩ : ∃ a b, D ⊆ {a, b} := by
        rcases Nat.lt_or_ge D.card 2 with h | h
        · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 (Nat.le_of_lt_succ h)
          exact ⟨a, a, ha.trans (by simp)⟩
        · obtain ⟨a, b, -, e⟩ := Finset.card_eq_two.1 (by omega : D.card = 2)
          exact ⟨a, b, e.le⟩
      obtain ⟨S, hS, ha, hb⟩ := h4 a b
      refine (h3 S hS).not_all (hab.trans fun v hv => ?_) hD
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp [bits, ha]
      · rw [Finset.mem_singleton.1 hv]; simp [bits, hb]
    · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : D.card ≤ 1)
      obtain ⟨S, hS, h⟩ := h4 a
      refine (h3 S hS).not_all (ha.trans fun v hv => ?_) hD
      rw [Finset.mem_singleton.1 hv]; simp [bits, h]

lemma good_all : ∀ c ∈ certs, Good c := by decide +kernel

/-- The 19 patterns are bases, and there are no others. -/
lemma certs_tri : ∀ c ∈ certs, (bits c.B).card = 3 ∧
    ∀ a ∈ bits c.B, ∀ b ∈ bits c.B, a ≠ b → joined a b = true := by decide +kernel

lemma tri_certs : ∀ a b : Fin 36, joined a b = true → ∀ c : Fin 36, joined a c = true → joined b c = true →
    ∃ q ∈ certs, q.B.testBit a = true ∧ q.B.testBit b = true ∧ q.B.testBit c = true := by decide +kernel

/-- **The bases of the 36 rays.** -/
theorem bases36 (B : Finset (Fin 36)) : G36.IsNClique 3 B ↔ ∃ c ∈ certs, B = bits c.B := by
  constructor
  · intro h
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    obtain ⟨q, hq, h1, h2, h3⟩ := tri_certs a b ((adj36 _ _).1 ab) c ((adj36 _ _).1 ac) ((adj36 _ _).1 bc)
    refine ⟨q, hq, Finset.eq_of_subset_of_card_le ?_ (by rw [(certs_tri q hq).1, h.card_eq])⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [bits, *]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := certs_tri c hc
    exact ⟨fun a ha b hb ab => (adj36 _ _).2 (h2 a ha b hb ab), h1⟩

lemma cols_check : ∀ q : Fin 36, (cols.getD q 0).testBit q = false ∧
    (∀ v w : Fin 36, (cols.getD q 0).testBit v = true → (cols.getD q 0).testBit w = true → joined v w = false) ∧
    ∀ c ∈ certs, c.B.testBit q = true ∨ ∃ v : Fin 36, c.B.testBit v = true ∧ (cols.getD q 0).testBit v = true := by
  decide +kernel

open Classical in
/-- `Critical` with triangles instead of `cliqueFinset`. -/
lemma critical_of {V : Type} [Fintype V] {G : SimpleGraph V}
    (h1 : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → ∃ t, G.IsNClique 3 t ∧ ∀ v ∈ t, v ∉ c)
    (h2 : ∀ q, ∃ c : Set V, q ∉ c ∧ (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧
      ∀ t, G.IsNClique 3 t → q ∉ t → ∃ v ∈ t, v ∈ c) : Critical G := by
  refine ⟨fun c hc => ?_, fun q => ?_⟩
  · obtain ⟨t, ht, h⟩ := h1 c hc
    exact ⟨t, SimpleGraph.mem_cliqueFinset_iff.2 ht, h⟩
  · obtain ⟨c, a, b, h⟩ := h2 q
    exact ⟨c, a, b, fun t ht => h t (SimpleGraph.mem_cliqueFinset_iff.1 ht)⟩

/-- **Every one of the 36 rays is needed.** -/
theorem critical36 : Critical G36 := by
  refine critical_of (fun c hc => ?_) fun q => ?_
  · obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, hu, hv, hw⟩ := moving36_isKS.uncolourable c
      fun v hv w hw vw h => hc v hv w hw ⟨vw, h⟩
    refine ⟨{u, v, w}, ?_, fun z hz => ?_⟩
    · exact SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, h1⟩, ⟨uw, h2⟩, ⟨vw, h3⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · obtain ⟨h1, h2, h3⟩ := cols_check q
    refine ⟨{v | (cols.getD q 0).testBit v = true}, fun h => by
      have h : _ = true := h
      rw [h1] at h; simp at h, fun v hv w hw vw => ?_, fun t ht hq => ?_⟩
    · have := h2 v w hv hw
      rw [(adj36 _ _).1 vw] at this; simp at this
    · obtain ⟨c, hc, rfl⟩ := (bases36 t).1 ht
      rcases h3 c hc with h | ⟨v, h, h'⟩
      · exact absurd (by simp [bits, h]) hq
      · exact ⟨v, by simp [bits, h], h'⟩

lemma Needs.unique {V : Type} {G : SimpleGraph V} {B : Finset V} {k l : ℕ} (h : Needs G B k) (h' : Needs G B l) :
    k = l := by
  obtain ⟨D, e, hD⟩ := h.1
  obtain ⟨D', e', hD'⟩ := h'.1
  exact le_antisymm (e' ▸ h.2 D' hD') (e ▸ h'.2 D hD)

/-- **Two or three further rays for every base.** -/
theorem cost36 (B : Finset (Fin 36)) (hB : G36.IsNClique 3 B) : Needs G36 B 2 ∨ Needs G36 B 3 := by
  obtain ⟨c, hc, rfl⟩ := (bases36 B).1 hB
  have h := good_all c hc
  rcases h.2.2.2 with ⟨h3, -⟩ | ⟨h2, -⟩
  · right; exact h3 ▸ h.needs
  · left; exact h2 ▸ h.needs

lemma counts : ((certs.map fun c => bits c.B).toFinset).card = 19 ∧
    (((certs.filter fun c => c.k = 3).map fun c => bits c.B).toFinset).card = 8 := by decide +kernel

/-- **19 bases, and three further rays are needed for exactly eight of them.** -/
theorem three_for_eight : {B | G36.IsNClique 3 B}.ncard = 19 ∧
    {B | G36.IsNClique 3 B ∧ Needs G36 B 3}.ncard = 8 := by
  obtain ⟨h1, h2⟩ := counts
  rw [← h1, ← h2, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  constructor <;> congr 1 <;> ext B
  · simp only [Set.mem_ofPred_eq, bases36, List.coe_toFinset, List.mem_map]
    exact exists_congr fun c => and_congr_right fun _ => eq_comm
  · simp only [Set.mem_ofPred_eq, bases36, List.coe_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      exact ⟨c, ⟨hc, (good_all c hc).needs.unique h⟩, rfl⟩
    · rintro ⟨c, ⟨hc, h3⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, h3 ▸ (good_all c hc).needs⟩

/-- **No bound below three for all critical systems** (math-model 034d): 36 rays in whole numbers, a
Kochen-Specker system in which every ray is needed, and the base `0, 3, 8` needs exactly three further rays. -/
theorem three_can_be_needed : IsKS (fun v => intRay (moving36 v)) ∧ Critical G36 ∧
    G36.IsNClique 3 {0, 3, 8} ∧ Needs G36 {0, 3, 8} 3 := by
  have h : ∃ c ∈ certs, c.k = 3 ∧ ({0, 3, 8} : Finset (Fin 36)) = bits c.B := by decide +kernel
  obtain ⟨c, hc, h3, e⟩ := h
  exact ⟨moving36_isKS, critical36, (bases36 _).2 ⟨c, hc, e⟩, by rw [e, ← h3]; exact (good_all c hc).needs⟩

end FiveStarts
