import SevenApart.Statement
import Mathlib.Data.List.GetD

/-!
# Four contexts with two available members each (027e, section 1)

`four_edges`: in a graph without a 4-cycle, four edges (repetitions and common ends allowed) of which none lies in a triangle with
an end of one of the four have an independent set of ends that meets them all.  Proof by computation: between two of the edges
there are nine possible relations; the 9³ relations of three edges are filtered, and of the 9⁶ of four edges only 48 (six
contacts, both ends of every edge used) stop all 16 choices.  Each of these has a 4-cycle.

`four_triples`: the hand lemma of the text, for triangles of any graph without a 4-cycle.
-/

namespace SevenApart

/-! ### The computation -/

/-- Relation between end `p` of the first edge and end `q` of the second: 0 different and not joined, 1 joined, 2 equal,
3 not joined.  Codes: 0 nothing, 1-4 one contact, 5-8 one common end. -/
def gg (r p q : ℕ) : ℕ :=
  bif Nat.beq r 0 then 0 else bif Nat.ble r 4 then (bif Nat.beq r (2 * p + q + 1) then 1 else 0) else
    bif Nat.beq r (2 * p + q + 5) then 2 else bif Nat.beq ((r - 5) / 2) p || Nat.beq ((r - 5) % 2) q then 1 else 3

/-- The relation of two of the points `0, 1 | 2, 3 | 4, 5 | 6, 7`, `r i j` being the code of the edges `i < j`. -/
def RR (r : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  bif Nat.beq (a / 2) (b / 2) then (bif Nat.beq a b then 2 else 1) else
    bif Nat.blt (a / 2) (b / 2) then gg (r (a / 2) (b / 2)) (a % 2) (b % 2) else gg (r (b / 2) (a / 2)) (b % 2) (a % 2)

def clash (m n : ℕ) : Bool :=
  (Nat.beq m 1 && (Nat.beq n 0 || Nat.beq n 2)) || (Nat.beq m 0 && Nat.beq n 2)

/-- A contradiction among the relations: equal points with different relations to a third, a triangle on one of the edges,
a 4-cycle. -/
def bad (R : ℕ → ℕ → ℕ) (n : ℕ) : Bool :=
  ((List.range (2 * n)).any fun a => (List.range (2 * n)).any fun b => Nat.beq (R a b) 2 &&
    (List.range (2 * n)).any fun c => clash (R a c) (R b c)) ||
  ((List.range n).any fun i => (List.range (2 * n)).any fun a => Nat.beq (R (2 * i) a) 1 &&
    (List.range (2 * n)).any fun b => Nat.beq (R a b) 2 && Nat.beq (R (2 * i + 1) b) 1) ||
  ((List.range (2 * n)).any fun a => (List.range (2 * n)).any fun b => Nat.beq (R a b) 1 &&
    (List.range (2 * n)).any fun c => Nat.beq (R b c) 1 && Nat.ble (R a c) 1 &&
      (List.range (2 * n)).any fun d => Nat.beq (R c d) 1 && Nat.beq (R d a) 1 && Nat.ble (R b d) 1)

def all9 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8

theorem all9_sound {f : ℕ → Bool} (h : all9 f = true) : ∀ r < 9, f r = true := by
  simp only [all9, Bool.and_eq_true] at h
  intro r hr
  interval_cases r <;> tauto

def code3 (x y z : ℕ) (i j : ℕ) : ℕ := bif Nat.beq i 0 then (bif Nat.beq j 1 then x else y) else z

/-- Bit `81 x + 9 y + z`: the relations `x`, `y`, `z` of three edges are free of contradictions. -/
def T3 : ℕ := 1590580609975597284899307311196171989227241905495279551826635789017505249806913848552335323652793219586907026142223656941583986039322667929800036472188808719467778426543866905269669724219735464008392848255998426099924991

def t3 (x y z : ℕ) : Bool := Nat.testBit T3 (81 * x + 9 * y + z)

theorem t3_ok : (all9 fun x => all9 fun y => all9 fun z => t3 x y z || bad (RR (code3 x y z)) 3) = true := by decide +kernel

def bitn (i n : ℕ) : ℕ := (n / 2 ^ i) % 2

/-- The choices `n < 16` (end `bitn i n` of edge `i`) that code `c` between the edges `i`, `j` forbids. -/
def kill (i j c : ℕ) : ℕ := (List.range 16).foldr (fun n s => bif Nat.beq (gg c (bitn i n) (bitn j n)) 1 then 2 ^ n + s else s) 0

theorem kill_ok : ((List.range 4).all fun i => (List.range 4).all fun j => all9 fun c => (List.range 16).all fun n =>
    Nat.testBit (kill i j c) n || !Nat.beq (gg c (bitn i n) (bitn j n)) 1) = true := by decide +kernel

/-- `kill` as a table: row `(i, j)`, entry `c`. -/
def K (l : List ℕ) (c : ℕ) : ℕ := l.getD c 0

def code4 (a b c d e f : ℕ) (i j : ℕ) : ℕ :=
  bif Nat.beq i 0 then (bif Nat.beq j 1 then a else bif Nat.beq j 2 then b else c) else
    bif Nat.beq i 1 then (bif Nat.beq j 2 then d else e) else f

def kt (i j : ℕ) : List ℕ := (List.range 9).map (kill i j)

def main4 (k01 k02 k03 k12 k13 k23 : List ℕ) : Bool :=
  all9 fun a => all9 fun b => all9 fun d => !t3 a b d || (all9 fun c => all9 fun e => !t3 a c e ||
    (all9 fun f => !t3 b c f || !t3 d e f ||
      !Nat.beq ((((((K k01 a) ||| (K k02 b)) ||| (K k12 d)) ||| (K k03 c)) ||| (K k13 e)) ||| (K k23 f)) 65535 ||
        bad (RR (code4 a b c d e f)) 4))

def k01 : List ℕ := [0, 4369, 17476, 8738, 34952, 26214, 39321, 39321, 26214]

def k02 : List ℕ := [0, 1285, 20560, 2570, 41120, 23130, 42405, 42405, 23130]

def k03 : List ℕ := [0, 85, 21760, 170, 43520, 21930, 43605, 43605, 21930]

def k12 : List ℕ := [0, 771, 12336, 3084, 49344, 15420, 50115, 50115, 15420]

def k13 : List ℕ := [0, 51, 13056, 204, 52224, 13260, 52275, 52275, 13260]

def k23 : List ℕ := [0, 15, 3840, 240, 61440, 4080, 61455, 61455, 4080]

theorem kt_ok : k01 = kt 0 1 ∧ k02 = kt 0 2 ∧ k03 = kt 0 3 ∧ k12 = kt 1 2 ∧ k13 = kt 1 3 ∧ k23 = kt 2 3 := by decide +kernel

theorem main4_ok : main4 k01 k02 k03 k12 k13 k23 = true := by decide +kernel


/-! ### What the computation means -/

variable {W : Type*} {G : SimpleGraph W}

/-- The meaning of the relation numbers. -/
def Rel (G : SimpleGraph W) (x y : W) : ℕ → Prop
  | 0 => x ≠ y ∧ ¬G.Adj x y
  | 1 => G.Adj x y
  | 2 => x = y
  | _ => ¬G.Adj x y

theorem Rel.symm {x y : W} {k : ℕ} (h : Rel G x y k) : Rel G y x k := by
  match k with
  | 0 => exact ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  | 1 => exact SimpleGraph.Adj.symm h
  | 2 => exact Eq.symm h
  | n + 3 => exact fun h' => (show ¬G.Adj x y from h) h'.symm

theorem Rel.not_adj {x y : W} {k : ℕ} (h : Rel G x y k) (hk : k ≠ 1) : ¬G.Adj x y := by
  match k with
  | 0 => exact h.2
  | 1 => exact absurd rfl hk
  | 2 => exact fun h' => h'.ne h
  | n + 3 => exact h

theorem Rel.ne {x y : W} {k : ℕ} (h : Rel G x y k) (hk : k ≤ 1) : x ≠ y := by
  match k with
  | 0 => exact h.1
  | 1 => exact SimpleGraph.Adj.ne h
  | n + 2 => omega

theorem clash_sound {x y : W} {m n : ℕ} (h : clash m n = true) (h1 : Rel G x y m) (h2 : Rel G x y n) : False := by
  simp only [clash, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact h2.2 h1
  · exact SimpleGraph.Adj.ne h1 h2
  · exact h1.1 h2

theorem bad_sound (hG : NoSquare G) (Q : ℕ → W) (n : ℕ) (R : ℕ → ℕ → ℕ)
    (hR : ∀ a < 2 * n, ∀ b < 2 * n, Rel G (Q a) (Q b) (R a b))
    (tri : ∀ i < n, ∀ a < 2 * n, G.Adj (Q (2 * i)) (Q a) → ¬G.Adj (Q (2 * i + 1)) (Q a)) : bad R n ≠ true := by
  intro h
  simp only [bad, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.mem_range] at h
  rcases h with (⟨a, ha, b, hb, h1, c, hc, h2⟩ | ⟨i, hi, a, ha, h1, b, hb, h2, h3⟩) | ⟨a, ha, b, hb, h1, c, hc, ⟨h2, h3⟩, d, hd, ⟨h4, h5⟩, h6⟩
  · have e : Q a = Q b := by have := hR a ha b hb; rw [h1] at this; exact this
    have := hR b hb c hc
    rw [← e] at this
    exact clash_sound h2 (hR a ha c hc) this
  · have e1 := hR (2 * i) (by omega) a ha
    have e2 := hR a ha b hb
    have e3 := hR (2 * i + 1) (by omega) b hb
    rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
    rw [← show Q a = Q b from e2] at e3
    exact tri i hi a ha e1 e3
  · have e1 := hR a ha b hb
    have e2 := hR b hb c hc
    have e3 := hR c hc d hd
    have e4 := hR d hd a ha
    rw [h1] at e1; rw [h2] at e2; rw [h4] at e3; rw [h5] at e4
    exact hG _ _ _ _ ((hR a ha c hc).ne h3) ((hR b hb d hd).ne h6) e1 e2 e3 e4

/-- Two edges, neither in a triangle with an end of the other: one of the nine codes describes them. -/
theorem exists_code (hG : NoSquare G) (P P' : ℕ → W) (h : G.Adj (P 0) (P 1)) (h' : G.Adj (P' 0) (P' 1))
    (tri : ∀ q < 2, G.Adj (P 0) (P' q) → ¬G.Adj (P 1) (P' q)) (tri' : ∀ p < 2, G.Adj (P' 0) (P p) → ¬G.Adj (P' 1) (P p)) :
    ∃ r < 9, ∀ p < 2, ∀ q < 2, Rel G (P p) (P' q) (gg r p q) := by
  have t0 := tri 0 (by norm_num)
  have t1 := tri 1 (by norm_num)
  have t0' := tri' 0 (by norm_num)
  have t1' := tri' 1 (by norm_num)
  have fin : ∀ r, Rel G (P 0) (P' 0) (gg r 0 0) → Rel G (P 0) (P' 1) (gg r 0 1) → Rel G (P 1) (P' 0) (gg r 1 0) →
      Rel G (P 1) (P' 1) (gg r 1 1) → ∀ p < 2, ∀ q < 2, Rel G (P p) (P' q) (gg r p q) := by
    intro r a b c d p hp q hq
    interval_cases p <;> interval_cases q <;> assumption
  by_cases e00 : P 0 = P' 0
  · rw [← e00] at h' t0 t0' t1'
    refine ⟨5, by norm_num, fin 5 e00 h' (e00 ▸ h.symm) ?_⟩
    exact fun k => t1 h' k
  by_cases e01 : P 0 = P' 1
  · rw [← e01] at h' t1 t0' t1'
    refine ⟨6, by norm_num, fin 6 h'.symm e01 ?_ (e01 ▸ h.symm)⟩
    exact fun k => t0 h'.symm k
  by_cases e10 : P 1 = P' 0
  · rw [← e10] at h' t0 t0' t1'
    refine ⟨7, by norm_num, fin 7 (e10 ▸ h) ?_ e10 h'⟩
    exact fun k => t1 k h'
  by_cases e11 : P 1 = P' 1
  · rw [← e11] at h' t1 t0' t1'
    refine ⟨8, by norm_num, fin 8 ?_ (e11 ▸ h) h'.symm e11⟩
    exact fun k => t0 k h'.symm
  have s1 : G.Adj (P 0) (P' 0) → ¬G.Adj (P 1) (P' 1) := fun a b => hG _ _ _ _ e01 e10 h b h'.symm a.symm
  have s2 : G.Adj (P 0) (P' 1) → ¬G.Adj (P 1) (P' 0) := fun a b => hG _ _ _ _ e00 e11 h b h' a.symm
  have u0 : G.Adj (P 0) (P' 0) → ¬G.Adj (P 0) (P' 1) := fun a b => t0' a.symm b.symm
  have u1 : G.Adj (P 1) (P' 0) → ¬G.Adj (P 1) (P' 1) := fun a b => t1' a.symm b.symm
  by_cases a00 : G.Adj (P 0) (P' 0)
  · exact ⟨1, by norm_num, fin 1 a00 ⟨e01, u0 a00⟩ ⟨e10, t0 a00⟩ ⟨e11, s1 a00⟩⟩
  by_cases a01 : G.Adj (P 0) (P' 1)
  · exact ⟨2, by norm_num, fin 2 ⟨e00, a00⟩ a01 ⟨e10, s2 a01⟩ ⟨e11, t1 a01⟩⟩
  by_cases a10 : G.Adj (P 1) (P' 0)
  · exact ⟨3, by norm_num, fin 3 ⟨e00, a00⟩ ⟨e01, a01⟩ a10 ⟨e11, u1 a10⟩⟩
  by_cases a11 : G.Adj (P 1) (P' 1)
  · exact ⟨4, by norm_num, fin 4 ⟨e00, a00⟩ ⟨e01, a01⟩ ⟨e10, a10⟩ a11⟩
  exact ⟨0, by norm_num, fin 0 ⟨e00, a00⟩ ⟨e01, a01⟩ ⟨e10, a10⟩ ⟨e11, a11⟩⟩

theorem bitn_lt (i n : ℕ) : bitn i n < 2 := Nat.mod_lt _ (by norm_num)

/-- The relations of the points of some of the edges follow from the codes. -/
theorem RR_sound (P : ℕ → ℕ → W) (σ : ℕ → ℕ) (n : ℕ) (r : ℕ → ℕ → ℕ) (hadj : ∀ i < n, G.Adj (P (σ i) 0) (P (σ i) 1))
    (hr : ∀ i j, i < j → j < n → ∀ p < 2, ∀ q < 2, Rel G (P (σ i) p) (P (σ j) q) (gg (r i j) p q)) :
    ∀ a < 2 * n, ∀ b < 2 * n, Rel G (P (σ (a / 2)) (a % 2)) (P (σ (b / 2)) (b % 2)) (RR r a b) := by
  intro a ha b hb
  have a2 := Nat.mod_lt a (show 0 < 2 by norm_num)
  have b2 := Nat.mod_lt b (show 0 < 2 by norm_num)
  unfold RR
  by_cases h : a / 2 = b / 2
  · rw [Eq.mpr Nat.beq_eq h, Bool.cond_true, ← h]
    by_cases h1 : a = b
    · rw [Eq.mpr Nat.beq_eq h1, Bool.cond_true, h1]; exact rfl
    · rw [Bool.eq_false_iff.2 (fun h => h1 (Eq.mp Nat.beq_eq h)), Bool.cond_false]
      have hA := hadj (a / 2) (by omega)
      rcases (by omega : a % 2 = 0 ∧ b % 2 = 1 ∨ a % 2 = 1 ∧ b % 2 = 0) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      · exact hA
      · exact hA.symm
  · rw [Bool.eq_false_iff.2 (fun h' => h (Eq.mp Nat.beq_eq h')), Bool.cond_false]
    rcases lt_or_gt_of_ne h with h1 | h1
    · rw [Eq.mpr Nat.blt_eq h1, Bool.cond_true]
      exact hr _ _ h1 (by omega) _ a2 _ b2
    · rw [Bool.eq_false_iff.2 (fun h' => absurd (Eq.mp Nat.blt_eq h') (by omega)), Bool.cond_false]
      exact (hr _ _ h1 (by omega) _ b2 _ a2).symm

/-- **Four edges.**  `P i 0`, `P i 1` are the ends of edge `i`. -/
theorem four_edges (hG : NoSquare G) (P : ℕ → ℕ → W) (hadj : ∀ i < 4, G.Adj (P i 0) (P i 1))
    (tri : ∀ i < 4, ∀ j < 4, ∀ q < 2, G.Adj (P i 0) (P j q) → ¬G.Adj (P i 1) (P j q)) :
    ∃ s : ℕ → ℕ, (∀ i, s i < 2) ∧ ∀ i < 4, ∀ j < 4, ¬G.Adj (P i (s i)) (P j (s j)) := by
  have ex : ∀ i j, ∃ r, i < 4 → j < 4 → r < 9 ∧ ∀ p < 2, ∀ q < 2, Rel G (P i p) (P j q) (gg r p q) := by
    intro i j
    by_cases h : i < 4 ∧ j < 4
    · obtain ⟨r, h1, h2⟩ := exists_code hG (P i) (P j) (hadj i h.1) (hadj j h.2) (tri i h.1 j h.2) (tri j h.2 i h.1)
      exact ⟨r, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r hr using ex
  have three : ∀ i j k, i < 4 → j < 4 → k < 4 → t3 (r i j) (r i k) (r j k) = true := by
    intro i j k hi hj hk
    have := all9_sound (all9_sound (all9_sound t3_ok _ (hr i j hi hj).1) _ (hr i k hi hk).1) _ (hr j k hj hk).1
    rw [Bool.or_eq_true] at this
    refine this.resolve_right ?_
    let σ : ℕ → ℕ := fun n => if n = 0 then i else if n = 1 then j else k
    have hσ : ∀ n, σ n < 4 := fun n => by simp only [σ]; split_ifs <;> assumption
    refine bad_sound hG (fun a => P (σ (a / 2)) (a % 2)) 3 _ (RR_sound P σ 3 _ (fun n _ => hadj _ (hσ n)) ?_) ?_
    · intro a b hab hb p hp q hq
      rcases (by omega : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hr i j hi hj).2 p hp q hq
      · exact (hr i k hi hk).2 p hp q hq
      · exact (hr j k hj hk).2 p hp q hq
    · intro n hn a ha h1 h2
      have e1 : 2 * n / 2 = n := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      have e3 : 2 * n % 2 = 0 := by omega
      have e4 : (2 * n + 1) % 2 = 1 := by omega
      simp only [e1, e2, e3, e4] at h1 h2
      exact tri _ (hσ n) _ (hσ _) _ (Nat.mod_lt _ (by norm_num)) h1 h2
  have m := main4_ok
  have m := all9_sound (all9_sound (all9_sound m _ (hr 0 1 (by norm_num) (by norm_num)).1) _ (hr 0 2 (by norm_num) (by norm_num)).1) _ (hr 1 2 (by norm_num) (by norm_num)).1
  rw [three 0 1 2 (by norm_num) (by norm_num) (by norm_num), Bool.not_true, Bool.false_or] at m
  have m := all9_sound (all9_sound m _ (hr 0 3 (by norm_num) (by norm_num)).1) _ (hr 1 3 (by norm_num) (by norm_num)).1
  rw [three 0 1 3 (by norm_num) (by norm_num) (by norm_num), Bool.not_true, Bool.false_or] at m
  have m := all9_sound m _ (hr 2 3 (by norm_num) (by norm_num)).1
  rw [three 0 2 3 (by norm_num) (by norm_num) (by norm_num), three 1 2 3 (by norm_num) (by norm_num) (by norm_num), Bool.not_true, Bool.false_or, Bool.false_or,
    Bool.or_eq_true] at m
  have m := m.resolve_right (by
    refine bad_sound hG (fun a => P (a / 2) (a % 2)) 4 _ (RR_sound P id 4 _ (fun n h => hadj n h) ?_) ?_
    · intro a b hab hb p hp q hq
      rcases (by omega : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 ∨ a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 3) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact (hr _ _ (by norm_num) (by norm_num)).2 p hp q hq
    · intro n hn a ha h1 h2
      have e1 : 2 * n / 2 = n := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      have e3 : 2 * n % 2 = 0 := by omega
      have e4 : (2 * n + 1) % 2 = 1 := by omega
      simp only [e1, e2, e3, e4] at h1 h2
      exact tri _ hn _ (by omega) _ (Nat.mod_lt _ (by norm_num)) h1 h2)
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq] at m
  -- a choice that is not forbidden
  obtain ⟨n, hn, hb⟩ : ∃ n < 16, Nat.testBit (((((K k01 (r 0 1) ||| K k02 (r 0 2)) ||| K k12 (r 1 2)) ||| K k03 (r 0 3)) |||
      K k13 (r 1 3)) ||| K k23 (r 2 3)) n = false := by
    by_contra hcon
    push Not at hcon
    have bd : ∀ l ∈ [k01, k02, k12, k03, k13, k23], ∀ c, K l c < 2 ^ 16 := by
      intro l hl c
      have : ∀ l ∈ [k01, k02, k12, k03, k13, k23], ∀ y ∈ l, y < 2 ^ 16 := by decide +kernel
      unfold K
      rcases lt_or_ge c l.length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact this l hl _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ h]; norm_num
    apply m
    refine Nat.eq_of_testBit_eq fun n => ?_
    rcases lt_or_ge n 16 with h | h
    · have := hcon n h
      rw [Bool.ne_false_iff.1 this]
      interval_cases n <;> rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) h)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))]
      refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_) ?_ <;>
        exact bd _ (by simp) _
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hb
  have kl : ∀ i j, i < 4 → j < 4 → Nat.testBit (K (kt i j) (r i j)) n = false → ¬G.Adj (P i (bitn i n)) (P j (bitn j n)) := by
    intro i j hi hj h
    have hc := (hr i j hi hj).1
    have h1 : K (kt i j) (r i j) = kill i j (r i j) := by
      unfold K kt; rw [List.getD_eq_getElem _ _ (by simpa using hc)]; simp
    rw [h1] at h
    have k := kill_ok
    rw [List.all_eq_true] at k
    have k := k i (List.mem_range.2 hi)
    rw [List.all_eq_true] at k
    have k := all9_sound (k j (List.mem_range.2 hj)) _ hc
    rw [List.all_eq_true] at k
    have k := k n (List.mem_range.2 hn)
    rw [h, Bool.false_or, Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq] at k
    exact ((hr i j hi hj).2 _ (bitn_lt i n) _ (bitn_lt j n)).not_adj k
  obtain ⟨e01, e02, e03, e12, e13, e23⟩ := kt_ok
  rw [e01, e02, e03, e12, e13, e23] at hb
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, h03⟩, h13⟩, h23⟩ := hb
  refine ⟨fun i => bitn i n, fun i => bitn_lt i n, ?_⟩
  have lt : ∀ i j, i < j → j < 4 → ¬G.Adj (P i (bitn i n)) (P j (bitn j n)) := by
    intro i j hij hj
    rcases (by omega : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 3) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact kl 0 1 (by norm_num) hj h01
    · exact kl 0 2 (by norm_num) hj h02
    · exact kl 1 2 (by norm_num) hj h12
    · exact kl 0 3 (by norm_num) hj h03
    · exact kl 1 3 (by norm_num) hj h13
    · exact kl 2 3 (by norm_num) hj h23
  intro i hi j hj h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact lt i j h1 hj h
  · subst h1; exact h.ne rfl
  · exact lt j i h1 hi h.symm

/-! ### Triples -/

/-- Two different triangles have at most one common point. -/
theorem triangle_share (hG : NoSquare G) {s t : Finset W} (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t) (hst : s ≠ t) {a b : W}
    (ha : a ∈ s) (hb : b ∈ s) (ha' : a ∈ t) (hb' : b ∈ t) : a = b := by
  classical
  by_contra hab
  have third : ∀ u : Finset W, G.IsNClique 3 u → a ∈ u → b ∈ u → ∃ w, w ≠ a ∧ w ≠ b ∧ u = {a, b, w} := by
    intro u hu h1 h2
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show ((u.erase a).erase b).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, h2⟩), Finset.card_erase_of_mem h1, hu.card_eq])
    have : w ∈ (u.erase a).erase b := by rw [hw]; exact Finset.mem_singleton_self w
    simp only [Finset.mem_erase] at this
    refine ⟨w, this.2.1, this.1, ?_⟩
    rw [← hw, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hab, h2⟩), Finset.insert_erase h1]
  obtain ⟨c, c1, c2, rfl⟩ := third s hs ha hb
  obtain ⟨d, d1, d2, rfl⟩ := third t ht ha' hb'
  have hcd : c ≠ d := by rintro rfl; exact hst rfl
  exact hG a c b d hab hcd (hs.isClique (by simp) (by simp) (Ne.symm c1)) (hs.isClique (by simp) (by simp) c2)
    (ht.isClique (by simp) (by simp) (Ne.symm d2)) (ht.isClique (by simp) (by simp) d1)

/-- **The hand lemma for four triples** (027e, section 1).  `G` has no 4-cycle, `F` is a list of at most four triangles, `A` the
set of the available points.  If every triangle of `F` has two available points, then an independent set of available points
meets every triangle of `F`. -/
theorem four_triples (hG : NoSquare G) (F : Finset (Finset W)) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h4 : F.card ≤ 4) (A : Set W)
    (hA : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A) :
    ∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  classical
  by_cases hfull : ∃ s ∈ F, ∀ a ∈ s, a ∈ A ∧ ∃ t ∈ F, t ≠ s ∧ a ∈ t
  · -- a fully available triple whose rays are all shared
    obtain ⟨s, hs, hsa⟩ := hfull
    obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := SimpleGraph.is3Clique_iff.1 (hF s hs)
    obtain ⟨A1, t₁, m1, n1, b1⟩ := hsa a₁ (by simp)
    obtain ⟨A2, t₂, m2, n2, b2⟩ := hsa a₂ (by simp)
    obtain ⟨A3, t₃, m3, n3, b3⟩ := hsa a₃ (by simp)
    have sh := fun t (m : t ∈ F) (n : t ≠ {a₁, a₂, a₃}) a (h1 : a ∈ t) (h1' : a ∈ ({a₁, a₂, a₃} : Finset W)) b (h2 : b ∈ t)
      (h2' : b ∈ ({a₁, a₂, a₃} : Finset W)) => triangle_share hG (hF t m) (hF _ hs) n h1 h2 h1' h2'
    have t12 : t₁ ≠ t₂ := fun h => h12.ne (sh t₁ m1 n1 _ b1 (by simp) _ (h ▸ b2) (by simp))
    have t13 : t₁ ≠ t₃ := fun h => h13.ne (sh t₁ m1 n1 _ b1 (by simp) _ (h ▸ b3) (by simp))
    have t23 : t₂ ≠ t₃ := fun h => h23.ne (sh t₂ m2 n2 _ b2 (by simp) _ (h ▸ b3) (by simp))
    have hall : ∀ t ∈ F, t = {a₁, a₂, a₃} ∨ t = t₁ ∨ t = t₂ ∨ t = t₃ := by
      intro t ht
      by_contra hcon
      push Not at hcon
      have : ({t, {a₁, a₂, a₃}, t₁, t₂, t₃} : Finset (Finset W)).card ≤ F.card :=
        Finset.card_le_card (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact fun h => by rcases h with h | h | h <;> [exact n1 h.symm; exact n2 h.symm; exact n3 h.symm]),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
        Finset.card_insert_of_notMem (by simpa using t23), Finset.card_singleton] at this
      omega
    have other : ∀ t ∈ F, ∀ a, ∃ y ∈ t, y ≠ a ∧ y ∈ A := by
      intro t ht a
      obtain ⟨y, hy, z, hz, hyz, yA, zA⟩ := hA t ht
      by_cases h : y = a
      · exact ⟨z, hz, fun h' => hyz (h.trans h'.symm), zA⟩
      · exact ⟨y, hy, h, yA⟩
    obtain ⟨y₂, y2, y2n, y2A⟩ := other t₂ m2 a₂
    obtain ⟨y₃, y3, y3n, y3A⟩ := other t₃ m3 a₃
    have u2 : ∀ b ∈ ({a₁, a₂, a₃} : Finset W), y₂ ≠ b := fun b hb h => y2n (sh t₂ m2 n2 _ y2 (h ▸ hb) _ b2 (by simp))
    have u3 : ∀ b ∈ ({a₁, a₂, a₃} : Finset W), y₃ ≠ b := fun b hb h => y3n (sh t₃ m3 n3 _ y3 (h ▸ hb) _ b3 (by simp))
    have j2 : G.Adj y₂ a₂ := (hF t₂ m2).isClique y2 b2 y2n
    have j3 : G.Adj y₃ a₃ := (hF t₃ m3).isClique y3 b3 y3n
    have q2 : ¬G.Adj a₁ y₂ := fun h => hG a₁ y₂ a₂ a₃ h12.ne (u2 a₃ (by simp)) h j2 h23 h13.symm
    have q3 : ¬G.Adj a₁ y₃ := fun h => hG a₁ y₃ a₃ a₂ h13.ne (u3 a₂ (by simp)) h j3 h23.symm h12.symm
    have q23 : ¬G.Adj y₂ y₃ := fun h => hG y₂ y₃ a₃ a₂ (u2 a₃ (by simp)) (u3 a₂ (by simp)) h j3 h23.symm j2.symm
    refine ⟨{a₁, y₂, y₃}, ?_, ?_, ?_⟩
    · rintro z (rfl | rfl | rfl) <;> assumption
    · rintro z (rfl | rfl | rfl) w (rfl | rfl | rfl) h
      · exact h.ne rfl
      · exact q2 h
      · exact q3 h
      · exact q2 h.symm
      · exact h.ne rfl
      · exact q23 h
      · exact q3 h.symm
      · exact q23 h.symm
      · exact h.ne rfl
    · intro t ht
      rcases hall t ht with rfl | rfl | rfl | rfl
      · exact ⟨a₁, by simp, by simp⟩
      · exact ⟨a₁, b1, by simp⟩
      · exact ⟨y₂, y2, by simp⟩
      · exact ⟨y₃, y3, by simp⟩
  -- otherwise two available rays of every triple, the third unavailable or in no other triple
  push Not at hfull
  rcases F.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨w₀, -⟩ := hA t₀ ht₀
  have pairs : ∀ t : Finset W, ∃ a b c : W, t ∈ F → t = {a, b, c} ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ a ∈ A ∧ b ∈ A ∧
      (c ∈ A → ∀ u ∈ F, u ≠ t → c ∉ u) := by
    intro t
    by_cases ht : t ∈ F
    swap
    · exact ⟨w₀, w₀, w₀, fun h => absurd h ht⟩
    have key : ∃ c ∈ t, (∀ a ∈ t, a ≠ c → a ∈ A) ∧ (c ∈ A → ∀ u ∈ F, u ≠ t → c ∉ u) := by
      by_cases hall : ∀ a ∈ t, a ∈ A
      · obtain ⟨c, hc, h⟩ := hfull t ht
        exact ⟨c, hc, fun a ha _ => hall a ha, h⟩
      · push Not at hall
        obtain ⟨c, hc, hcA⟩ := hall
        refine ⟨c, hc, ?_, fun h => absurd h hcA⟩
        obtain ⟨y, hy, z, hz, hyz, yA, zA⟩ := hA t ht
        intro a ha hac
        by_contra haA
        have : ({a, c, y, z} : Finset W).card ≤ t.card := Finset.card_le_card (by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption)
        have ne : ∀ {p q : W}, p ∉ A → q ∈ A → p ≠ q := fun h h' e => h (e ▸ h')
        rw [Finset.card_insert_of_notMem (by simp [hac, ne haA yA, ne haA zA]),
          Finset.card_insert_of_notMem (by simp [ne hcA yA, ne hcA zA]), Finset.card_insert_of_notMem (by simpa using hyz),
          Finset.card_singleton, (hF t ht).card_eq] at this
        omega
    obtain ⟨c, hc, h1, h2⟩ := key
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (show (t.erase c).card = 2 by rw [Finset.card_erase_of_mem hc, (hF t ht).card_eq])
    have ma : a ∈ t.erase c := by rw [he]; simp
    have mb : b ∈ t.erase c := by rw [he]; simp
    rw [Finset.mem_erase] at ma mb
    have ht' : t = {a, b, c} := by
      rw [← Finset.insert_erase hc, he]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨a, b, c, fun _ => ⟨ht', (hF t ht).isClique ma.2 mb.2 hab, (hF t ht).isClique ma.2 hc ma.1, (hF t ht).isClique mb.2 hc mb.1,
      h1 a ma.2 ma.1, h1 b mb.2 mb.1, h2⟩⟩
  choose a b c hp using pairs
  let e : ℕ → Finset W := fun i => F.toList.getD i t₀
  have he : ∀ i, e i ∈ F := by
    intro i
    simp only [e]
    rcases lt_or_ge i F.toList.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact Finset.mem_toList.1 (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact ht₀
  let P : ℕ → ℕ → W := fun i q => if q = 0 then a (e i) else b (e i)
  have hPm : ∀ i q, P i q ∈ e i ∧ P i q ∈ A ∧ (P i q = a (e i) ∨ P i q = b (e i)) := by
    intro i q
    obtain ⟨h1, -, -, -, h2, h3, -⟩ := hp _ (he i)
    have ma : a (e i) ∈ ({a (e i), b (e i), c (e i)} : Finset W) := by simp
    have mb : b (e i) ∈ ({a (e i), b (e i), c (e i)} : Finset W) := by simp
    rw [← h1] at ma mb
    simp only [P]
    split_ifs
    · exact ⟨ma, h2, Or.inl rfl⟩
    · exact ⟨mb, h3, Or.inr rfl⟩
  obtain ⟨s, -, hs⟩ := four_edges hG P (fun i _ => (hp _ (he i)).2.1) (by
    intro i _ j _ q _ h1 h2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hp _ (he i)
    obtain ⟨k1, k2, k3⟩ := hPm j q
    change G.Adj (a (e i)) _ at h1
    change G.Adj (b (e i)) _ at h2
    have hc : c (e i) = P j q := by
      by_contra hne
      exact hG _ _ _ _ g2.ne hne g3 g4.symm h2 h1.symm
    by_cases hij : e j = e i
    · rw [hij] at k3
      rcases k3 with k3 | k3 <;> rw [k3] at h1 h2
      · exact h1.ne rfl
      · exact h2.ne rfl
    · exact g7 (hc ▸ k2) _ (he j) hij (hc ▸ k1))
  refine ⟨{w | ∃ i < 4, w = P i (s i)}, ?_, ?_, ?_⟩
  · rintro w ⟨i, _, rfl⟩; exact (hPm i _).2.1
  · rintro w ⟨i, hi, rfl⟩ w' ⟨j, hj, rfl⟩; exact hs i hi j hj
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 ht)
    have h1 : e i = F.toList[i] := List.getD_eq_getElem _ _ hi
    exact ⟨P i (s i), h1 ▸ (hPm i _).1, i, by rw [Finset.length_toList] at hi; omega, rfl⟩

end SevenApart
