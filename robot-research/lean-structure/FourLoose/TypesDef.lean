import FourLoose.PolyData

/-!
# The check of all types of over-determined contacts

For a parameter with `u³ - u - 1 ≠ 0`: three contacts in one slot, two and two, or two, one and one, are only possible if the type is one of four whose
equation holds for all `u`, or if `u` is the root that belongs to a head in the list `heads`.
-/

namespace FourLoose

/-- The neighbours of the active rays in the ten bases, as masks. -/
def adjL : List ℕ := [2594, 2181, 202, 1108, 5384, 8769, 8236, 16646, 20624, 33825, 33304, 69635, 67856, 96, 384, 1536, 6144]
/-- The active rays with a common neighbour. -/
def nearL : List ℕ := [114406, 89069, 28155, 47094, 122828, 44623, 9919, 22879, 89246, 44155, 37757, 70583, 85403, 621, 4502, 1593, 6419]

def am (i : ℕ) : ℕ := adjL.getD i 0
def nm (i : ℕ) : ℕ := nearL.getD i 0

/-- `i`, `j` may be in one slot. -/
def okS (i j : ℕ) : Bool := !Nat.beq i j && !Nat.testBit (nm i) j
/-- `i`, `j` may be in two slots. -/
def okD (i j : ℕ) : Bool := !Nat.beq i j && !Nat.testBit (am i) j

/-- The inner products as polynomials. -/
def gp (i j : ℕ) : List ℤ := (gt.getD i []).getD j []

lemma gp_ok : ∀ i < 17, ∀ j < 17, isZ (psub (gp i j) (gpc (rp i) (rp j))) = true := by
  have : ((List.range 17).all fun i => (List.range 17).all fun j => isZ (psub (gp i j) (gpc (rp i) (rp j)))) = true := by decide +kernel
  exact fun i hi j hj => List.all_eq_true.1 (List.all_eq_true.1 this i (List.mem_range.2 hi)) j (List.mem_range.2 hj)

lemma gp_ev (u : ℝ) {i j : ℕ} (hi : i < 17) (hj : j < 17) : pev (gp i j) u = form u (rv u i) (rv u j) := by
  have := isZ_ev u (gp_ok i hi j hj)
  rw [pev_sub, gpc_ev] at this; linarith

/-- The determinant of three rays. -/
def p3 (a b c : ℕ) : List ℤ := let p := rp a; let q := rp b; let r := rp c
  padd (pmul p.1 (psub (pmul q.2.1 r.2.2) (pmul q.2.2 r.2.1))) (padd (pmul p.2.1 (psub (pmul q.2.2 r.1) (pmul q.1 r.2.2)))
    (pmul p.2.2 (psub (pmul q.1 r.2.1) (pmul q.2.1 r.1))))
def p2 (a b c d : ℕ) : List ℤ := psub (pmul (gp a c) (gp b d)) (pmul (gp a d) (gp b c))
def p1 (a b c d : ℕ) : List ℤ := padd (psub (pmul (gp a a) (pmul (gp b c) (gp b d))) (pmul (gp a b) (padd (pmul (gp a c) (gp b d)) (pmul (gp a d) (gp b c)))))
  (pmul (gp b b) (pmul (gp a c) (gp a d)))

/-- The inner product of two active rays. -/
noncomputable def gr (u : ℝ) (i j : ℕ) : ℝ := form u (rv u i) (rv u j)

lemma p3_ev (u : ℝ) (a b c : ℕ) : gram (gr u a a) (gr u b b) (gr u c c) (gr u a b) (gr u b c) (gr u a c) =
    (u ^ 2 - 1) * (1 + u - u ^ 2) * pev (p3 a b c) u ^ 2 := by
  simp only [p3, pev_add, pev_sub, pev_mul, gr, gram, form, rv]; ring
lemma p2_ev (u : ℝ) {a b c d : ℕ} (ha : a < 17) (hb : b < 17) (hc : c < 17) (hd : d < 17) :
    pev (p2 a b c d) u = gr u a c * gr u b d - gr u a d * gr u b c := by
  simp only [p2, pev_sub, pev_mul, gp_ev u ha hc, gp_ev u hb hd, gp_ev u ha hd, gp_ev u hb hc, gr]
lemma p1_ev (u : ℝ) {a b c d : ℕ} (ha : a < 17) (hb : b < 17) (hc : c < 17) (hd : d < 17) :
    pev (p1 a b c d) u = gr u a a * gr u b c * gr u b d - gr u a b * (gr u a c * gr u b d + gr u a d * gr u b c) + gr u b b * gr u a c * gr u a d := by
  simp only [p1, pev_sub, pev_add, pev_mul, gp_ev u ha hc, gp_ev u hb hd, gp_ev u ha hd, gp_ev u hb hc, gp_ev u ha ha, gp_ev u hb hb, gp_ev u ha hb, gr]; ring

/-- The head `n` is `(k, a, b, c, d)` with the root `A`. -/
def hdB (k a b c d : ℕ) (A : ℤ) : HD → Bool
  | .mk k' a' b' c' d' A' => Nat.beq k k' && Nat.beq a a' && Nat.beq b b' && Nat.beq c c' && Nat.beq d d' && decide (A = A')

/-- The four types that hold for all `u`. -/
def z22 (a b c d : ℕ) : Bool := let k := a + 17 * (b + 17 * (c + 17 * d))
  [0 + 17 * (3 + 17 * (12 + 17 * 13)), 0 + 17 * (4 + 17 * (6 + 17 * 16)), 0 + 17 * (4 + 17 * (7 + 17 * 15)), 1 + 17 * (4 + 17 * (9 + 17 * 14))].any (Nat.beq k)

/-- A list of certificates for a list of cases. -/
def zipC {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: l, y :: m => f x y && zipC f l m
  | _, _ => false

lemma zipC_mem {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {m : List β}, zipC f l m = true → ∀ x ∈ l, ∃ y ∈ m, f x y = true
  | [], [], _, x, h => by simp at h
  | x :: l, y :: m, h, z, hz => by
    simp only [zipC, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, by simp, h.1⟩
    · obtain ⟨y', h1, h2⟩ := zipC_mem h.2 z hz; exact ⟨y', by simp [h1], h2⟩
  | [], _ :: _, h, _, _ => by simp [zipC] at h
  | _ :: _, [], h, _, _ => by simp [zipC] at h

/-- All pairs `i < j < 17`. -/
def prs : List (ℕ × ℕ) := (List.range 17).flatMap fun i => ((List.range 17).filter fun j => Nat.blt i j).map fun j => (i, j)

lemma prs_mem {i j : ℕ} (h : i < j) (hj : j < 17) : (i, j) ∈ prs := by
  simp only [prs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Nat.blt_eq]
  exact ⟨i, by omega, j, ⟨hj, h⟩, rfl⟩

def cases3 (a b : ℕ) : List ℕ := (List.range 17).filter fun c => Nat.blt b c && okS a c && okS b c
def cases2 (a b : ℕ) : List (ℕ × ℕ) := prs.filter fun q => okS q.1 q.2 && (Nat.blt a q.1 || (Nat.beq a q.1 && Nat.blt b q.2)) &&
  okD a q.1 && okD a q.2 && okD b q.1 && okD b q.2
def cases1 (a b : ℕ) : List (ℕ × ℕ) := prs.filter fun q => okD q.1 q.2 && okD a q.1 && okD a q.2 && okD b q.1 && okD b q.2

/-- The certificates of the pair `q` are right. -/
def crB (q : ℕ × ℕ) : CR → Bool
  | .mk t₃ t₂ t₁ =>
    zipC (fun c p => pcB false (fun _ A => (List.range 17).all fun i => !(okD q.1 i && okD q.2 i && okD c i) || heads.any (hdB 3 q.1 q.2 c i A)) (p3 q.1 q.2 c) p)
      (cases3 q.1 q.2) t₃ &&
    zipC (fun r p => pcB (z22 q.1 q.2 r.1 r.2) (fun n A => hdB 2 q.1 q.2 r.1 r.2 A (heads.getD n (.mk 0 0 0 0 0 0))) (p2 q.1 q.2 r.1 r.2) p) (cases2 q.1 q.2) t₂ &&
    zipC (fun r p => pcB false (fun n A => hdB 1 q.1 q.2 r.1 r.2 A (heads.getD n (.mk 0 0 0 0 0 0))) (p1 q.1 q.2 r.1 r.2) p) (cases1 q.1 q.2) t₁

/-- The pairs that can be in one slot. -/
def sprs : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 8), (0, 14), (1, 4), (1, 10), (1, 13), (1, 15), (2, 9), (2, 12), (2, 15), (2, 16), (3, 11), (3, 14), (3, 16), (4, 5), (4, 13), (5, 7), (5, 8), (5, 12), (5, 14), (5, 16), (6, 8), (6, 11), (6, 12), (6, 14), (6, 15), (6, 16), (7, 9), (7, 10), (7, 13), (7, 15), (7, 16), (8, 9), (8, 13), (8, 15), (9, 12), (9, 14), (9, 16), (10, 11), (10, 13), (10, 14), (10, 16), (11, 13), (11, 14), (11, 15), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (14, 15), (14, 16), (15, 16)]

lemma sprs_mem {a b : ℕ} (ab : a < b) (hb : b < 17) (h : okS a b = true) : (a, b) ∈ sprs := by
  have e : (prs.filter fun q => okS q.1 q.2) = sprs := by decide +kernel
  rw [← e]; exact List.mem_filter.2 ⟨prs_mem ab hb, h⟩

end FourLoose
