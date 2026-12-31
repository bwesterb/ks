import UnreachedComponent.Signs
import UnreachedComponent.Interface
import UnreachedComponent.Sound

/-! # From the listed graphs to vectors, and the end of section 4 -/

open scoped InnerProductSpace
open TriangleRules OneFailure
open SevenPairs (reached)

namespace UnreachedComponent

open Hand

variable {V : Type}

/-! ### Coordinates in a frame, with chosen signs -/

/-- The coordinates of `v` in the frame `f`, the axes oriented by `ε`. -/
noncomputable def co (f : Fin 3 → E) (ε : Fin 3 → ℝ) (v : E) : Fin 3 → ℝ := fun i => ε i * (⟪v, f i⟫_ℝ / ‖f i‖)

section
variable {f : Fin 3 → E} {ε : Fin 3 → ℝ} (f0 : ∀ i, f i ≠ 0) (fo : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (he : ∀ i, ε i * ε i = 1)
include f0 fo he

theorem dt_co (v w : E) : dt (co f ε v) (co f ε w) = ⟪v, w⟫_ℝ := by
  rw [parseval (f0 0) (f0 1) (f0 2) (fo 0 1 (by decide)) (fo 0 2 (by decide)) (fo 1 2 (by decide)) v w]
  have n : ∀ i, ⟪f i, f i⟫_ℝ = ‖f i‖ * ‖f i‖ := fun i => real_inner_self_eq_norm_mul_norm _
  have p : ∀ i, ‖f i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (f0 i)
  have t : ∀ i, co f ε v i * co f ε w i = ⟪v, f i⟫_ℝ * ⟪f i, w⟫_ℝ / ⟪f i, f i⟫_ℝ := fun i => by
    have c : ⟪f i, w⟫_ℝ = ⟪w, f i⟫_ℝ := real_inner_comm _ _
    unfold co; rw [n, c]
    have := p i
    field_simp
    linear_combination (⟪v, f i⟫_ℝ * ⟪w, f i⟫_ℝ) * he i
  unfold dt; rw [t, t, t]

theorem co_ne {v : E} (h : v ≠ 0) : co f ε v ≠ 0 := fun e => by
  have := dt_co f0 fo he v v
  rw [e] at this
  exact h (inner_self_eq_zero.1 (this.symm.trans (by simp [dt])))

theorem crs_co {v w : E} (h0 : v ≠ 0) (h : ∀ r : ℝ, w ≠ r • v) : crs (co f ε v) (co f ε w) ≠ 0 := fun e => by
  have g : dt (co f ε v) (co f ε v) * dt (co f ε w) (co f ε w) - dt (co f ε v) (co f ε w) ^ 2 = dt (crs (co f ε v) (co f ε w)) (crs (co f ε v) (co f ε w)) := by
    simp only [crs, dt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [e, dt_co f0 fo he, dt_co f0 fo he, dt_co f0 fo he] at g
  have g' : ⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ - ⟪v, w⟫_ℝ ^ 2 = 0 := by rw [g]; simp [dt]
  have n : ⟪v, v⟫_ℝ ≠ 0 := fun k => h0 (inner_self_eq_zero.1 k)
  refine h (⟪v, w⟫_ℝ / ⟪v, v⟫_ℝ) (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm v w]
  simp only [conj_trivial]
  field_simp
  linear_combination g'

omit he in
theorem co_axis {i j : Fin 3} (h : i ≠ j) : co f ε (f i) j = 0 := by unfold co; rw [fo i j h]; simp

end

/-! ### Pictures -/

/-- The vectors of a listed graph `p` in coordinates; `s i` is the label of the axis `i`.  `N i` is the oriented blocker of `X i`. -/
structure Pic (c : Cfg) (p : List ℕ) (s : Fin 3 → ℕ) (X N : ℕ → Fin 3 → ℝ) : Prop where
  nz : ∀ i < c.m, X i ≠ 0
  np : ∀ i < c.m, ∀ j < c.m, i ≠ j → crs (X i) (X j) ≠ 0
  edge : ∀ i < c.m, ∀ j < c.m, (16 * i + j ∈ p ∨ 16 * j + i ∈ p) → dt (X i) (X j) = 0
  frame : ∀ i j, i ≠ j → X (s i) j = 0
  bl : ∀ i < c.m, dt (X i) (N i) = 0
  mate : ∀ i < c.m, N (c.pt i) = N i
  nb : ∀ i < c.m, ∀ j < c.m, crs (X i) (N j) ≠ 0

section
variable {S : Set V} {F : Fin 3 → V} {x : V → E} (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
  {c : Cfg} {φ : ℕ → V} (L : Lab c (outside x S) (Set.range F) (mu x S) φ) {p : List ℕ}
  (hp : ∀ e ∈ p, e / 16 < c.m ∧ e % 16 < c.m ∧ (orthGraph x).Adj (φ (e / 16)) (φ (e % 16))) (h3 : 2 < c.m) (h16 : c.m < 17)
include hx h o L hp h3 h16

theorem pic (δ : V → ℝ) (hδ : ∀ v ∈ S, δ v ≠ 0) (s : Fin 3 → ℕ) (hs : ∀ i, s i < 3) (si : Function.Injective s) (ε : Fin 3 → ℝ) (he : ∀ i, ε i * ε i = 1) :
    Pic c p s (fun i => co (fun i => x (φ (s i))) ε (x (φ i))) (fun i => co (fun i => x (φ (s i))) ε (δ (blk x S (φ i)) • x (blk x S (φ i)))) ∧
    ∀ i j, dt (co (fun i => x (φ (s i))) ε (δ (blk x S (φ i)) • x (blk x S (φ i)))) (co (fun i => x (φ (s i))) ε (δ (blk x S (φ j)) • x (blk x S (φ j)))) =
      ⟪δ (blk x S (φ i)) • x (blk x S (φ i)), δ (blk x S (φ j)) • x (blk x S (φ j))⟫_ℝ := by
  have f0 : ∀ i, x (φ (s i)) ≠ 0 := fun i => hx.ne_zero _
  have fo : ∀ i j, i ≠ j → ⟪x (φ (s i)), x (φ (s j))⟫_ℝ = 0 := fun i j hij => by
    have hi := hs i; have hj := hs j
    obtain ⟨a, ha⟩ := (L.axis (s i) (by omega)).2 hi
    obtain ⟨b, hb⟩ := (L.axis (s j) (by omega)).2 hj
    rw [← ha, ← hb]
    refine (h.base a b fun e => hij (si (L.inj _ (by omega) _ (by omega) ?_))).2
    rw [← ha, ← hb, e]
  refine ⟨⟨fun i _ => co_ne f0 fo he (hx.ne_zero _), fun i hi j hj n => crs_co f0 fo he (hx.ne_zero _) (hx.not_parallel _ _ fun e => n (L.inj _ hi _ hj e)),
    fun i hi j hj hm => ?_, fun i j n => co_axis (f := fun i => x (φ (s i))) f0 fo n, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩, fun i j => dt_co f0 fo he _ _⟩
  · rw [dt_co f0 fo he]
    rcases hm with hm | hm
    · have := (hp _ hm).2.2.2
      rwa [show (16 * i + j) / 16 = i by omega, show (16 * i + j) % 16 = j by omega] at this
    · have := (hp _ hm).2.2.2
      rw [show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega] at this
      rw [real_inner_comm]; exact this
  · rw [dt_co f0 fo he, inner_smul_right, (blk_spec o (L.mem i hi)).2.2, mul_zero]
  · rw [← (L.pt i hi).2, blk_mu hx o (L.mem i hi)]
  · refine crs_co f0 fo he (hx.ne_zero _) fun r e => ?_
    have hS := (blk_spec o (L.mem j hj)).1
    have d := hδ _ hS
    refine hx.not_parallel (φ i) _ (fun e => (L.mem i hi) (e ▸ blk_in o (L.mem j hj))) (r / δ (blk x S (φ j))) ?_
    rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ d, one_smul]

end

/-! ### The sign certificates -/

/-- The codes of `L` are edges of `p`, or join a label with the blocker of its pair (`12 +` the label or its partner). -/
def listed (c : Cfg) (p L : List ℕ) : Bool :=
  L.all (fun k =>
    let i := k / 32
    let j := k % 32
    (Nat.blt i c.m && (Nat.blt j c.m && (p.any (Nat.beq (16 * i + j)) || p.any (Nat.beq (16 * j + i))))) ||
    ((Nat.blt i c.m && (Nat.ble c.m j && (Nat.blt (j - c.m) c.m && (Nat.beq (j - c.m) i || Nat.beq (j - c.m) (c.pt i))))) ||
     (Nat.blt j c.m && (Nat.ble c.m i && (Nat.blt (i - c.m) c.m && (Nat.beq (i - c.m) j || Nat.beq (i - c.m) (c.pt j))))))) &&
  L.all fun a => L.all fun b => !Nat.beq (a / 32) (b / 32) || (Nat.beq a b || (Nat.blt (a % 32) c.m || Nat.blt (b % 32) c.m))

theorem any_mem {L : List ℕ} {k : ℕ} : L.any (Nat.beq k) = true ↔ k ∈ L := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨a, ha, e⟩ => Nat.beq_eq.mp e ▸ ha, fun h => ⟨k, h, Nat.beq_refl k⟩⟩

theorem crs_ne_swap {u v : Fin 3 → ℝ} (h : crs u v ≠ 0) : crs v u ≠ 0 := fun e => h (by
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
  simp [crs] at e0 e1 e2
  apply ext3 <;> simp [crs] <;> linarith)

/-- **The sign test**: `n = 32` uses no signs of `S`, `n = c.m` uses them. -/
theorem Pic.refute {c : Cfg} {p : List ℕ} {s : Fin 3 → ℕ} {X N : ℕ → Fin 3 → ℝ} (P : Pic c p s X N) {n : ℕ} {L : List ℕ} {C : List (ℕ × ℕ × ℕ × ℕ)}
    (h1 : listed c p L = true) (h2 : Signs.refutes n L C = true) (hn : 32 ≤ n ∨ (c.m ≤ n ∧ ∀ i < c.m, ∀ j < c.m, 0 < dt (N i) (N j))) (hL : ∀ k ∈ L, k / 32 < 32) : False := by
  unfold listed at h1
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h1
  obtain ⟨h1, h3⟩ := h1
  let w : ℕ → Fin 3 → ℝ := fun i => if i < c.m then X i else N (i - c.m)
  have wX : ∀ i < c.m, w i = X i := fun i hi => by simp [w, hi]
  have wN : ∀ i, c.m ≤ i → w i = N (i - c.m) := fun i hi => by simp [w, Nat.not_lt.2 hi]
  have key : ∀ i j, 32 * i + j ∈ L → j < 32 → (i < c.m ∧ j < c.m ∧ dt (X i) (X j) = 0) ∨ (i < c.m ∧ c.m ≤ j ∧ j - c.m < c.m ∧ N (j - c.m) = N i) ∨
      (j < c.m ∧ c.m ≤ i ∧ i - c.m < c.m ∧ N (i - c.m) = N j) := by
    intro i j hk hj
    have k := h1 _ hk
    simp only [show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, any_mem] at k
    have mt : ∀ a b, a < c.m → (b = a ∨ b = c.pt a) → N b = N a := fun a b ha hb => by
      rcases hb with rfl | rfl
      exacts [rfl, P.mate a ha]
    rcases k with ⟨a, b, e⟩ | ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩
    · exact Or.inl ⟨a, b, P.edge i a j b e⟩
    · exact Or.inr (Or.inl ⟨a, b, d, mt _ _ a e⟩)
    · exact Or.inr (Or.inr ⟨a, b, d, mt _ _ a e⟩)
  have Nz : ∀ i < c.m, N i ≠ 0 := fun i hi e => P.nb i hi i hi (by rw [e]; apply ext3 <;> simp [crs])
  have edge : ∀ i j, j < 32 → 32 * i + j ∈ L → dt (w i) (w j) = 0 ∧ w i ≠ 0 := by
    intro i j hj hk
    rcases key i j hk hj with ⟨a, b, e⟩ | ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩
    · rw [wX i a, wX j b]; exact ⟨e, P.nz i a⟩
    · rw [wX i a, wN j b, e]; exact ⟨P.bl i a, P.nz i a⟩
    · rw [wX j a, wN i b, e, Signs.dt_comm]; exact ⟨P.bl j a, Nz j a⟩
  refine Signs.sound h2 (w := w) ⟨edge, fun a b d hb hd k1 k2 n => ?_, fun a b ha hb k1 k2 => ?_⟩
  · have one := h3 _ k1
    rw [List.all_eq_true] at one
    have one := one _ k2
    simp only [show (32 * a + b) / 32 = a by omega, show (32 * a + b) % 32 = b by omega, show (32 * a + d) / 32 = a by omega, show (32 * a + d) % 32 = d by omega, Bool.or_eq_true,
      Bool.not_eq_true', beqF, Nat.beq_eq, Nat.blt_eq] at one
    have one : b < c.m ∨ d < c.m := by omega
    have lt : ∀ i j, 32 * i + j ∈ L → j < 32 → c.m ≤ j → j - c.m < c.m := fun i j hk hj hc => by
      rcases key i j hk hj with ⟨_, b, _⟩ | ⟨_, _, d, _⟩ | ⟨a, _⟩ <;> omega
    by_cases hb' : b < c.m <;> by_cases hd' : d < c.m
    · rw [wX b hb', wX d hd']; exact P.np b hb' d hd' n
    · rw [wX b hb', wN d (by omega)]; exact P.nb b hb' _ (lt a d k2 hd (by omega))
    · rw [wX d hd', wN b (by omega)]; exact crs_ne_swap (P.nb d hd' _ (lt a b k1 hb (by omega)))
    · omega
  · rcases hn with hn | ⟨hn, pos⟩
    · obtain ⟨k, hk, e⟩ := List.mem_map.1 k1
      have := hL k hk; omega
    · have lt : ∀ a, c.m ≤ a → a ∈ L.map (· / 32) → a - c.m < c.m := fun a ha hk => by
        obtain ⟨k, hk, e⟩ := List.mem_map.1 hk
        rcases key a (k % 32) (by rw [show 32 * a + k % 32 = k by omega]; exact hk) (Nat.mod_lt _ (by norm_num)) with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, d, _⟩ <;> omega
      rw [wN a (by omega), wN b (by omega)]
      exact pos _ (lt a (by omega) k1) _ (lt b (by omega) k2)

end UnreachedComponent
