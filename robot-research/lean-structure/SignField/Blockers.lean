import SignField.Signs

/-!
# One missed base: the rays of `S` are known over `E`, and one square root suffices for `E` (math-model 064h, sections 1, 3 and 5)

`x` is any Kochen-Specker system, finite or infinite, `S` an independent set that meets every base except `F`.  Result: **some triangle of three different rays of `S` has its
signed product in `L`** (`zero_label`).  The text proves this only when some axis has one blocker or `S` has seven rays; for six rays it excludes degree four.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {L : Subfield ℝ} {F : Fin 3 → V}

/-- A middle gives a label zero: `t(s,a,b) = c(s,a) c(s,b)`. -/
theorem Middle.zero (hx : IsKS x) (hL : partField x S ≤ L) {s a b : V} (m : Middle x S s a b) : ZeroLabel L x S := by
  obtain ⟨hs, ha, hb⟩ := m.mem
  obtain ⟨as, bs, ab⟩ := m.ne
  refine ⟨s, hs, a, ha, b, hb, as.symm, bs.symm, ab, ?_⟩
  have n := fun v => norm_ne_zero_iff.2 (hx.ne_zero v)
  have e : tri (x s) (x a) (x b) = cosSq (x a) (x s) * cosSq (x s) (x b) := by
    have p := m.product
    rw [real_inner_self_eq_norm_sq] at p
    have := n s; have := n a; have := n b
    rw [tri, cosSq, cosSq, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), real_inner_comm (x a) (x s), real_inner_comm (x s) (x b)]
    linear_combination (⟪x a, x s⟫_ℝ * ⟪x s, x b⟫_ℝ * ‖x a‖ ^ 2 * ‖x s‖ ^ 2 * ‖x b‖ ^ 2) * p
  rw [e]
  exact L.mul_mem (hL (Subfield.subset_closure ⟨a, ha, s, hs, rfl⟩)) (hL (Subfield.subset_closure ⟨s, hs, b, hb, rfl⟩))

/-- `S` has three independent rays, or lies in a plane. -/
theorem Selection.spans_or_plane (h : Selection x S) : (∃ i : Fin 3 → V, (∀ m, i m ∈ S) ∧ LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m))) ∨
    ∃ n : E, n ≠ 0 ∧ ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0 := by
  by_cases two : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  · obtain ⟨a, ha, b, hb, ab⟩ := two
    obtain ⟨n, n0, na, nb⟩ := exists_perp (x a) (x b)
    by_cases all : ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0
    · exact Or.inr ⟨n, n0, all⟩
    · push Not at all
      obtain ⟨c, hc, nc⟩ := all
      have mem : ∀ m, ![a, b, c] m ∈ S := fun m => by fin_cases m <;> assumption
      refine Or.inl ⟨![a, b, c], mem, h.indep_iff mem ?_⟩
      have := indep_of_perp (h.ne_zero a ha) (h.lines a ha b hb ab) na nb nc
      convert this using 1
      ext m; fin_cases m <;> rfl
  · right
    push Not at two
    by_cases e : S.Nonempty
    · obtain ⟨a, ha⟩ := e
      obtain ⟨n, n0, na, -⟩ := exists_perp (x a) (x a)
      exact ⟨n, n0, fun v hv => two v hv a ha ▸ na⟩
    · obtain ⟨n, n0, -⟩ := exists_perp 0 0
      exact ⟨n, n0, fun v hv => (e ⟨v, hv⟩).elim⟩

/-- **The rays of `S` are known over `E`** as soon as `S` spans the space. -/
theorem Selection.known_sign (h : Selection x S) (hL : partField x S ≤ L) (hn : ¬∃ n : E, n ≠ 0 ∧ ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0) : IslandField.Known (signField L x S) x S := by
  obtain ⟨i, hi, li⟩ := h.spans_or_plane.resolve_right hn
  exact h.known (hL.trans le_signField) hi li (t_mem_signField (hi 0) (hi 1) (hi 2)) fun v hv m _ => t_mem_signField hv (hi 0) (hi m)

/-- With a middle `S` spans the space. -/
theorem Middle.spans (hx : IsKS x) {s a b : V} (m : Middle x S s a b) : ¬∃ n : E, n ≠ 0 ∧ ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0 := by
  rintro ⟨n, n0, hn⟩
  obtain ⟨hs, ha, hb⟩ := m.mem
  obtain ⟨as, bs, -⟩ := m.ne
  have ss : ⟪x s, x s⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero s)
  let A : E := x a - (⟪x a, x s⟫_ℝ / ⟪x s, x s⟫_ℝ) • x s
  let B : E := x b - (⟪x s, x b⟫_ℝ / ⟪x s, x s⟫_ℝ) • x s
  have A0 : A ≠ 0 := fun e => hx.not_parallel s a as.symm _ (sub_eq_zero.1 e)
  have B0 : B ≠ 0 := fun e => hx.not_parallel s b bs.symm _ (sub_eq_zero.1 e)
  have sA : ⟪x s, A⟫_ℝ = 0 := by simp only [A, inner_sub_right, real_inner_smul_right, real_inner_comm (x a) (x s)]; field_simp; ring
  have sB : ⟪x s, B⟫_ℝ = 0 := by simp only [B, inner_sub_right, real_inner_smul_right]; field_simp; ring
  have AB : ⟪A, B⟫_ℝ = 0 := by
    simp only [A, B, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
    have p := m.product
    field_simp; linear_combination p
  have nA : ⟪n, A⟫_ℝ = 0 := by simp only [A, inner_sub_right, real_inner_smul_right, hn a ha, hn s hs]; ring
  have nB : ⟪n, B⟫_ℝ = 0 := by simp only [B, inner_sub_right, real_inner_smul_right, hn b hb, hn s hs]; ring
  have := parseval (hx.ne_zero s) A0 B0 sA sB AB n n
  rw [hn s hs, nA, nB] at this
  exact n0 (inner_self_eq_zero.1 (by rw [this]; ring))

/-- With two blockers of each of two axes `S` spans the space. -/
theorem two_spans (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {u u' v v' : V} (hu : u ∈ blockers (orthGraph x) S (F 0)) (hu' : u' ∈ blockers (orthGraph x) S (F 0))
    (hv : v ∈ blockers (orthGraph x) S (F 1)) (hv' : v' ∈ blockers (orthGraph x) S (F 1)) (uu : u ≠ u') (vv : v ≠ v') : ¬∃ n : E, n ≠ 0 ∧ ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0 := by
  rintro ⟨n, n0, hn⟩
  obtain ⟨r, hr⟩ := parallel (hx.ne_zero u) (hx.not_parallel u u' uu) (hx.ne_zero (F 0)) (hn u hu.1) (hn u' hu'.1) hu.2.2 hu'.2.2
  obtain ⟨s, hs⟩ := parallel (hx.ne_zero v) (hx.not_parallel v v' vv) (hx.ne_zero (F 1)) (hn v hv.1) (hn v' hv'.1) hv.2.2 hv'.2.2
  have o := (h.base 0 1 (by decide)).2
  refine n0 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  nth_rw 1 [hr]; rw [hs, real_inner_smul_left, real_inner_smul_right, o, mul_zero, mul_zero]

/-! ### Six rays in three planes (section 5) -/

theorem kappa {U V : ℝ} (hU : U ∉ L) (hV : V ∉ L) (h1 : U ^ 2 - U ∈ L) (h2 : V ^ 2 - V ∈ L) (h3 : U * V ∈ L) : V = 1 - U := by
  have U0 : U ≠ 0 := fun e => hU (e ▸ L.zero_mem)
  have U1 : U - 1 ≠ 0 := fun e => hU (by rw [sub_eq_zero.1 e]; exact L.one_mem)
  set k := U ^ 2 - U with hk
  have k0 : k ≠ 0 := by rw [hk, show U ^ 2 - U = U * (U - 1) by ring]; exact mul_ne_zero U0 U1
  set a := U * V / k with ha
  have aL : a ∈ L := L.div_mem h3 h1
  have eV : V = a * (U - 1) := by rw [ha, div_mul_eq_mul_div, eq_div_iff k0, hk]; ring
  have e : (a ^ 2 + a) * U = a ^ 2 * (k + 1) + a - (V ^ 2 - V) := by rw [eV, hk]; ring
  have z : a ^ 2 + a = 0 := by
    by_contra n
    refine hU ?_
    rw [show U = (a ^ 2 * (k + 1) + a - (V ^ 2 - V)) / (a ^ 2 + a) by rw [eq_div_iff n]; linear_combination e]
    exact L.div_mem (L.sub_mem (L.add_mem (L.mul_mem (L.pow_mem aL 2) (L.add_mem h1 L.one_mem)) aL) h2) (L.add_mem (L.pow_mem aL 2) aL)
  have a0 : a ≠ 0 := fun e => hV (by rw [eV, e, zero_mul]; exact L.zero_mem)
  have a1 : a = -1 := mul_left_cancel₀ a0 (by linear_combination z)
  rw [eV, a1]; ring

/-- The number `U²/(1-U)⁴` is not in `L` when `U` is quadratic over `L` with conjugate `1 - U`, both between 0 and 1. -/
theorem no_power {U d : ℝ} (hU : U ∉ L) (h1 : U ^ 2 - U ∈ L) (hd : d ∈ L) (d0 : 0 < d) (e : U ^ 2 = (1 - U) ^ 4 * d) : False := by
  set k := U ^ 2 - U with hk
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have three : (3 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 3
  have pos : 0 < 1 + 2 * k := by nlinarith [sq_nonneg (2 * U - 1)]
  have c0 : 1 + d * (1 + 2 * k) ≠ 0 := by positivity
  refine hU ?_
  have : U = (d * (1 + 3 * k + k ^ 2) - k) / (1 + d * (1 + 2 * k)) := by
    rw [eq_div_iff c0, hk]
    linear_combination e
  rw [this]
  exact L.div_mem (L.sub_mem (L.mul_mem hd (L.add_mem (L.add_mem L.one_mem (L.mul_mem three h1)) (L.pow_mem h1 2))) h1)
    (L.add_mem L.one_mem (L.mul_mem hd (L.add_mem L.one_mem (L.mul_mem two h1))))

/-- **Slopes that may not be chosen.** -/
def Bad (A C h m : ℝ) : Prop := ∃ n : ℕ, (m * h ^ n) ^ 2 = A ∨ (m * h ^ n) ^ 2 = C

/-- The two leaves of a pair are never both bad. -/
theorem not_both_bad {U h : ℝ} (hU : U ∉ L) (h1 : U ^ 2 - U ∈ L) (U0 : 0 < U) (U1 : U < 1) (h0 : 0 < h) (hh : h ^ 2 = (1 - 2 * U) ^ 2) {m m' : ℝ} (e : m * m' = -1)
    (b : Bad (U / (1 - U) ^ 2) ((1 - U) / U ^ 2) h m) (b' : Bad (U / (1 - U) ^ 2) ((1 - U) / U ^ 2) h m') : False := by
  obtain ⟨n, b⟩ := b
  obtain ⟨n', b'⟩ := b'
  have V0 : 0 < 1 - U := by linarith
  have hL : h ^ 2 ∈ L := by
    have four : (4 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 4
    rw [hh, show (1 - 2 * U) ^ 2 = 1 + 4 * (U ^ 2 - U) by ring]; exact L.add_mem L.one_mem (L.mul_mem four h1)
  have d0 : 0 < (h ^ 2) ^ (n + n') := by positivity
  have dL : (h ^ 2) ^ (n + n') ∈ L := L.pow_mem hL _
  have d1 : (h ^ 2) ^ (n + n') ≤ 1 := pow_le_one₀ (by positivity) (by rw [hh]; nlinarith)
  have p : (m * h ^ n) ^ 2 * (m' * h ^ n') ^ 2 = (h ^ 2) ^ (n + n') := by
    rw [show (m * h ^ n) ^ 2 * (m' * h ^ n') ^ 2 = (m * m') ^ 2 * ((h ^ 2) ^ n * (h ^ 2) ^ n') by ring, e, pow_add]; ring
  have mix : ¬U / (1 - U) ^ 2 * ((1 - U) / U ^ 2) = (h ^ 2) ^ (n + n') := fun k => by
    have : U / (1 - U) ^ 2 * ((1 - U) / U ^ 2) = 1 / (U * (1 - U)) := by field_simp
    rw [this] at k
    have : 1 < 1 / (U * (1 - U)) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  rcases b with b | b <;> rcases b' with b' | b' <;> rw [b, b'] at p
  · refine no_power hU h1 dL d0 ?_
    rw [← p]; field_simp
  · exact mix p
  · exact mix (by rw [mul_comm]; exact p)
  · refine no_power (U := 1 - U) (fun k => hU ?_) (by rw [show (1 - U) ^ 2 - (1 - U) = U ^ 2 - U by ring]; exact h1) dL d0 ?_
    · have := L.sub_mem L.one_mem k; rwa [sub_sub_cancel] at this
    · rw [← p, show 1 - (1 - U) = U by ring]; field_simp

theorem sum_perm {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (f : Fin 3 → ℝ) : ∑ m, f m = f i + f j + f k := by
  have : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; omega
  rw [this, Finset.sum_insert (by simp [ij, ik]), Finset.sum_insert (by simp [jk]), Finset.sum_singleton]; ring

section Six
variable (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hL : partField x S ≤ L) {b : OrthonormalBasis (Fin 3) ℝ E} (hb : ∀ i, b i = ‖x (F i)‖⁻¹ • x (F i))

/-- The coordinates of the unit vector of `v` in the missed base. -/
noncomputable def co (x : V → E) (b : OrthonormalBasis (Fin 3) ℝ E) (v : V) (m : Fin 3) : ℝ := ⟪b m, ‖x v‖⁻¹ • x v⟫_ℝ

theorem g_co (v w : V) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : g x v w = co x b v i * co x b w i + co x b v j * co x b w j + co x b v k * co x b w k := by
  rw [← sum_perm ij ik jk (fun m => co x b v m * co x b w m), g, ← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun m _ => by rw [co, co, real_inner_comm (b m)]

include hx hb in
theorem co_zero {v : V} {i : Fin 3} : co x b v i = 0 ↔ ⟪x (F i), x v⟫_ℝ = 0 := by
  have n := fun v => inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v))
  rw [co, hb, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right (n _), or_iff_right (n _)]

include hx h hb in
/-- A blocker of the axis `i`: coordinate `i` is 0, the two others are not. -/
theorem co_blocker {v : V} {i : Fin 3} (hv : v ∈ blockers (orthGraph x) S (F i)) : co x b v i = 0 ∧ ∀ j, j ≠ i → co x b v j ≠ 0 := by
  refine ⟨(co_zero hx hb).2 hv.2.2, fun j ji k => ?_⟩
  exact blocker_one (square_of_ks hx) h hv.1 ji.symm hv.2 ⟨fun e => h.out j (e ▸ hv.1), (co_zero hx hb).1 k⟩

include hx h hL hb in
/-- **The two rays of one plane have the same coordinate squares**, a number outside `L`, if no label is zero. -/
theorem plane_squares (hz : ¬ZeroLabel L x S) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {u u' v w : V} (hu : u ∈ blockers (orthGraph x) S (F i))
    (hu' : u' ∈ blockers (orthGraph x) S (F i)) (hv : v ∈ blockers (orthGraph x) S (F j)) (hw : w ∈ blockers (orthGraph x) S (F k)) (uu : u ≠ u') :
    co x b u' k ^ 2 = co x b u k ^ 2 ∧ co x b u k ^ 2 ∉ L ∧ g x u u' ^ 2 = (1 - 2 * co x b u k ^ 2) ^ 2 ∧ (co x b u k ^ 2) ^ 2 - co x b u k ^ 2 ∈ L ∧ co x b u j ^ 2 = 1 - co x b u k ^ 2 := by
  have sel := selection_of_indep hx h.indep
  obtain ⟨u0, un⟩ := co_blocker hx h hb hu
  obtain ⟨u0', un'⟩ := co_blocker hx h hb hu'
  obtain ⟨v0, vn⟩ := co_blocker hx h hb hv
  obtain ⟨w0, wn⟩ := co_blocker hx h hb hw
  have nu := sel.g_self hu.1; have nu' := sel.g_self hu'.1
  rw [g_co (b := b) _ _ ij ik jk, u0] at nu
  rw [g_co (b := b) _ _ ij ik jk, u0'] at nu'
  have huv := g_mem hL hu.1 hv.1; have huv' := g_mem hL hu'.1 hv.1; have huw := g_mem hL hu.1 hw.1; have huw' := g_mem hL hu'.1 hw.1; have huu := g_mem hL hu.1 hu'.1
  have ek : ∀ {u : V}, co x b u i = 0 → g x u v = co x b u k * co x b v k := fun u0 => by rw [g_co (b := b) _ _ ij ik jk, u0, v0]; ring
  have ej : ∀ {u : V}, co x b u i = 0 → g x u w = co x b u j * co x b w j := fun u0 => by rw [g_co (b := b) _ _ ij ik jk, u0, w0]; ring
  have eu : g x u u' = co x b u j * co x b u' j + co x b u k * co x b u' k := by rw [g_co (b := b) _ _ ij ik jk, u0]; ring
  rw [ek u0, mul_pow] at huv; rw [ek u0', mul_pow] at huv'; rw [ej u0, mul_pow] at huw; rw [ej u0', mul_pow] at huw'
  have a1 := pow_ne_zero 2 (un j ij.symm); have a2 := pow_ne_zero 2 (un k ik.symm); have a1' := pow_ne_zero 2 (un' j ij.symm); have a2' := pow_ne_zero 2 (un' k ik.symm)
  have b2 := pow_ne_zero 2 (vn k jk.symm); have c2 := pow_ne_zero 2 (wn j jk)
  have n1 : co x b u j ^ 2 = 1 - co x b u k ^ 2 := by linear_combination nu
  have n1' : co x b u' j ^ 2 = 1 - co x b u' k ^ 2 := by linear_combination nu'
  -- both squares in `L` give a label zero
  have both : co x b u k ^ 2 ∈ L → co x b u' k ^ 2 ∈ L → False := fun m m' => by
    refine hz ⟨u, hu.1, u', hu'.1, v, hv.1, uu, ?_, ?_, ?_⟩
    · rintro rfl; exact vn i ij u0
    · rintro rfl; exact vn i ij u0'
    have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
    have hV : co x b v k ^ 2 ∈ L := by have := L.div_mem huv m; rwa [mul_div_cancel_left₀ _ a2] at this
    have cross : co x b u j * co x b u' j * (co x b u k * co x b u' k) ∈ L := by
      rw [show co x b u j * co x b u' j * (co x b u k * co x b u' k) =
        (g x u u' ^ 2 - (1 - co x b u k ^ 2) * (1 - co x b u' k ^ 2) - co x b u k ^ 2 * co x b u' k ^ 2) / 2 by rw [eu, ← n1, ← n1']; ring]
      exact L.div_mem (L.sub_mem (L.sub_mem huu (L.mul_mem (L.sub_mem L.one_mem m) (L.sub_mem L.one_mem m'))) (L.mul_mem m m')) two
    rw [tri_eq, t, eu, ek u0', g_comm v u, ek u0]
    rw [show (co x b u j * co x b u' j + co x b u k * co x b u' k) * (co x b u' k * co x b v k) * (co x b u k * co x b v k) =
      co x b v k ^ 2 * (co x b u k ^ 2 * co x b u' k ^ 2 + co x b u j * co x b u' j * (co x b u k * co x b u' k)) by ring]
    exact L.mul_mem hV (L.add_mem (L.mul_mem m m') cross)
  have same : co x b u' k ^ 2 = co x b u k ^ 2 := by
    by_contra ne
    rw [n1] at huw a1; rw [n1'] at huw' a1'
    exact both (IslandField.solve_two huv' huv huw' huw b2 c2 a2 a1 ne) (IslandField.solve_two huv huv' huw huw' b2 c2 a2' a1' (Ne.symm ne))
  have notL : co x b u k ^ 2 ∉ L := fun m => both m (same ▸ m)
  have gg : g x u u' ^ 2 = (1 - 2 * co x b u k ^ 2) ^ 2 := by
    have lt := sel.g_lt hu.1 hu'.1 uu
    have j2 : co x b u' j ^ 2 = co x b u j ^ 2 := by rw [n1, n1', same]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 same with e1 | e1 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 j2 with e2 | e2 <;> rw [eu, e1, e2] at lt ⊢
    · exact absurd lt (by rw [show co x b u j * co x b u j + co x b u k * co x b u k = 1 by linear_combination nu]; norm_num)
    · rw [show co x b u j * -co x b u j + co x b u k * co x b u k = -(1 - 2 * co x b u k ^ 2) by linear_combination -n1]; ring
    · rw [show co x b u j * co x b u j + co x b u k * -co x b u k = 1 - 2 * co x b u k ^ 2 by linear_combination n1]
    · exact absurd lt (by rw [show co x b u j * -co x b u j + co x b u k * -co x b u k = -1 by linear_combination -nu]; norm_num)
  refine ⟨same, notL, gg, ?_, n1⟩
  have four : (4 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 4
  rw [show (co x b u k ^ 2) ^ 2 - co x b u k ^ 2 = (g x u u' ^ 2 - 1) / 4 by rw [gg]; ring]
  exact L.div_mem (L.sub_mem huu L.one_mem) four

end Six

/-- **Two blockers of every axis, and no more: some label is zero.** -/
theorem six_zero (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hL : partField x S ≤ L) {u u' : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i))
    (hu' : ∀ i, u' i ∈ blockers (orthGraph x) S (F i)) (uu : ∀ i, u i ≠ u' i) (all : ∀ v ∈ S, ∃ i, v = u i ∨ v = u' i) : ZeroLabel L x S := by
  classical
  by_contra hz
  have axes : IsAxes (x ∘ F) := ⟨fun i => hx.ne_zero _, fun i j ij => (h.base i j ij).2⟩
  obtain ⟨b, hb⟩ := axes.basis
  replace hb : ∀ i, b i = ‖x (F i)‖⁻¹ • x (F i) := hb
  have p0 := plane_squares hx h hL hb hz (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (hu 0) (hu' 0) (hu 1) (hu 2) (uu 0)
  have p1 := plane_squares hx h hL hb hz (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (hu 1) (hu' 1) (hu 0) (hu 2) (uu 1)
  have p2 := plane_squares hx h hL hb hz (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (hu 2) (hu' 2) (hu 0) (hu 1) (uu 2)
  set U := co x b (u 0) 2 ^ 2 with hU
  have sel := selection_of_indep hx h.indep
  have cb := fun {v : V} {i : Fin 3} (hv : v ∈ blockers (orthGraph x) S (F i)) => co_blocker hx h hb hv
  have eV : co x b (u 1) 2 ^ 2 = 1 - U := by
    refine kappa p0.2.1 p1.2.1 p0.2.2.2.1 p1.2.2.2.1 ?_
    have := g_mem hL (hu 0).1 (hu 1).1
    rw [g_co (b := b) _ _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), (cb (hu 0)).1, (cb (hu 1)).1] at this
    rw [hU, ← mul_pow]; convert this using 1; ring
  have eW : co x b (u 2) 1 ^ 2 = U := by
    have : co x b (u 2) 1 ^ 2 = 1 - (1 - U) := by
      refine kappa (L := L) (fun k => p0.2.1 ?_) p2.2.1 ?_ p2.2.2.2.1 ?_
      · have := L.sub_mem L.one_mem k; rwa [sub_sub_cancel] at this
      · rw [show (1 - U) ^ 2 - (1 - U) = U ^ 2 - U by ring]; exact p0.2.2.2.1
      · have := g_mem hL (hu 0).1 (hu 2).1
        rw [g_co (b := b) _ _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), (cb (hu 0)).1, (cb (hu 2)).1] at this
        rw [← p0.2.2.2.2, ← mul_pow]; convert this using 1; ring
    rw [this]; ring
  have U0 : 0 < U := by have := (cb (hu 0)).2 2 (by decide); positivity
  have U1 : U < 1 := by have := (cb (hu 0)).2 1 (by decide); have : 0 < co x b (u 0) 1 ^ 2 := by positivity
                        rw [p0.2.2.2.2] at this; linarith
  have V0 : 0 < 1 - U := by linarith
  -- the two stars: `l` spans, with the axis, the plane at a right angle to the centre
  set G := g x (u 0) (u' 0) with hG
  have G0 : G ≠ 0 := sel.g_ne (hu 0).1 (hu' 0).1
  let l : V → E := fun s => (-co x b s 2) • b 1 + co x b s 1 • b 2
  have on : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := fun i j => b.inner_eq_ite i j
  -- the slope of a vector; the second star gets the sign of `G`
  let sg : V → ℝ := fun s => if s = u 0 then 1 else SignType.sign G
  let m : V → V → ℝ := fun s v => sg s * ⟪l s, x v⟫_ℝ / ⟪b 0, x v⟫_ℝ
  have center : ∀ s, s = u 0 ∨ s = u' 0 → s ∈ blockers (orthGraph x) S (F 0) ∧ co x b s 2 ^ 2 = U ∧ co x b s 1 ^ 2 = 1 - U ∧ co x b s 0 = 0 ∧ sg s ^ 2 = 1 := by
    intro s hs
    have sg2 : sg s ^ 2 = 1 := by
      simp only [sg]; split_ifs
      · ring
      · rcases lt_or_gt_of_ne G0 with k | k <;> simp [sign_neg, sign_pos, k]
    have n : ∀ s, s ∈ blockers (orthGraph x) S (F 0) → co x b s 2 ^ 2 = U → co x b s 1 ^ 2 = 1 - U := fun s hs e => by
      have := sel.g_self hs.1
      rw [g_co (b := b) _ _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), (cb hs).1] at this
      linear_combination this - e
    rcases hs with rfl | rfl
    · exact ⟨hu 0, rfl, n _ (hu 0) rfl, (cb (hu 0)).1, sg2⟩
    · exact ⟨hu' 0, p0.1, n _ (hu' 0) p0.1, (cb (hu' 0)).1, sg2⟩
  have lx : ∀ s v, ⟪l s, x v⟫_ℝ = -co x b s 2 * ⟪b 1, x v⟫_ℝ + co x b s 1 * ⟪b 2, x v⟫_ℝ := fun s v => by
    simp only [l, inner_add_left, real_inner_smul_left]
  -- a vector in the plane of the star `s`
  have plane : ∀ s v, (s = u 0 ∨ s = u' 0) → ⟪x v, x s⟫_ℝ = 0 → ⟪b 1, x v⟫_ℝ = -co x b s 2 * ⟪l s, x v⟫_ℝ ∧ ⟪b 2, x v⟫_ℝ = co x b s 1 * ⟪l s, x v⟫_ℝ := fun s v hs o => by
    obtain ⟨-, c2, c1, c0, -⟩ := center s hs
    have o' : co x b s 1 * ⟪b 1, x v⟫_ℝ + co x b s 2 * ⟪b 2, x v⟫_ℝ = 0 := by
      have k : ⟪x v, ‖x s‖⁻¹ • x s⟫_ℝ = 0 := by rw [real_inner_smul_right, o, mul_zero]
      rw [← b.sum_inner_mul_inner, Fin.sum_univ_three] at k
      change ⟪x v, b 0⟫_ℝ * co x b s 0 + ⟪x v, b 1⟫_ℝ * co x b s 1 + ⟪x v, b 2⟫_ℝ * co x b s 2 = 0 at k
      rw [c0, real_inner_comm (b 1), real_inner_comm (b 2)] at k; linear_combination k
    rw [lx]
    constructor
    · linear_combination (-⟪b 1, x v⟫_ℝ) * (c1 + c2) + co x b s 1 * o'
    · linear_combination (-⟪b 2, x v⟫_ℝ) * (c1 + c2) + co x b s 2 * o'
  have full : ∀ v w, ⟪x v, x w⟫_ℝ = ⟪b 0, x v⟫_ℝ * ⟪b 0, x w⟫_ℝ + ⟪b 1, x v⟫_ℝ * ⟪b 1, x w⟫_ℝ + ⟪b 2, x v⟫_ℝ * ⟪b 2, x w⟫_ℝ := fun v w => by
    rw [← b.sum_inner_mul_inner, Fin.sum_univ_three, real_inner_comm (b 0), real_inner_comm (b 1), real_inner_comm (b 2)]
  have Gco : co x b (u 0) 2 * co x b (u' 0) 2 + co x b (u 0) 1 * co x b (u' 0) 1 = G := by
    rw [hG, g_co (b := b) _ _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), (cb (hu 0)).1]; ring
  have absG : SignType.sign G * G = |G| := sign_mul_self G
  -- right angles in terms of slopes
  have ortho : ∀ s s' v w, (s = u 0 ∨ s = u' 0) → (s' = u 0 ∨ s' = u' 0) → ⟪x v, x s⟫_ℝ = 0 → ⟪x w, x s'⟫_ℝ = 0 → ⟪b 0, x v⟫_ℝ ≠ 0 → ⟪b 0, x w⟫_ℝ ≠ 0 → ⟪x v, x w⟫_ℝ = 0 →
      (s = s' → m s v * m s' w = -1) ∧ (s ≠ s' → m s v * m s' w * |G| = -1) := fun s s' v w hs hs' o o' v0 w0 vw => by
    obtain ⟨e1, e2⟩ := plane s v hs o
    obtain ⟨e1', e2'⟩ := plane s' w hs' o'
    obtain ⟨-, c2, c1, -, q⟩ := center s hs
    rw [full, e1, e2, e1', e2'] at vw
    constructor
    · rintro rfl
      simp only [m]
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero v0 w0)]
      linear_combination vw + (⟪l s, x v⟫_ℝ * ⟪l s, x w⟫_ℝ) * q - (⟪l s, x v⟫_ℝ * ⟪l s, x w⟫_ℝ) * (c1 + c2)
    · intro ne
      have two : sg s * sg s' = SignType.sign G ∧ co x b s 2 * co x b s' 2 + co x b s 1 * co x b s' 1 = G := by
        rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
        · exact absurd rfl ne
        · exact ⟨by simp [sg, (uu 0).symm], Gco⟩
        · exact ⟨by simp [sg, (uu 0).symm], by rw [← Gco]; ring⟩
        · exact absurd rfl ne
      simp only [m]
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero v0 w0), ← absG]
      have ss : (SignType.sign G : ℝ) * SignType.sign G = 1 := by
        rcases lt_or_gt_of_ne G0 with k | k <;> simp [sign_neg, sign_pos, k]
      linear_combination vw + (⟪l s, x v⟫_ℝ * ⟪l s', x w⟫_ℝ * SignType.sign G * G) * two.1 + (⟪l s, x v⟫_ℝ * ⟪l s', x w⟫_ℝ * G) * ss - (⟪l s, x v⟫_ℝ * ⟪l s', x w⟫_ℝ) * two.2
  have h0 : 0 < |G| := abs_pos.2 G0
  have h2 : |G| ^ 2 = (1 - 2 * U) ^ 2 := by rw [sq_abs]; exact p0.2.2.1
  set B : ℝ → Prop := Bad (U / (1 - U) ^ 2) ((1 - U) / U ^ 2) |G| with hB
  have nb : ∀ {p q : ℝ}, p * q = -1 → B p → B q → False := fun e k k' => not_both_bad p0.2.1 p0.2.2.2.1 U0 U1 h0 h2 e k k'
  have step : ∀ {p q r : ℝ}, r * q = -1 → p * q * |G| = -1 → B r → B p := fun {p q r} e e' k => by
    have q0 : q ≠ 0 := by rintro rfl; norm_num at e
    have : r = p * |G| := mul_right_cancel₀ q0 (by linear_combination e - e')
    obtain ⟨n, k⟩ := k
    exact ⟨n + 1, by rw [this] at k; rw [pow_succ']; convert k using 2 <;> ring⟩
  -- the selected leaves
  let sel' : ℝ → Prop := fun p => ¬B p ∧ (0 < p ∨ ∃ q, p * q = -1 ∧ B q)
  let M : Set V := {v | ⟪b 0, x v⟫_ℝ ≠ 0 ∧ ∃ s, (s = u 0 ∨ s = u' 0) ∧ ⟪x v, x s⟫_ℝ = 0 ∧ sel' (m s v)}
  have b0 : ∀ v, ⟪b 0, x v⟫_ℝ = 0 ↔ ⟪x (F 0), x v⟫_ℝ = 0 := fun v => by
    rw [hb, real_inner_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero _)))]
  refine no_picks (square_of_ks hx) h (noColouring_of_ks hx) 0 (M := M) (fun s y z hs fs bs dj => ?_) (fun v hv w hw a => ?_) (fun v hv a => ?_) (fun v hv bl => ?_)
  · have hs' : s = u 0 ∨ s = u' 0 := by
      obtain ⟨i, hi⟩ := all s hs
      have : i = 0 := by
        by_contra ne
        have hb' : s ∈ blockers (orthGraph x) S (F i) := by rcases hi with rfl | rfl; exacts [hu i, hu' i]
        exact blocker_one (square_of_ks hx) h hs (Ne.symm ne) fs hb'.2
      subst this; exact hi
    have int := interior_left (square_of_ks hx) h fs bs dj
    have int' := interior_left (square_of_ks hx) h fs (Base.swap bs) (fun j => ⟨(dj j).1, (dj j).2.2, (dj j).2.1⟩)
    have y0 : ⟪b 0, x y⟫_ℝ ≠ 0 := fun k => (int 0).2 ⟨(int 0).1, by rw [real_inner_comm]; exact (b0 y).1 k⟩
    have z0 : ⟪b 0, x z⟫_ℝ ≠ 0 := fun k => (int' 0).2 ⟨(int' 0).1, by rw [real_inner_comm]; exact (b0 z).1 k⟩
    have oy : ⟪x y, x s⟫_ℝ = 0 := bs.1.symm.2
    have oz : ⟪x z, x s⟫_ℝ = 0 := bs.2.1.symm.2
    have e := (ortho s s y z hs' hs' oy oz y0 z0 bs.2.2.2).1 rfl
    have e' : m s z * m s y = -1 := by rw [mul_comm]; exact e
    by_cases k1 : B (m s y)
    · exact Or.inr ⟨z0, s, hs', oz, fun k => nb e k1 k, Or.inr ⟨_, e', k1⟩⟩
    by_cases k2 : B (m s z)
    · exact Or.inl ⟨y0, s, hs', oy, k1, Or.inr ⟨_, e, k2⟩⟩
    by_cases p : 0 < m s y
    · exact Or.inl ⟨y0, s, hs', oy, k1, Or.inl p⟩
    · refine Or.inr ⟨z0, s, hs', oz, k2, Or.inl ?_⟩
      by_contra q
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 p) (not_lt.1 q)]
  · obtain ⟨v0, s, hs, ov, nv, cv⟩ := hv
    obtain ⟨w0, s', hs', ow, nw, cw⟩ := hw
    have o := ortho s s' v w hs hs' ov ow v0 w0 a.2
    by_cases ss : s = s'
    · have e := o.1 ss
      have pv : 0 < m s v := cv.resolve_right fun ⟨q, e1, bq⟩ => nw (by
        have p0 : m s v ≠ 0 := fun k => by rw [k, zero_mul] at e; norm_num at e
        rwa [mul_left_cancel₀ p0 (e1.trans e.symm)] at bq)
      have pw : 0 < m s' w := cw.resolve_right fun ⟨q, e1, bq⟩ => nv (by
        have p0 : m s' w ≠ 0 := fun k => by rw [k, mul_zero] at e; norm_num at e
        rwa [mul_left_cancel₀ p0 (e1.trans (e.symm.trans (mul_comm _ _)))] at bq)
      nlinarith [mul_pos pv pw]
    · have e := o.2 ss
      rcases cw with pw | ⟨q, e1, bq⟩
      · rcases cv with pv | ⟨q, e1, bq⟩
        · nlinarith [mul_pos (mul_pos pv pw) h0]
        · exact nw (step (p := m s' w) (q := m s v) (r := q) (by rw [mul_comm]; exact e1) (by rw [mul_comm (m s' w)]; exact e) bq)
      · exact nv (step (p := m s v) (q := m s' w) (r := q) (by rw [mul_comm]; exact e1) e bq)
  · exact hv.1 ((b0 v).2 (by rw [real_inner_comm]; exact a.2))
  · obtain ⟨a, haS, na, va⟩ := bl
    obtain ⟨v0, s, hs, ov, nv, -⟩ := hv
    refine nv ⟨0, ?_⟩
    obtain ⟨-, c2, c1, -, q⟩ := center s hs
    obtain ⟨e1, e2⟩ := plane s v hs ov
    have o : ⟪b 0, x v⟫_ℝ * co x b a 0 + ⟪b 1, x v⟫_ℝ * co x b a 1 + ⟪b 2, x v⟫_ℝ * co x b a 2 = 0 := by
      have k : ⟪x v, ‖x a‖⁻¹ • x a⟫_ℝ = 0 := by rw [real_inner_smul_right, va.2, mul_zero]
      rw [← b.sum_inner_mul_inner, Fin.sum_univ_three, real_inner_comm (b 0), real_inner_comm (b 1), real_inner_comm (b 2)] at k
      exact k
    have na' : ∀ {i}, a ∈ blockers (orthGraph x) S (F i) → co x b a 0 ^ 2 + co x b a 1 ^ 2 + co x b a 2 ^ 2 = 1 := fun hh => by
      have := sel.g_self hh.1
      rw [g_co (b := b) _ _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)] at this
      linear_combination this
    obtain ⟨i, hi⟩ := all a haS
    have hai : a ∈ blockers (orthGraph x) S (F i) := by rcases hi with rfl | rfl; exacts [hu i, hu' i]
    have hi0 : i ≠ 0 := by rintro rfl; exact na hai.2
    have i12 : i = 1 ∨ i = 2 := by omega
    rw [pow_zero, mul_one]
    simp only [m]
    rw [div_pow, mul_pow, q, one_mul]
    rcases i12 with rfl | rfl
    · left
      have a2 : co x b a 2 ^ 2 = 1 - U := by
        rcases hi with rfl | rfl
        · exact eV
        · rw [p1.1, eV]
      have a1 := (cb hai).1
      have a0 : co x b a 0 ^ 2 = U := by have := na' hai; rw [a1, a2] at this; linarith
      rw [a1, e2] at o
      rw [div_eq_div_iff (pow_ne_zero 2 v0) (by positivity)]
      have k : ⟪b 0, x v⟫_ℝ * co x b a 0 = -(co x b s 1 * ⟪l s, x v⟫_ℝ * co x b a 2) := by linear_combination o
      linear_combination -(⟪b 0, x v⟫_ℝ * co x b a 0 - co x b s 1 * ⟪l s, x v⟫_ℝ * co x b a 2) * k + ⟪b 0, x v⟫_ℝ ^ 2 * a0 - ⟪l s, x v⟫_ℝ ^ 2 * co x b a 2 ^ 2 * c1 -
        ⟪l s, x v⟫_ℝ ^ 2 * (1 - U) * a2
    · right
      have a1 : co x b a 1 ^ 2 = U := by
        rcases hi with rfl | rfl
        · exact eW
        · rw [p2.1, eW]
      have a2 := (cb hai).1
      have a0 : co x b a 0 ^ 2 = 1 - U := by have := na' hai; rw [a1, a2] at this; linarith
      rw [a2, e1] at o
      rw [div_eq_div_iff (pow_ne_zero 2 v0) (by positivity)]
      have k : ⟪b 0, x v⟫_ℝ * co x b a 0 = co x b s 2 * ⟪l s, x v⟫_ℝ * co x b a 1 := by linear_combination o
      linear_combination -(⟪b 0, x v⟫_ℝ * co x b a 0 + co x b s 2 * ⟪l s, x v⟫_ℝ * co x b a 1) * k + ⟪b 0, x v⟫_ℝ ^ 2 * a0 - ⟪l s, x v⟫_ℝ ^ 2 * co x b a 1 ^ 2 * c2 -
        ⟪l s, x v⟫_ℝ ^ 2 * U * a1

/-- **Sections 1, 3 and 5**: an independent set that misses exactly one base has a triangle with label zero and spans the space.  Any Kochen-Specker system. -/
theorem zero_label (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hL : partField x S ≤ L) : ZeroLabel L x S ∧ ¬∃ n : E, n ≠ 0 ∧ ∀ v ∈ S, ⟪n, x v⟫_ℝ = 0 := by
  classical
  by_cases one : ∃ i s, ∀ a, a ∈ blockers (orthGraph x) S (F i) ↔ a = s
  · obtain ⟨i, s, hs⟩ := one
    obtain ⟨a, b, m, -, -⟩ := exact_product hx h hs
    exact ⟨Middle.zero hx hL m, Middle.spans hx m⟩
  push Not at one
  choose u hu using blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx)
  have two : ∀ i, ∃ u' ∈ blockers (orthGraph x) S (F i), u i ≠ u' := fun i => by
    by_contra n
    push Not at n
    obtain ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := one i (u i)
    · exact h2 (n _ h1).symm
    · exact h1 (h2 ▸ hu i)
  choose u' hu' uu using two
  refine ⟨?_, two_spans hx h (hu 0) (hu' 0) (hu 1) (hu' 1) (uu 0) (uu 1)⟩
  have dis : ∀ {i j v w}, v ∈ blockers (orthGraph x) S (F i) → w ∈ blockers (orthGraph x) S (F j) → i ≠ j → v ≠ w := fun {i j v w} hv hw ij e =>
    blocker_one (square_of_ks hx) h hv.1 ij hv.2 (e ▸ hw.2)
  by_cases all : ∀ v ∈ S, ∃ i, v = u i ∨ v = u' i
  · exact six_zero hx h hL hu hu' uu all
  · push Not at all
    obtain ⟨v, hv, nv⟩ := all
    refine (selection_of_indep hx h.indep).zero_of_seven hL ?_
    let T : Finset V := {v, u 0, u' 0, u 1, u' 1, u 2, u' 2}
    have c : T.card = 7 := by
      have d := fun i j (ij : i ≠ j) => And.intro (dis (hu i) (hu j) ij) (And.intro (dis (hu i) (hu' j) ij) (And.intro (dis (hu' i) (hu j) ij) (dis (hu' i) (hu' j) ij)))
      have d01 := d 0 1 (by decide); have d02 := d 0 2 (by decide); have d12 := d 1 2 (by decide)
      have n0 := nv 0; have n1 := nv 1; have n2 := nv 2
      have q0 := uu 0; have q1 := uu 1; have q2 := uu 2
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;> tauto
    have sub : (T : Set V) ⊆ S := by
      intro w hw
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hv, (hu 0).1, (hu' 0).1, (hu 1).1, (hu' 1).1, (hu 2).1, (hu' 2).1]
    calc (7 : ℕ∞) = ((T.card : ℕ) : ℕ∞) := by rw [c]; rfl
      _ = (T : Set V).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
      _ ≤ S.encard := Set.encard_le_encard sub

end SignField
