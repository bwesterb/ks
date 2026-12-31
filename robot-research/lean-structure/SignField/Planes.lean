import SignField.Blockers

/-!
# What a missing sign would do: `S` in the coordinate planes of one frame (math-model 064i, section 1)

`s, a, b` a middle: `a·b = (a·s)(s·b)` for unit vectors.  If some signed product of `S` is not in `L`, there is an orthogonal frame such that every ray of `S` lies in exactly one of
its three coordinate planes.  No Kochen-Specker property is used beyond the middle.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {L : Subfield ℝ}

/-- Of the three numbers exactly `c i` is zero: a vector in one coordinate plane, not on an axis. -/
def Side (c : Fin 3 → ℝ) (i : Fin 3) : Prop := c i = 0 ∧ ∀ j, j ≠ i → c j ≠ 0

/-- The coordinates of the ray `v` in the frame `f`. -/
noncomputable def coord (x : V → E) (f : Fin 3 → E) (v : V) (i : Fin 3) : ℝ := ⟪f i, x v⟫_ℝ

/-- Inner products in an orthonormal frame. -/
theorem expand {f : Fin 3 → E} (hf : Orthonormal ℝ f) (p q : E) : ⟪p, q⟫_ℝ = ∑ i, ⟪f i, p⟫_ℝ * ⟪f i, q⟫_ℝ := by
  have o := orthonormal_iff_ite.1 hf
  have e : ∀ i, ⟪f i, f i⟫_ℝ = 1 := fun i => by rw [o, ite_eq_left rfl]
  rw [parseval (hf.ne_zero 0) (hf.ne_zero 1) (hf.ne_zero 2) (by rw [o, ite_eq_right (by decide)]) (by rw [o, ite_eq_right (by decide)]) (by rw [o, ite_eq_right (by decide)]) p q,
    Fin.sum_univ_three, e, e, e, real_inner_comm p, real_inner_comm p, real_inner_comm p]
  ring

/-- Three orthogonal vectors, normalised. -/
theorem orthonormal_of {U P N : E} (hU : U ≠ 0) (hP : P ≠ 0) (hN : N ≠ 0) (UP : ⟪U, P⟫_ℝ = 0) (UN : ⟪U, N⟫_ℝ = 0) (PN : ⟪P, N⟫_ℝ = 0) :
    Orthonormal ℝ ![‖U‖⁻¹ • U, ‖P‖⁻¹ • P, ‖N‖⁻¹ • N] := by
  have one : ∀ {v : E}, v ≠ 0 → ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫_ℝ = 1 := fun {v} hv => by
    have := norm_ne_zero_iff.2 hv
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have nul : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫_ℝ = 0 := fun {v w} h => by rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]
  have nul' : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪‖w‖⁻¹ • w, ‖v‖⁻¹ • v⟫_ℝ = 0 := fun {v w} h => nul (by rw [real_inner_comm]; exact h)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [one hU, nul UP, nul UN, nul' UP, one hP, nul PN, nul' UN, nul' PN, one hN]

/-- `c + d·u` with `c, d, u²` in `L`, `u` not in `L` and square in `L`: `c = 0` or `d = 0`. -/
theorem zero_or_zero {c d u : ℝ} (hc : c ∈ L) (hd : d ∈ L) (hu : u ∉ L) (h2 : u ^ 2 ∈ L) (h : (c + d * u) ^ 2 ∈ L) : c = 0 ∨ d = 0 := by
  by_contra k
  push Not at k
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  apply hu
  have : u = ((c + d * u) ^ 2 - c ^ 2 - d ^ 2 * u ^ 2) / (2 * c * d) := by
    have := k.1; have := k.2; field_simp; ring
  rw [this]
  exact L.div_mem (L.sub_mem (L.sub_mem h (L.pow_mem hc 2)) (L.mul_mem (L.pow_mem hd 2) h2)) (L.mul_mem (L.mul_mem two hc) hd)

/-- **Section 1.**  A middle, and some signed product of `S` not in `L`: every ray of `S` lies in exactly one coordinate plane of one orthonormal frame. -/
theorem three_planes (sel : Selection x S) (hL : partField x S ≤ L) {s a b : V} (m : Middle x S s a b) (hE : ¬∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, t x p q r ∈ L) :
    ∃ f : Fin 3 → E, Orthonormal ℝ f ∧ ∀ v ∈ S, ∃ i, Side (coord x f v) i := by
  obtain ⟨hs, ha, hb⟩ := m.mem
  obtain ⟨as, bs, ab⟩ := m.ne
  -- representatives with inner product 1 with the unit vector `σ` of `s`
  let Y : V → E := fun v => (g x v s)⁻¹ • ‖x v‖⁻¹ • x v
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Y s := ⟨_, rfl⟩
  have gn := fun v (hv : v ∈ S) => sel.g_ne hv hs
  have YY : ∀ v w, ⟪Y v, Y w⟫_ℝ = g x v w / (g x v s * g x w s) := fun v w => by
    simp only [Y]
    rw [real_inner_smul_left, real_inner_smul_right _ (‖x w‖⁻¹ • x w), div_eq_mul_inv, mul_inv]
    change _ * (_ * g x v w) = _; ring
  have sY : ∀ v ∈ S, ⟪σ, Y v⟫_ℝ = 1 := fun v hv => by rw [hσ, YY, sel.g_self hs, g_comm s v, one_mul, div_self (gn v hv)]
  have sq : ∀ v ∈ S, ∀ w ∈ S, ⟪Y v, Y w⟫_ℝ ^ 2 ∈ L := fun v hv w hw => by
    rw [YY, div_pow, mul_pow]; exact L.div_mem (g_mem hL hv hw) (L.mul_mem (g_mem hL hv hs) (g_mem hL hw hs))
  have nn : ∀ v ∈ S, ⟪Y v, Y v⟫_ℝ ∈ L := fun v hv => by
    rw [YY, sel.g_self hv, ← pow_two]; exact L.div_mem L.one_mem (g_mem hL hv hs)
  have big : ∀ v ∈ S, v ≠ s → 1 < ⟪Y v, Y v⟫_ℝ := fun v hv vs => by
    rw [YY, sel.g_self hv, ← pow_two, one_lt_div (by have := gn v hv; positivity)]; exact sel.g_lt hv hs vs
  have hab : ⟪Y a, Y b⟫_ℝ = 1 := by
    have e : g x a b = g x a s * g x b s := by
      have p := m.product
      have na := sel.norm ha; have nb := sel.norm hb; have ns := sel.norm hs
      rw [real_inner_self_eq_norm_sq] at p
      simp only [g, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (x s) (x b)]
      field_simp
      linear_combination p
    rw [YY, e, div_self (mul_ne_zero (gn a ha) (gn b hb))]
  have ss : ⟪σ, σ⟫_ℝ = 1 := by have := sY s hs; rwa [← hσ] at this
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪Y a, Y a⟫_ℝ - 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪Y b, Y b⟫_ℝ - 1 := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; linarith [big a ha as]
  have β0 : 0 < β := by rw [hβ]; linarith [big b hb bs]
  have αL : α ∈ L := by rw [hα]; exact L.sub_mem (nn a ha) L.one_mem
  have βL : β ∈ L := by rw [hβ]; exact L.sub_mem (nn b hb) L.one_mem
  obtain ⟨A, hA⟩ : ∃ A, A = Y a - σ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Y b - σ := ⟨_, rfl⟩
  have as1 : ⟪Y a, σ⟫_ℝ = 1 := by rw [real_inner_comm]; exact sY a ha
  have bs1 : ⟪Y b, σ⟫_ℝ = 1 := by rw [real_inner_comm]; exact sY b hb
  have sA : ⟪σ, A⟫_ℝ = 0 := by rw [hA, inner_sub_right, sY a ha, ss, sub_self]
  have sB : ⟪σ, B⟫_ℝ = 0 := by rw [hB, inner_sub_right, sY b hb, ss, sub_self]
  have AA : ⟪A, A⟫_ℝ = α := by rw [hA, inner_sub_left, inner_sub_right, inner_sub_right, sY a ha, as1, ss, hα]; ring
  have BB : ⟪B, B⟫_ℝ = β := by rw [hB, inner_sub_left, inner_sub_right, inner_sub_right, sY b hb, bs1, ss, hβ]; ring
  have AB : ⟪A, B⟫_ℝ = 0 := by rw [hA, hB, inner_sub_left, inner_sub_right, inner_sub_right, hab, as1, sY b hb, ss]; ring
  have As : ⟪A, σ⟫_ℝ = 0 := by rw [real_inner_comm]; exact sA
  have Bs : ⟪B, σ⟫_ℝ = 0 := by rw [real_inner_comm]; exact sB
  have BA : ⟪B, A⟫_ℝ = 0 := by rw [real_inner_comm]; exact AB
  have σ0 : σ ≠ 0 := by rintro e; rw [e, inner_zero_left] at ss; exact zero_ne_one ss
  have A0 : A ≠ 0 := by rintro e; rw [e, inner_zero_left] at AA; exact α0.ne AA
  have B0 : B ≠ 0 := by rintro e; rw [e, inner_zero_left] at BB; exact β0.ne BB
  -- the two numbers of a ray
  obtain ⟨u, hu⟩ : ∃ u : V → ℝ, ∀ v, u v = ⟪Y a, Y v⟫_ℝ := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ, ∀ v, w v = ⟪Y b, Y v⟫_ℝ := ⟨_, fun _ => rfl⟩
  have AY : ∀ v ∈ S, ⟪A, Y v⟫_ℝ = u v - 1 := fun v hv => by rw [hA, inner_sub_left, sY v hv, hu]
  have BY : ∀ v ∈ S, ⟪B, Y v⟫_ℝ = w v - 1 := fun v hv => by rw [hB, inner_sub_left, sY v hv, hw]
  have prod : ∀ p ∈ S, ∀ q ∈ S, ⟪Y p, Y q⟫_ℝ = 1 + (u p - 1) * (u q - 1) / α + (w p - 1) * (w q - 1) / β := fun p hp q hq => by
    rw [parseval σ0 A0 B0 sA sB AB, real_inner_comm σ, real_inner_comm A, real_inner_comm B, sY p hp, sY q hq, AY p hp, AY q hq, BY p hp, BY q hq, ss, AA, BB]; ring
  have u2 : ∀ v ∈ S, u v ^ 2 ∈ L := fun v hv => by rw [hu]; exact sq a ha v hv
  have w2 : ∀ v ∈ S, w v ^ 2 ∈ L := fun v hv => by rw [hw]; exact sq b hb v hv
  have u0 : ∀ v ∈ S, u v ≠ 0 := fun v hv => by rw [hu, YY]; exact div_ne_zero (sel.g_ne ha hv) (mul_ne_zero (gn a ha) (gn v hv))
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have sum : ∀ v ∈ S, u v / α + w v / β ∈ L := fun v hv => by
    have e := prod v hv v hv
    have : u v / α + w v / β = (1 + 1 / α + 1 / β + u v ^ 2 / α + w v ^ 2 / β - ⟪Y v, Y v⟫_ℝ) / 2 := by rw [e]; field_simp; ring
    rw [this]
    exact L.div_mem (L.sub_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem L.one_mem (L.div_mem L.one_mem αL)) (L.div_mem L.one_mem βL)) (L.div_mem (u2 v hv) αL))
      (L.div_mem (w2 v hv) βL)) (nn v hv)) two
  have good : ∀ v ∈ S, u v / α + w v / β ≠ 0 → u v ∈ L ∧ w v ∈ L := fun v hv n => by
    have d : u v / α - w v / β ∈ L := by
      have : u v / α - w v / β = (u v ^ 2 / α ^ 2 - w v ^ 2 / β ^ 2) / (u v / α + w v / β) := by rw [eq_div_iff n]; ring
      rw [this]
      exact L.div_mem (L.sub_mem (L.div_mem (u2 v hv) (L.pow_mem αL 2)) (L.div_mem (w2 v hv) (L.pow_mem βL 2))) (sum v hv)
    constructor
    · rw [show u v = α * ((u v / α + w v / β) + (u v / α - w v / β)) / 2 by field_simp; ring]
      exact L.div_mem (L.mul_mem αL (L.add_mem (sum v hv) d)) two
    · rw [show w v = β * ((u v / α + w v / β) - (u v / α - w v / β)) / 2 by field_simp; ring]
      exact L.div_mem (L.mul_mem βL (L.sub_mem (sum v hv) d)) two
  -- a ray without coordinates over `L`
  have ex : ∃ y ∈ S, u y ∉ L ∧ u y / α + w y / β = 0 := by
    by_contra k
    push Not at k
    have all : ∀ v ∈ S, u v ∈ L ∧ w v ∈ L := fun v hv => by
      by_cases n : u v / α + w v / β = 0
      · have uL : u v ∈ L := by by_contra c; exact k v hv c n
        refine ⟨uL, ?_⟩
        rw [show w v = -(β * (u v / α)) by have : w v = β * (w v / β) := by field_simp
                                           rw [this]; linear_combination β * n]
        exact L.neg_mem (L.mul_mem βL (L.div_mem uL αL))
      · exact good v hv n
    apply hE
    have pL : ∀ p ∈ S, ∀ q ∈ S, ⟪Y p, Y q⟫_ℝ ∈ L := fun p hp q hq => by
      rw [prod p hp q hq]
      exact L.add_mem (L.add_mem L.one_mem (L.div_mem (L.mul_mem (L.sub_mem (all p hp).1 L.one_mem) (L.sub_mem (all q hq).1 L.one_mem)) αL))
        (L.div_mem (L.mul_mem (L.sub_mem (all p hp).2 L.one_mem) (L.sub_mem (all q hq).2 L.one_mem)) βL)
    intro p hp q hq r hr
    have : t x p q r = ⟪Y p, Y q⟫_ℝ * ⟪Y q, Y r⟫_ℝ * ⟪Y r, Y p⟫_ℝ * (g x p s ^ 2 * g x q s ^ 2 * g x r s ^ 2) := by
      have := gn p hp; have := gn q hq; have := gn r hr
      rw [YY, YY, YY, t]; field_simp
    rw [this]
    exact L.mul_mem (L.mul_mem (L.mul_mem (pL p hp q hq) (pL q hq r hr)) (pL r hr p hp)) (L.mul_mem (L.mul_mem (g_mem hL hp hs) (g_mem hL hq hs)) (g_mem hL hr hs))
  obtain ⟨y, hy, uy, zy⟩ := ex
  have wy : w y = -(β / α * u y) := by
    have : w y = β * (w y / β) := by field_simp
    rw [this]; linear_combination β * zy
  -- the frame
  obtain ⟨U, hU⟩ : ∃ U : E, U = σ - α⁻¹ • A - β⁻¹ • B := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : E, P = A - B := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : E, N = (α⁻¹ + β⁻¹) • σ + α⁻¹ • A + β⁻¹ • B := ⟨_, rfl⟩
  have UY : ∀ v ∈ S, ⟪U, Y v⟫_ℝ = 1 - (u v - 1) / α - (w v - 1) / β := fun v hv => by
    rw [hU, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sY v hv, AY v hv, BY v hv]; ring
  have PY : ∀ v ∈ S, ⟪P, Y v⟫_ℝ = u v - w v := fun v hv => by rw [hP, inner_sub_left, AY v hv, BY v hv]; ring
  have NY : ∀ v ∈ S, ⟪N, Y v⟫_ℝ = u v / α + w v / β := fun v hv => by
    rw [hN, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, sY v hv, AY v hv, BY v hv]; ring
  have α0' := α0.ne'; have β0' := β0.ne'
  have UP : ⟪U, P⟫_ℝ = 0 := by
    rw [hU, hP]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, sA, sB, AA, BB, AB, BA]; field_simp; ring
  have UN : ⟪U, N⟫_ℝ = 0 := by
    rw [hU, hN]; simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ss, sA, sB, As, Bs, AA, BB, AB, BA]; field_simp; ring
  have PN : ⟪P, N⟫_ℝ = 0 := by
    rw [hP, hN]; simp only [inner_sub_left, inner_add_right, real_inner_smul_right, As, Bs, AA, BB, AB, BA]; field_simp; ring
  have ua : u a = 1 + α := by rw [hu, hα]; ring
  have wa : w a = 1 := by rw [hw, real_inner_comm]; exact hab
  have us : u s = 1 := by rw [hu, ← hσ]; exact as1
  have ws : w s = 1 := by rw [hw, ← hσ]; exact bs1
  have pos : 0 < 1 / α + 1 / β := by positivity
  have aU : ⟪U, Y a⟫_ℝ = 0 := by rw [UY a ha, ua, wa]; field_simp; ring
  have aP : ⟪P, Y a⟫_ℝ ≠ 0 := by rw [PY a ha, ua, wa]; linarith
  have sP : ⟪P, Y s⟫_ℝ = 0 := by rw [PY s hs, us, ws, sub_self]
  have sU : ⟪U, Y s⟫_ℝ ≠ 0 := by rw [UY s hs, us, ws]; norm_num
  have sN : ⟪N, Y s⟫_ℝ ≠ 0 := by rw [NY s hs, us, ws]; exact pos.ne'
  have yN : ⟪N, Y y⟫_ℝ = 0 := by rw [NY y hy, zy]
  have one : ∀ v ∈ S, ⟪U, Y v⟫_ℝ = 0 ∨ ⟪P, Y v⟫_ℝ = 0 ∨ ⟪N, Y v⟫_ℝ = 0 := fun v hv => by
    by_cases n : u v / α + w v / β = 0
    · right; right; rw [NY v hv, n]
    · obtain ⟨uL, wL⟩ := good v hv n
      have k := sq y hy v hv
      rw [prod y hy v hv, wy, show 1 + (u y - 1) * (u v - 1) / α + (-(β / α * u y) - 1) * (w v - 1) / β = (1 - (u v - 1) / α - (w v - 1) / β) + (u v - w v) / α * u y by
        field_simp; ring] at k
      rcases zero_or_zero (L.sub_mem (L.sub_mem L.one_mem (L.div_mem (L.sub_mem uL L.one_mem) αL)) (L.div_mem (L.sub_mem wL L.one_mem) βL)) (L.div_mem (L.sub_mem uL wL) αL) uy (u2 y hy) k with z | z
      · left; rw [UY v hv, z]
      · right; left; rw [PY v hv]; exact (div_eq_zero_iff.1 z).resolve_right α0'
  have U0 : U ≠ 0 := by rintro e; rw [e, inner_zero_left] at sU; exact sU rfl
  have P0 : P ≠ 0 := by rintro e; rw [e, inner_zero_left] at aP; exact aP rfl
  have N0 : N ≠ 0 := by rintro e; rw [e, inner_zero_left] at sN; exact sN rfl
  -- two coordinates cannot both vanish
  have ob : ∀ v ∈ S, ∀ z ∈ S, ⟪Y v, Y z⟫_ℝ ≠ 0 := fun v hv z hz => by rw [YY]; exact div_ne_zero (sel.g_ne hv hz) (mul_ne_zero (gn v hv) (gn z hz))
  have PZ := parseval U0 P0 N0 UP UN PN
  have nUP : ∀ v ∈ S, ⟪U, Y v⟫_ℝ = 0 → ⟪P, Y v⟫_ℝ ≠ 0 := fun v hv h1 h2 => ob v hv y hy (by
    rw [PZ, real_inner_comm U, real_inner_comm P, h1, h2, yN]; simp)
  have nUN : ∀ v ∈ S, ⟪U, Y v⟫_ℝ = 0 → ⟪N, Y v⟫_ℝ ≠ 0 := fun v hv h1 h2 => ob v hv s hs (by
    rw [PZ, real_inner_comm U, real_inner_comm N, h1, h2, sP]; simp)
  have nPN : ∀ v ∈ S, ⟪P, Y v⟫_ℝ = 0 → ⟪N, Y v⟫_ℝ ≠ 0 := fun v hv h1 h2 => ob v hv a ha (by
    rw [PZ, real_inner_comm P, real_inner_comm N, h1, h2, aU]; simp)
  refine ⟨_, orthonormal_of U0 P0 N0 UP UN PN, fun v hv => ?_⟩
  have z : ∀ {W : E}, W ≠ 0 → (⟪‖W‖⁻¹ • W, x v⟫_ℝ = 0 ↔ ⟪W, Y v⟫_ℝ = 0) := fun {W} hW => by
    have n1 := inv_ne_zero (norm_ne_zero_iff.2 hW); have n2 := inv_ne_zero (sel.norm hv); have n3 := inv_ne_zero (gn v hv)
    simp only [Y]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    simp only [mul_eq_zero, n1, n2, n3, false_or]
  have c0 : coord x ![‖U‖⁻¹ • U, ‖P‖⁻¹ • P, ‖N‖⁻¹ • N] v 0 = 0 ↔ ⟪U, Y v⟫_ℝ = 0 := z U0
  have c1 : coord x ![‖U‖⁻¹ • U, ‖P‖⁻¹ • P, ‖N‖⁻¹ • N] v 1 = 0 ↔ ⟪P, Y v⟫_ℝ = 0 := z P0
  have c2 : coord x ![‖U‖⁻¹ • U, ‖P‖⁻¹ • P, ‖N‖⁻¹ • N] v 2 = 0 ↔ ⟪N, Y v⟫_ℝ = 0 := z N0
  have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have a1 := nUP v hv; have a2 := nUN v hv; have a3 := nPN v hv
  rcases one v hv with h | h | h
  · refine ⟨0, c0.2 h, fun j hj => ?_⟩
    rcases three j with rfl | rfl | rfl
    exacts [absurd rfl hj, fun k => a1 h (c1.1 k), fun k => a2 h (c2.1 k)]
  · refine ⟨1, c1.2 h, fun j hj => ?_⟩
    rcases three j with rfl | rfl | rfl
    exacts [fun k => a1 (c0.1 k) h, absurd rfl hj, fun k => a3 h (c2.1 k)]
  · refine ⟨2, c2.2 h, fun j hj => ?_⟩
    rcases three j with rfl | rfl | rfl
    exacts [fun k => a2 (c0.1 k) h, fun k => a3 (c1.1 k) h, absurd rfl hj]

end SignField
