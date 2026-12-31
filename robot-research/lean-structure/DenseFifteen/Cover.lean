import DenseFifteen.Tab18
import DenseFifteen.TabH0
import DenseFifteen.TabH1
import DenseFifteen.TabH2
import DenseFifteen.Three

/-!
# The covering test for the eleven bases

At the root `u` of `u³ = u + 1` the active rays are the seventeen of 046d and `e = N(c, d)`.  Three contact types of a base determine the base completely
(`heads`).  If one of the four bases has such a type, then its three rays are added to the eighteen and the other three bases are treated with 21 rays
(`head_sound`); if none has one, the four bases are treated with 18 rays (`main_sound`).
-/

open scoped InnerProductSpace
open TriangleRules

set_option maxRecDepth 100000

namespace DenseFifteen

open Classical FourLoose

/-- The eleven bases with whole numbers. -/
def elevens : List (ℕ × ℕ × ℕ) := tens ++ [(15, 16, 17)]

/-- The eighteen active rays, in the coordinates of the family for the root of `u³ = u + 1`; `X 17 = e`. -/
structure Act (X : ℕ → E) (u : ℝ) (L : E ≃ₗ[ℝ] V3) : Prop where
  rays18 : Rays 18 X
  adj : ∀ i < 17, ∀ j, Nat.testBit (am i) j = true → j < 17 ∧ ⟪X i, X j⟫_ℝ = 0
  h1 : 1 < u
  h2 : u ^ 2 < 1 + u
  form : ∀ p q, ⟪p, q⟫_ℝ = form u (L p) (L q)
  par : ∀ i < 17, Par (L (X i)) (rv u i)
  root : u ^ 3 - u - 1 = 0
  e15 : ⟪X 17, X 15⟫_ℝ = 0
  e16 : ⟪X 17, X 16⟫_ℝ = 0
  cd : ⟪X 15, X 16⟫_ℝ = 0

/-- The setting: the active rays and four more bases, all rays different. -/
structure Conf (X : ℕ → E) (y : Fin 4 → Fin 3 → E) (u : ℝ) (L : E ≃ₗ[ℝ] V3) : Prop extends Act X u L where
  off18 : ∀ a, Off 18 X (y a)
  ap : ∀ a b, a ≠ b → ∀ j k, ∀ r : ℝ, y b k ≠ r • y a j

/-- **A selection for the 15 bases.** -/
def Con15 (X : ℕ → E) (y : Fin 4 → Fin 3 → E) : Prop :=
  ∃ (s : List ℕ) (c : Fin 4 → Fin 3), (∀ i ∈ s, i < 18) ∧ (∀ b ∈ elevens, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪X i, X j⟫_ℝ ≠ 0) ∧ (∀ i ∈ s, ∀ a, ⟪X i, y a (c a)⟫_ℝ ≠ 0) ∧ ∀ a b, a ≠ b → ⟪y a (c a), y b (c b)⟫_ℝ ≠ 0

/-- The three heads. -/
def heads3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 10, 11, 2, 17), (2, 1, 4, 9, 14), (2, 0, 3, 12, 13)]

/-- Right angles besides those in the ten bases. -/
def exE : List (ℕ × ℕ) := [(15, 16), (15, 17), (16, 17)]
def exH (a b c d : ℕ) : List (ℕ × ℕ) := [(18, 19), (18, 20), (19, 20), (a, 18), (b, 18), (c, 19), (d, 19)] ++ exE

/-- Impossible rows: by the inner products, or by the types in `ban`. -/
def refX (P : ℕ) (ban : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (A B C : List ℕ) : Bool := refN P i A B C || ban.any fun b => hasB b (i :: A) B C

/-- The data are right, belong to the root, and none of the 21 rays is zero. -/
def okB (D : Dt) : Bool := dtB D && decide (D.A = rootP) && (List.range 21).all fun i => Nat.blt 2 (en D.P i i).natAbs

/-- One selection from `n` rays: it meets the eleven bases, no right angle, and it contains one of the rays of the list `must`, if there is one. -/
def selOk (n P : ℕ) (must : List ℕ) (l : List ℕ) : Bool :=
  l.all (fun i => Nat.blt i n && l.all fun j => Nat.beq i j || Nat.blt 2 (en P i j).natAbs) &&
  elevens.all (fun b => mem b.1 l || mem b.2.1 l || mem b.2.2 l) && (must.isEmpty || must.any fun i => mem i l)

lemma selOk_ev {n P : ℕ} {must l : List ℕ} (h : selOk n P must l = true) : (∀ i ∈ l, i < n) ∧ (∀ i ∈ l, ∀ j ∈ l, i ≠ j → 2 < (en P i j).natAbs) ∧
    (∀ b ∈ elevens, b.1 ∈ l ∨ b.2.1 ∈ l ∨ b.2.2 ∈ l) ∧ (must = [] ∨ ∃ i ∈ must, i ∈ l) := by
  simp only [selOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, mem_iff, beqT, Nat.blt_eq, List.any_eq_true, List.isEmpty_iff] at h
  exact ⟨fun i hi => (h.1.1 i hi).1, fun i hi j hj ij => ((h.1.1 i hi).2 j hj).resolve_left ij, fun b hb => or_assoc.1 (h.1.2 b hb), h.2⟩

variable {X : ℕ → E} {y : Fin 4 → Fin 3 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3} {D : Dt}

lemma sw {v w : E} (h : ⟪v, w⟫_ℝ = 0) : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

lemma co_of {v w a b : E} (v0 : v ≠ 0) (w0 : w ≠ 0) (a0 : a ≠ 0) (ab : ∀ r : ℝ, b ≠ r • a) (h1 : ⟪v, a⟫_ℝ = 0) (h2 : ⟪v, b⟫_ℝ = 0) (h3 : ⟪w, a⟫_ℝ = 0)
    (h4 : ⟪w, b⟫_ℝ = 0) : Co v w := by
  obtain ⟨r, hr⟩ := square a0 ab w0 v0 h3 h4 h1 h2
  exact ⟨r, fun e => v0 (by rw [hr, e, zero_smul]), hr⟩

/-- The rays of the data in space. -/
noncomputable def zs (L : E ≃ₗ[ℝ] V3) (D : Dt) (u : ℝ) (i : ℕ) : E := L.symm (zd D u i)

/-- **The rays of the data are the rays of the setting.** -/
theorem data (ok : okB D = true) (h : Act X u L) : (∀ i < 21, ∀ j < 21, Nr ⟪zs L D u i, zs L D u j⟫_ℝ (en D.P i j)) ∧ (∀ i < 21, zs L D u i ≠ 0) ∧
    ∀ i < 18, Co (zs L D u i) (X i) := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ap, eA⟩, dg⟩ := ok
  obtain ⟨u1, u2⟩ := near_root h.h1 h.h2 h.root
  have u2' : u ≤ 2 := by nlinarith [h.h1, h.h2]
  have LZ : ∀ i, L (zs L D u i) = zd D u i := fun i => L.apply_symm_apply _
  have nr : ∀ i < 21, ∀ j < 21, Nr ⟪zs L D u i, zs L D u j⟫_ℝ (en D.P i j) := fun i hi j hj => by
    rw [h.form, LZ, LZ]; exact approx ap (by linarith [h.h1]) u2' (by rw [eA]; exact u1) (by rw [eA]; exact u2) i hi j hj
  have Z0 : ∀ i < 21, zs L D u i ≠ 0 := fun i hi e => by
    have d := List.all_eq_true.1 dg i (List.mem_range.2 hi)
    exact (nr i hi i hi).ne (by simpa using d) (by rw [e, inner_zero_left])
  have old : ∀ i < 17, Co (zs L D u i) (X i) := fun i hi => by
    obtain ⟨c, c0, hc⟩ := h.par i hi
    have e : L (zs L D u i) = ((D.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i := by rw [LZ, zd]; simp only [hi, if_true]
    have n0 : (D.n.getD i 0 : ℝ) / 2 ^ 20 ≠ 0 := fun h => Z0 i (by omega) (L.injective (by rw [e, h, zero_smul, map_zero]))
    exact ⟨_ * c⁻¹, mul_ne_zero n0 (inv_ne_zero c0), L.injective (by rw [e, map_smul, hc, smul_smul, inv_mul_cancel_right₀ c0])⟩
  refine ⟨nr, Z0, fun i hi => ?_⟩
  by_cases i17 : i < 17
  · exact old i i17
  obtain rfl : i = 17 := by omega
  have z17 : zd D u 17 = ((D.k0 : ℝ) / 2 ^ 20) • nor u (zd D u 15) (zd D u 16) := by simp only [zd]; norm_num
  have o : ⟪zs L D u 17, zs L D u 15⟫_ℝ = 0 ∧ ⟪zs L D u 17, zs L D u 16⟫_ℝ = 0 := by
    rw [h.form, h.form, LZ, LZ, LZ, z17, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
  exact co_of (Z0 17 (by omega)) (h.rays18.ne 17 (by omega)) (Z0 15 (by omega)) ((old 15 (by omega)).np (old 16 (by omega)) (h.rays18.np 15 (by omega) 16 (by omega) (by omega))) o.1 o.2
    (((Co.refl _).orth (old 15 (by omega))).2 h.e15) (((Co.refl _).orth (old 16 (by omega))).2 h.e16)

/-- The sure right angles among the first 18 rays. -/
lemma sure_e (h : Act X u L) {Z : ℕ → E} (old : ∀ i < 18, Co (Z i) (X i)) {i k : ℕ} (hs : sure exE i k = true) : ⟪Z i, Z k⟫_ℝ = 0 := by
  have E1 : ∀ e ∈ exE, ⟪Z e.1, Z e.2⟫_ℝ = 0 := by
    intro e he
    simp only [exE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ((old 15 (by omega)).orth (old 16 (by omega))).2 h.cd
    · exact ((old 15 (by omega)).orth (old 17 (by omega))).2 (sw h.e15)
    · exact ((old 16 (by omega)).orth (old 17 (by omega))).2 (sw h.e16)
  simp only [sure, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, beqT] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨k17, o⟩ := h.adj i h1 k h2
    exact ((old i (by omega)).orth (old k (by omega))).2 o
  · exact E1 e he
  · exact sw (E1 e he)

lemma sure_app {e₁ e₂ : List (ℕ × ℕ)} {i k : ℕ} (h : sure (e₁ ++ e₂) i k = true) :
    (∃ e ∈ e₁, (e.1 = i ∧ e.2 = k) ∨ (e.1 = k ∧ e.2 = i)) ∨ sure e₂ i k = true := by
  simp only [sure, List.any_append, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beqT] at h ⊢
  rcases h with h | h | h
  exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]

/-- **One base of a type of the list.** -/
theorem head_sound {a b c d : ℕ} (ok : okB D = true) (eD : D.a = a ∧ D.b = b ∧ D.c = c) (lt : a < 17 ∧ b < 17 ∧ c < 17 ∧ d < 18 ∧ a ≠ b)
    {R : List RD} {hits : List ℕ} {sel : List (List ℕ)} {T : TT} {l : LT} (rows : rowsN 21 (sure (exH a b c d)) (refN D.P) R hits sel T l = true)
    (sok : sel.all (selOk 21 D.P [18, 19, 20]) = true) (leaf : ∀ k < 8, Ref T sel.length (block3 k) (0, 0, 0, 0)) (h : Conf X y u L) (a₀ : Fin 4)
    (has : Has X (y a₀) 2 a b c d) : Con15 X y := by
  obtain ⟨nr, Z0, old⟩ := data ok h.toAct
  obtain ⟨rfl, rfl, rfl⟩ := eD
  obtain ⟨a17, b17, c17, d18, ab⟩ := lt
  obtain ⟨p, q, r, ⟨pq, pr, qr⟩, ca, cb', hc⟩ := has
  obtain ⟨cc, cd⟩ : con X (y a₀) q D.c ∧ con X (y a₀) q d := by
    rcases hc with ⟨-, h1, h2⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h1, h2⟩
    · omega
    · omega
  have LZ : ∀ i, L (zs L D u i) = zd D u i := fun i => L.apply_symm_apply _
  generalize eZ : zs L D u = Z at *
  have Off0 := h.off18 a₀
  have z1 : zd D u 18 = ((D.k1 : ℝ) / 2 ^ 20) • nor u (zd D u D.a) (zd D u D.b) := by
    simp only [zd, a17, b17, if_true]; norm_num
  have N1 : Co (Z 18) (y a₀ p) := by
    have o : ⟪Z 18, Z D.a⟫_ℝ = 0 ∧ ⟪Z 18, Z D.b⟫_ℝ = 0 := by
      rw [h.form, h.form, LZ, LZ, LZ, z1, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
    exact co_of (Z0 18 (by omega)) (Off0.ne p) (Z0 D.a (by omega)) ((old _ (by omega)).np (old _ (by omega)) (h.rays18.np _ (by omega) _ (by omega) ab)) o.1 o.2
      (((Co.refl _).orth (old _ (by omega))).2 (sw ca)) (((Co.refl _).orth (old _ (by omega))).2 (sw cb'))
  have z2 : zd D u 19 = ((D.k2 : ℝ) / 2 ^ 20) • nor u (zd D u 18) (zd D u D.c) := by
    simp only [zd, a17, b17, c17, if_true]; norm_num
  have N2 : Co (Z 19) (y a₀ q) := by
    have o : ⟪Z 19, Z 18⟫_ℝ = 0 ∧ ⟪Z 19, Z D.c⟫_ℝ = 0 := by
      rw [h.form, h.form, LZ, LZ, LZ, z2, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
    exact co_of (Z0 19 (by omega)) (Off0.ne q) (Z0 D.c (by omega)) ((old _ (by omega)).np N1 (Off0.apart D.c (by omega) p)) o.2 o.1
      (((Co.refl _).orth (old _ (by omega))).2 (sw cc)) (((Co.refl _).orth N1).2 (Off0.orth q p pq.symm))
  have z3 : zd D u 20 = ((D.k3 : ℝ) / 2 ^ 20) • nor u (zd D u 18) (zd D u 19) := by simp only [zd]; norm_num
  have ynp : ∀ {j k : Fin 3}, j ≠ k → ∀ r : ℝ, y a₀ k ≠ r • y a₀ j := fun {j k} jk r e => by
    have := Off0.orth j k jk
    rw [e, inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Off0.ne k (by rw [e, h, zero_smul])
    · exact Off0.ne j (inner_self_eq_zero.1 h)
  have N3 : Co (Z 20) (y a₀ r) := by
    have o : ⟪Z 20, Z 18⟫_ℝ = 0 ∧ ⟪Z 20, Z 19⟫_ℝ = 0 := by
      rw [h.form, h.form, LZ, LZ, LZ, z3, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
    exact co_of (Z0 20 (by omega)) (Off0.ne r) (Z0 18 (by omega)) (N1.np N2 (ynp pq)) o.1 o.2
      (((Co.refl _).orth N1).2 (Off0.orth r p pr.symm)) (((Co.refl _).orth N2).2 (Off0.orth r q qr.symm))
  have cl : ∀ i < 21, (i < 18) ∨ ∃ j, Co (Z i) (y a₀ j) ∧ ((i = 18 ∧ j = p) ∨ (i = 19 ∧ j = q) ∨ (i = 20 ∧ j = r)) := fun i hi => by
    by_cases h : i < 18
    · exact Or.inl h
    · obtain rfl | rfl | rfl : i = 18 ∨ i = 19 ∨ i = 20 := by omega
      exacts [Or.inr ⟨p, N1, by simp⟩, Or.inr ⟨q, N2, by simp⟩, Or.inr ⟨r, N3, by simp⟩]
  have flip : ∀ {v w : E}, v ≠ 0 → (∀ r : ℝ, w ≠ r • v) → w ≠ 0 → ∀ r : ℝ, v ≠ r • w := fun v0 h w0 r e => by
    have r0 : r ≠ 0 := fun h => v0 (by rw [e, h, zero_smul])
    exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
  have RZ : Rays 21 Z := by
    refine ⟨Z0, fun i hi j hj ij => ?_⟩
    rcases cl i hi with h1 | ⟨m, h1, m1⟩ <;> rcases cl j hj with h2 | ⟨n, h2, n1⟩
    · exact (old i h1).np (old j h2) (h.rays18.np i h1 j h2 ij)
    · exact (old i h1).np h2 (Off0.apart i h1 n)
    · exact h1.np (old j h2) (flip (h.rays18.ne j h2) (Off0.apart j h2 m) (Off0.ne m))
    · refine h1.np h2 (ynp ?_)
      rintro rfl
      rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases n1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        first | exact ij rfl | exact pq h | exact pr h | exact qr h | exact pq h.symm | exact pr h.symm | exact qr h.symm
  have OZ : ∀ a, a ≠ a₀ → Off 21 Z (y a) := fun a ha => by
    refine ⟨(h.off18 a).ne, (h.off18 a).orth, fun i hi j => ?_⟩
    rcases cl i hi with h1 | ⟨m, h1, -⟩
    · exact (old i h1).np (Co.refl _) ((h.off18 a).apart i h1 j)
    · exact h1.np (Co.refl _) (h.ap a₀ a ha.symm m j)
  have S : ∀ i < 21, ∀ k < 21, sure (exH D.a D.b D.c d) i k = true → ⟪Z i, Z k⟫_ℝ = 0 := by
    intro i _ k _ hs
    rcases sure_app hs with ⟨e, he, hs⟩ | hs
    · have E1 : ⟪Z e.1, Z e.2⟫_ℝ = 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (N1.orth N2).2 (Off0.orth p q pq)
        · exact (N1.orth N3).2 (Off0.orth p r pr)
        · exact (N2.orth N3).2 (Off0.orth q r qr)
        · exact ((old _ (by omega)).orth N1).2 ca
        · exact ((old _ (by omega)).orth N1).2 cb'
        · exact ((old _ (by omega)).orth N2).2 cc
        · exact ((old _ d18).orth N2).2 cd
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact E1
      · exact sw E1
    · exact sure_e h.toAct old hs
  let τ : Fin 3 → Fin 4 := a₀.succAbove
  have τi : ∀ {i j}, i ≠ j → τ i ≠ τ j := fun h e => h (Fin.succAbove_right_injective e)
  have τ0 : ∀ i, τ i ≠ a₀ := fun i => Fin.succAbove_ne _ _
  have sok' := fun s hs => selOk_ev (List.all_eq_true.1 sok s hs)
  obtain ⟨s, hs, c, c1, c2⟩ := three_free (y := fun i => y (τ i)) RZ (fun i => OZ _ (τ0 i)) (fun i j ij => h.ap _ _ (τi ij)) rows S
    (fun i p q r pq pr qr k A B C hr hk hA hB hC => refN_sound nr (h.off18 _).ne (h.off18 _).orth p q r pq pr qr k A B C hr hk hA hB hC)
    (fun s hs => (sok' s hs).1) leaf
  obtain ⟨s1, s2, s3, s4⟩ := sok' s hs
  obtain ⟨i0, j0, hi0, hj0, i21⟩ : ∃ i0 j0, i0 ∈ s ∧ Co (Z i0) (y a₀ j0) ∧ 18 ≤ i0 := by
    rcases s4 with h | ⟨i, hi, hm⟩
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      exacts [⟨18, p, hm, N1, by omega⟩, ⟨19, q, hm, N2, by omega⟩, ⟨20, r, hm, N3, by omega⟩]
  have oZ : ∀ {m w}, m < 18 → ⟪X m, w⟫_ℝ = 0 → ⟪Z m, w⟫_ℝ = 0 := fun hm h => ((old _ hm).orth (Co.refl _)).2 h
  have c0 : ∀ i, ⟪y a₀ j0, y (τ i) (c i)⟫_ℝ ≠ 0 := fun i o => c1 i0 hi0 i ((hj0.orth (Co.refl _)).2 o)
  refine ⟨s.filter fun i => decide (i < 18), a₀.insertNth j0 c, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simpa using (List.mem_filter.1 hi).2
  · have t18 : ∀ b ∈ elevens, b.1 < 18 ∧ b.2.1 < 18 ∧ b.2.2 < 18 := by decide
    intro b hb
    obtain ⟨t1, t2, t3⟩ := t18 b hb
    rcases s3 b hb with h | h | h
    · exact Or.inl (List.mem_filter.2 ⟨h, by simpa using t1⟩)
    · exact Or.inr (Or.inl (List.mem_filter.2 ⟨h, by simpa using t2⟩))
    · exact Or.inr (Or.inr (List.mem_filter.2 ⟨h, by simpa using t3⟩))
  · intro i hi j hj ij o
    obtain ⟨hi, i18⟩ := List.mem_filter.1 hi; obtain ⟨hj, j18⟩ := List.mem_filter.1 hj
    have i18 : i < 18 := by simpa using i18
    have j18 : j < 18 := by simpa using j18
    exact (nr i (by omega) j (by omega)).ne (s2 i hi j hj ij) (((old i i18).orth (old j j18)).2 o)
  · intro m hm e o
    obtain ⟨hm, m18⟩ := List.mem_filter.1 hm
    have m18 : m < 18 := by simpa using m18
    rcases Fin.eq_self_or_eq_succAbove a₀ e with rfl | ⟨i, rfl⟩
    · rw [Fin.insertNth_apply_same] at o
      exact (nr m (by omega) i0 (s1 i0 hi0)).ne (s2 m hm i0 hi0 (by omega)) (((old m m18).orth hj0).2 o)
    · rw [Fin.insertNth_apply_succAbove] at o
      exact c1 m hm i (oZ m18 o)
  · intro e f ef
    rcases Fin.eq_self_or_eq_succAbove a₀ e with h0 | ⟨i, rfl⟩ <;> rcases Fin.eq_self_or_eq_succAbove a₀ f with h1 | ⟨j, rfl⟩
    · exact absurd (h0.trans h1.symm) ef
    · rw [h0, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; exact c0 j
    · rw [h1, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; exact fun o => c0 i (sw o)
    · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact c2 i j fun e => ef (by rw [e])

/-- **No base of a type of the list.** -/
theorem main_sound (ok : okB D = true) {R : List RD} {hits : List ℕ} {sel : List (List ℕ)} {T : TT} {l : LT}
    (rows : rowsN 18 (sure exE) (refX D.P heads3) R hits sel T l = true) (sok : sel.all (selOk 18 D.P []) = true) (trees : AllTrees T sel.length) (h : Conf X y u L)
    (hq : ∀ b ∈ heads3, ∀ m, ¬Has X (y m) b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) : Con15 X y := by
  obtain ⟨nr, Z0, old⟩ := data ok h.toAct
  generalize zs L D u = Z at *
  have RZ : Rays 18 Z := ⟨fun i hi => Z0 i (by omega), fun i hi j hj ij => (old i hi).np (old j hj) (h.rays18.np i hi j hj ij)⟩
  have OZ : ∀ a, Off 18 Z (y a) := fun a => ⟨(h.off18 a).ne, (h.off18 a).orth, fun i hi j => (old i hi).np (Co.refl _) ((h.off18 a).apart i hi j)⟩
  have sok' := fun s hs => selOk_ev (List.all_eq_true.1 sok s hs)
  obtain ⟨s, hs, c, c1, c2⟩ := four_free RZ OZ h.ap rows (fun i _ k _ hs => sure_e h.toAct old hs) (fun a p q r pq pr qr i A B C hr ci cA cB cC => by
      rcases Bool.or_eq_true _ _ ▸ hr with hr | hr
      · exact refN_sound (fun i hi j hj => nr i (by omega) j (by omega)) (h.off18 a).ne (h.off18 a).orth p q r pq pr qr i A B C hr ci cA cB cC
      · obtain ⟨b, hb, e⟩ := List.any_eq_true.1 hr
        have tr : ∀ {p : Fin 3} {i}, i < 18 ∧ con Z (y a) p i → con X (y a) p i := fun h => ((old _ h.1).orth (Co.refl _)).1 h.2
        have cA' : ∀ m ∈ i :: A, con X (y a) p m := fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact tr ci
          · exact tr (cA m hm)
        have cB' := fun m hm => tr (cB m hm)
        have cC' := fun m hm => tr (cC m hm)
        have go : ∀ {p q r : Fin 3} {A B D : List ℕ}, D3 p q r → (∀ a' ∈ A, con X (y a) p a') → (∀ a' ∈ B, con X (y a) q a') → (∀ a' ∈ D, con X (y a) r a') →
            has1 b A B D = true → False := by
          intro p q r A B D d hA hB hD e
          simp only [has1, Bool.and_eq_true, Bool.or_eq_true, mem_iff, beqT] at e
          refine hq b hb a ⟨p, q, r, d, hA _ e.1.1, hA _ e.1.2, ?_⟩
          rcases e.2 with e | e
          · exact Or.inl ⟨e.1.1, hB _ e.1.2, hB _ e.2⟩
          · exact Or.inr (Or.inl ⟨e.1.1, hB _ e.1.2, hD _ e.2⟩)
        simp only [hasB, Bool.or_eq_true] at e
        rcases e with ((((e | e) | e) | e) | e) | e
        · exact go ⟨pq, pr, qr⟩ cA' cB' cC' e
        · exact go ⟨pr, pq, qr.symm⟩ cA' cC' cB' e
        · exact go ⟨pq.symm, qr, pr⟩ cB' cA' cC' e
        · exact go ⟨qr, pq.symm, pr.symm⟩ cB' cC' cA' e
        · exact go ⟨pr.symm, qr.symm, pq⟩ cC' cA' cB' e
        · exact go ⟨qr.symm, pr.symm, pq.symm⟩ cC' cB' cA' e)
    (fun s hs => (sok' s hs).1) trees
  obtain ⟨s1, s2, s3, -⟩ := sok' s hs
  exact ⟨s, c, s1, s3, fun i hi j hj ij o => (nr i (by have := s1 i hi; omega) j (by have := s1 j hj; omega)).ne (s2 i hi j hj ij) (((old i (s1 i hi)).orth (old j (s1 j hj))).2 o),
    fun i hi a o => c1 i hi a (((old i (s1 i hi)).orth (Co.refl _)).2 o), c2⟩

end DenseFifteen
