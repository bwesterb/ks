import RigidFifteen.PairChecks
import RigidFifteen.Cover
import RigidFifteen.Field
import RigidFifteen.Main

/-! # Two systems in one family: coincidences (049zzg) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {W : Type} {t : ℝ}

/-! ### The search is sound -/

theorem srch_sound {comp : Cand → Cand → Bool} {ok : List Cand → Bool} (c : ℕ → Cand) : ∀ (LL : List ℕ) (n k : ℕ) (Cd : ℕ → List Cand) (acc : List Cand) (sub : List ℕ), LL.length ≤ n → sub.Sublist LL → sub.length = k →
    (∀ l ∈ sub, c l ∈ Cd l) → sub.Pairwise (fun l l' => comp (c l) (c l') = true) → srch comp ok n k (LL.map Cd) acc = true → ok ((sub.map c).reverse ++ acc) = true := by
  intro LL
  induction LL with
  | nil =>
    intro n k Cd acc sub _ h1 h2 _ _ h5
    obtain rfl := List.sublist_nil.1 h1
    obtain rfl : k = 0 := h2.symm
    cases n <;> simpa [srch] using h5
  | cons a LL ih =>
    intro n k Cd acc sub hn h1 h2 h3 h4 h5
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hn : LL.length ≤ n := by simpa using hn
    cases k with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.1 h2
      simpa [srch] using h5
    | succ k =>
      rw [List.map_cons, srch, Bool.and_eq_true] at h5
      cases h1 with
      | cons _ h => exact ih n (k + 1) Cd acc sub hn h h2 h3 h4 h5.2
      | cons_cons _ h =>
        rename_i s
        have p := List.pairwise_cons.1 h4
        have e := List.all_eq_true.1 h5.1 (c a) (h3 a (by simp))
        rw [List.map_map] at e
        have := ih n k (fun l => (Cd l).filter (comp (c a))) (c a :: acc) s hn h (by simpa using h2) (fun l hl => List.mem_filter.2 ⟨h3 l (List.mem_cons_of_mem _ hl), p.1 l hl⟩) p.2 e
        simpa using this

/-! ### Systems and copies -/

/-- `n` rays with, for each right angle, a common normal among the first `N` vectors; a vector at right angles to three of the rays is on the line of a ray. -/
structure Sys (n N : ℕ) (P : ℕ → E) : Prop where
  ne : ∀ i < N, P i ≠ 0
  par : ∀ i < n, ∀ j < n, i ≠ j → ∀ r : ℝ, P j ≠ r • P i
  th : ∀ i < n, ∀ j < n, i ≠ j → ⟪P i, P j⟫_ℝ = 0 → ∃ m < N, ⟪P m, P i⟫_ℝ = 0 ∧ ⟪P m, P j⟫_ℝ = 0
  three : ∀ v : E, v ≠ 0 → ∀ i < n, ∀ j < n, ∀ k < n, i ≠ j → i ≠ k → j ≠ k → ⟪v, P i⟫_ℝ = 0 → ⟪v, P j⟫_ℝ = 0 → ⟪v, P k⟫_ℝ = 0 → ∃ m < n, ∃ r : ℝ, v = r • P m

/-- The rays `f 0, …, f (n-1)` of the family `y` are the set `S`, and they are the system turned by `U`. -/
structure At (y : W → E) (n : ℕ) (P : ℕ → E) (U : E ≃ₗᵢ[ℝ] E) (f : ℕ → W) (S : Finset W) : Prop where
  mem : ∀ i < n, f i ∈ S
  surj : ∀ w ∈ S, ∃ i < n, f i = w
  eq : ∀ i < n, ∃ r : ℝ, r ≠ 0 ∧ y (f i) = r • U (P i)

/-- The same line. -/
def Same (u v : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ u = r • v

theorem Same.symm {u v : E} (h : Same u v) : Same v u := by
  obtain ⟨r, r0, e⟩ := h; exact ⟨r⁻¹, inv_ne_zero r0, by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
theorem Same.trans {u v w : E} (h : Same u v) (h' : Same v w) : Same u w := by
  obtain ⟨r, r0, e⟩ := h; obtain ⟨s, s0, e'⟩ := h'; exact ⟨r * s, mul_ne_zero r0 s0, by rw [e, e', smul_smul]⟩
theorem Same.perp {u v w : E} (h : Same u v) : ⟪u, w⟫_ℝ = 0 ↔ ⟪v, w⟫_ℝ = 0 := by
  obtain ⟨r, r0, e⟩ := h; rw [e, real_inner_smul_left, mul_eq_zero, or_iff_right r0]
theorem Same.perp' {u v w : E} (h : Same u v) : ⟪w, u⟫_ℝ = 0 ↔ ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm, h.perp, real_inner_comm]
theorem Same.cos {u v u' v' : E} (h : Same u v) (h' : Same u' v') : cosSq u u' = cosSq v v' := by
  obtain ⟨r, r0, e⟩ := h; obtain ⟨s, s0, e'⟩ := h'
  have := cosSq_copy (LinearIsometryEquiv.refl ℝ E) r0 s0 v v'
  rw [e, e']; simpa using this
theorem cos_map (U : E ≃ₗᵢ[ℝ] E) (u v : E) : cosSq (U u) (U v) = cosSq u v := by simp only [cosSq_inner, U.inner_map_map]

theorem same_of_par {u v : E} (u0 : u ≠ 0) (h : ∃ r : ℝ, u = r • v) : Same u v := by
  obtain ⟨r, e⟩ := h; exact ⟨r, by rintro rfl; exact u0 (by rw [e, zero_smul]), e⟩

/-- Two vectors at right angles to two different lines are on one line. -/
theorem same_normal {a b u v : E} (a0 : a ≠ 0) (n : ∀ r : ℝ, b ≠ r • a) (u0 : u ≠ 0) (v0 : v ≠ 0) (h1 : ⟪u, a⟫_ℝ = 0) (h2 : ⟪u, b⟫_ℝ = 0) (h3 : ⟪v, a⟫_ℝ = 0) (h4 : ⟪v, b⟫_ℝ = 0) : Same u v :=
  (same_of_par u0 (parallel_cr (cr_ne a0 n) h1 h2)).trans (same_of_par v0 (parallel_cr (cr_ne a0 n) h3 h4)).symm

section
variable {y : W → E} {n N n' N' : ℕ} {P P' : ℕ → E} {U U' : E ≃ₗᵢ[ℝ] E} {f g : ℕ → W} {S S' : Finset W}

theorem At.same (A : At y n P U f S) {i : ℕ} (hi : i < n) : Same (y (f i)) (U (P i)) := A.eq i hi

theorem At.perp (A : At y n P U f S) {i j : ℕ} (hi : i < n) (hj : j < n) : ⟪y (f i), y (f j)⟫_ℝ = 0 ↔ ⟪P i, P j⟫_ℝ = 0 := by
  rw [(A.same hi).perp, (A.same hj).perp', U.inner_map_map]

theorem At.inj (A : At y n P U f S) (s : Sys n N P) {i j : ℕ} (hi : i < n) (hj : j < n) (h : f i = f j) : i = j := by
  by_contra k
  obtain ⟨r, r0, e⟩ := A.same hi
  obtain ⟨r', r0', e'⟩ := A.same hj
  rw [h, e'] at e
  refine s.par i hi j hj k (r'⁻¹ * r) (U.injective ?_)
  rw [map_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ r0', one_smul]

/-- An outside ray at right angles to three rays of a copy does not exist. -/
theorem At.two (A : At y n P U f S) (s : Sys n N P) (hy : RealRays y) {w : W} (hw : w ∉ S) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h1 : ⟪y w, y (f i)⟫_ℝ = 0) (h2 : ⟪y w, y (f j)⟫_ℝ = 0) (h3 : ⟪y w, y (f k)⟫_ℝ = 0) : False := by
  have tr : ∀ {l}, l < n → ⟪y w, y (f l)⟫_ℝ = 0 → ⟪U.symm (y w), P l⟫_ℝ = 0 := fun {l} hl h => by
    rw [← U.inner_map_map, U.apply_symm_apply]; exact (A.same hl).perp'.1 h
  obtain ⟨m, hm, r, e⟩ := s.three (U.symm (y w)) (fun e => hy.1 w (by rw [← U.apply_symm_apply (y w), e, map_zero])) i hi j hj k hk ij ik jk (tr hi h1) (tr hj h2) (tr hk h3)
  have : Same (y w) (y (f m)) := (same_of_par (hy.1 w) ⟨r, by rw [← U.apply_symm_apply (y w), e, map_smul]⟩).trans (A.same hm).symm
  obtain ⟨r, -, e⟩ := this
  exact hy.2 (f m) w (fun k => hw (k ▸ A.mem m hm)) r e

/-- **A base at `l` inside the two copies gives a coincidence**: a terminal of the first system at `l` with a ray of the second, or `l` with a terminal of the second. -/
theorem coincide (hy : RealRays y) (A : At y n P U f S) (A' : At y n' P' U' g S') (s : Sys n N P) (s' : Sys n' N' P') (d : Disjoint S S') {l : ℕ} (hl : l < n) {a b : W} (ha : a ∈ S ∨ a ∈ S') (hb : b ∈ S ∨ b ∈ S')
    (h1 : (orthGraph y).Adj (f l) a) (h2 : (orthGraph y).Adj (f l) b) (h3 : (orthGraph y).Adj a b)
    (free : ∀ i < n, ∀ j < n, l ≠ i → l ≠ j → i ≠ j → ⟪P l, P i⟫_ℝ = 0 → ⟪P l, P j⟫_ℝ = 0 → ⟪P i, P j⟫_ℝ ≠ 0) :
    (∃ j < n, l ≠ j ∧ ⟪P l, P j⟫_ℝ = 0 ∧ ∃ m < N, ⟪P m, P l⟫_ℝ = 0 ∧ ⟪P m, P j⟫_ℝ = 0 ∧ ∃ q < n', Same (U (P m)) (U' (P' q))) ∨ ∃ e, n' ≤ e ∧ e < N' ∧ Same (U (P l)) (U' (P' e)) := by
  have mix : ∀ a b : W, a ∈ S → b ∈ S' → (orthGraph y).Adj (f l) a → (orthGraph y).Adj (f l) b → (orthGraph y).Adj a b →
      ∃ j < n, l ≠ j ∧ ⟪P l, P j⟫_ℝ = 0 ∧ ∃ m < N, ⟪P m, P l⟫_ℝ = 0 ∧ ⟪P m, P j⟫_ℝ = 0 ∧ ∃ q < n', Same (U (P m)) (U' (P' q)) := fun a b ha hb h1 h2 h3 => by
    obtain ⟨j, hj, rfl⟩ := A.surj a ha
    obtain ⟨q, hq, rfl⟩ := A'.surj b hb
    have lj : l ≠ j := fun e => h1.1 (congrArg f e)
    have o := (A.perp hl hj).1 h1.2
    obtain ⟨m, hm, m1, m2⟩ := s.th l hl j hj lj o
    refine ⟨j, hj, lj, o, m, hm, m1, m2, q, hq, ?_⟩
    refine Same.trans (same_normal (hy.1 (f l)) (hy.2 _ _ h1.1) (fun e => s.ne m hm (U.injective (by rw [e, map_zero]))) (hy.1 (g q)) ?_ ?_ ?_ ?_) (A'.same hq)
    · rw [(A.same hl).perp', U.inner_map_map]; exact m1
    · rw [(A.same hj).perp', U.inner_map_map]; exact m2
    · rw [real_inner_comm]; exact h2.2
    · rw [real_inner_comm]; exact h3.2
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · obtain ⟨i, hi, rfl⟩ := A.surj a ha
    obtain ⟨j, hj, rfl⟩ := A.surj b hb
    exact absurd ((A.perp hi hj).1 h3.2) (free i hi j hj (fun e => h1.1 (congrArg f e)) (fun e => h2.1 (congrArg f e)) (fun e => h3.1 (congrArg f e)) ((A.perp hl hi).1 h1.2) ((A.perp hl hj).1 h2.2))
  · exact Or.inl (mix a b ha hb h1 h2 h3)
  · exact Or.inl (mix b a hb ha h2 h1 h3.symm)
  · right
    obtain ⟨p, hp, rfl⟩ := A'.surj a ha
    obtain ⟨q, hq, rfl⟩ := A'.surj b hb
    obtain ⟨m, hm, m1, m2⟩ := s'.th p hp q hq (fun e => h3.1 (congrArg g e)) ((A'.perp hp hq).1 h3.2)
    have k : Same (y (f l)) (U' (P' m)) := by
      refine same_normal (hy.1 (g p)) (hy.2 _ _ h3.1) (hy.1 _) (fun e => s'.ne m hm (U'.injective (by rw [e, map_zero]))) h1.2 h2.2 ?_ ?_
      · rw [(A'.same hp).perp', U'.inner_map_map]; exact m1
      · rw [(A'.same hq).perp', U'.inner_map_map]; exact m2
    refine ⟨m, ?_, hm, (A.same hl).symm.trans k⟩
    by_contra lt
    push Not at lt
    obtain ⟨r, -, e⟩ := k.trans (A'.same lt).symm
    exact hy.2 (g m) (f l) (fun e => Finset.disjoint_left.1 d (A.mem l hl) (e ▸ A'.mem m lt)) r e

/-- Coincidences keep squared cosines. -/
theorem Same.compat {i i' a a' : ℕ} (h : Same (U (P i)) (U' (P' i'))) (h' : Same (U (P a)) (U' (P' a'))) : cosSq (P i) (P a) = cosSq (P' i') (P' a') := by
  have := h.cos h'; rwa [cos_map, cos_map] at this

end

/-! ### The fifteen and the thirteen as systems -/

noncomputable def PB (t : ℝ) (i : ℕ) : E := vec t (ptB i)
noncomputable def PY (i : ℕ) : E := rv (ptY i)

theorem fin_all {n : ℕ} {p : ℕ → Prop} (h : ∀ i : Fin n, p i) : ∀ i < n, p i := fun i hi => h ⟨i, hi⟩

theorem vec_ne (h : IsRoot t) {p : Fin 3 → Z3} (hp : ∃ k, p k ≠ 0) : vec t p ≠ 0 := by
  have := (realRays_vec h (V := Unit) (z := fun _ => p) (fun _ => hp) (fun v w k => absurd rfl k)).1 ()
  exact this

theorem perpB (h : IsRoot t) {i j : ℕ} : ⟪PB t i, PB t j⟫_ℝ = 0 ↔ form (ptB i) (ptB j) = 0 := by rw [PB, PB, inner_vec h, ev_zero h]

theorem inner_rv' (z w : Fin 3 → ℤ) : ⟪rv z, rv w⟫_ℝ = (dotZ z w : ℝ) := inner_rv z w
theorem perpY {i j : ℕ} : ⟪PY i, PY j⟫_ℝ = 0 ↔ dotZ (ptY i) (ptY j) = 0 := by rw [PY, PY, inner_rv', Int.cast_eq_zero]

theorem PB_fifteen (i : Fin 15) : PB t i = fifteen t i := by rw [PB, ptB_table]; rfl
theorem PY_thirteen (i : Fin 13) : PY i = thirteen i := by rw [PY, ptY_poles]; rfl

theorem sort3 {p : ℕ → ℕ → ℕ → Prop} (h : ∀ i j k, i < j → j < k → p i j k) (s1 : ∀ i j k, p i j k → p j i k) (s2 : ∀ i j k, p i j k → p i k j) {i j k : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : p i j k := by
  rcases lt_or_gt_of_ne ij with a | a <;> rcases lt_or_gt_of_ne ik with b | b <;> rcases lt_or_gt_of_ne jk with c | c
  · exact h _ _ _ a c
  · exact s2 _ _ _ (h _ _ _ b c)
  · omega
  · exact s2 _ _ _ (s1 _ _ _ (h _ _ _ b a))
  · exact s1 _ _ _ (h _ _ _ a b)
  · omega
  · exact s1 _ _ _ (s2 _ _ _ (h _ _ _ c b))
  · exact s1 _ _ _ (s2 _ _ _ (s1 _ _ _ (h _ _ _ c a)))

theorem sysB (h : IsRoot t) : Sys 15 30 (PB t) where
  ne := fin_all fun i => vec_ne h (ptB_ne i)
  par i hi j hj hij r := by
    have := (rays15 h).2 ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.val_eq_of_eq e)) r
    rwa [← PB_fifteen, ← PB_fifteen] at this
  th i hi j hj hij o := by
    obtain ⟨m, m1, m2⟩ := thirdB ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.val_eq_of_eq e)) ((perpB h).1 o)
    exact ⟨m, m.2, (perpB h).2 m1, (perpB h).2 m2⟩
  three v v0 i hi j hj k hk ij ik jk h1 h2 h3 := by
    refine sort3 (p := fun i j k => i < 15 → j < 15 → k < 15 → ⟪v, PB t i⟫_ℝ = 0 → ⟪v, PB t j⟫_ℝ = 0 → ⟪v, PB t k⟫_ℝ = 0 → ∃ m < 15, ∃ r : ℝ, v = r • PB t m) ?_ ?_ ?_ ij ik jk hi hj hk h1 h2 h3
    · intro i j k ij jk hi hj hk h1 h2 h3
      obtain ⟨m, r, e⟩ := third_ray h v0 (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩) ij jk (by rw [← PB_fifteen]; exact h1) (by rw [← PB_fifteen]; exact h2) (by rw [← PB_fifteen]; exact h3)
      exact ⟨m, m.2, r, by rw [PB_fifteen]; exact e⟩
    · exact fun i j k H a b c d e f => H b a c e d f
    · exact fun i j k H a b c d e f => H a c b d f e

theorem inner_crI (p q r : Fin 3 → ℤ) : ⟪cr (rv p) (rv q), rv r⟫_ℝ = (detI p q r : ℝ) := by rw [cr_rv, inner_rv]; rfl

theorem sysY : Sys 13 25 PY where
  ne := fin_all fun i e => ptY_ne i (rv_eq_zero.1 e)
  par i hi j hj hij r := by
    have := rays13.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.val_eq_of_eq e)) r
    rwa [← PY_thirteen, ← PY_thirteen] at this
  th i hi j hj hij o := by
    obtain ⟨m, m1, m2⟩ := thirdY ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.val_eq_of_eq e)) (perpY.1 o)
    exact ⟨m, m.2, perpY.2 m1, perpY.2 m2⟩
  three v v0 i hi j hj k hk ij ik jk h1 h2 h3 := by
    refine sort3 (p := fun i j k => i < 13 → j < 13 → k < 13 → ⟪v, PY i⟫_ℝ = 0 → ⟪v, PY j⟫_ℝ = 0 → ⟪v, PY k⟫_ℝ = 0 → ∃ m < 13, ∃ r : ℝ, v = r • PY m) ?_ ?_ ?_ ij ik jk hi hj hk h1 h2 h3
    · intro i j k ij jk hi hj hk h1 h2 h3
      have n0 : PY i ≠ 0 := by have := rays13.1 ⟨i, hi⟩; rwa [← PY_thirteen] at this
      have np : ∀ r : ℝ, PY j ≠ r • PY i := fun r => by
        have := rays13.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ij.ne (Fin.val_eq_of_eq e)) r
        rwa [← PY_thirteen, ← PY_thirteen] at this
      have hc := cr_ne n0 np
      rcases detY ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ij jk with d | ⟨m, m1, m2⟩
      · refine absurd ?_ d
        obtain ⟨r, e⟩ := parallel_cr hc h1 h2
        have r0 : r ≠ 0 := by rintro rfl; exact v0 (by rw [e, zero_smul])
        rw [e, real_inner_smul_left] at h3
        have := (mul_eq_zero.1 h3).resolve_left r0
        rw [PY, PY, PY, inner_crI] at this
        exact_mod_cast this
      · have m0 : PY m ≠ 0 := by have := rays13.1 m; rwa [← PY_thirteen] at this
        obtain ⟨r, -, e⟩ := same_normal n0 np v0 m0 h1 h2 (perpY.2 m1) (perpY.2 m2)
        exact ⟨m, m.2, r, e⟩
    · exact fun i j k H a b c d e f => H b a c e d f
    · exact fun i j k H a b c d e f => H a c b d f e

/-! ### Squared cosines from the tables -/

theorem ev_sm (n : ℤ) (p : Z3) : ev t (smZ n p) = n * ev t p := by simp [ev, smZ]; ring

/-- The value with number `k`. -/
noncomputable def val (t : ℝ) (k : ℕ) : ℝ := ev t (valN k).1 / (valN k).2

theorem pos_of_ne {u : E} (h : u ≠ 0) : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.2 h

theorem cosB (h : IsRoot t) {i a : ℕ} (hi : i < 30) (ha : a < 30) : idB i a < 126 ∧ cosSq (PB t i) (PB t a) = val t (idB i a) := by
  obtain ⟨c1, c2⟩ := cosB_check ⟨i, hi⟩ ⟨a, ha⟩
  refine ⟨c1, ?_⟩
  have p : (0 : ℝ) < (valN (idB i a)).2 := by exact_mod_cast vals_pos ⟨_, c1⟩
  have q1 := pos_of_ne ((sysB h).ne i hi)
  have q2 := pos_of_ne ((sysB h).ne a ha)
  have e := congrArg (ev t) c2
  simp only [ev_sm, ev_mul h] at e
  rw [cosSq_inner, val, div_eq_div_iff (mul_pos q1 q2).ne' p.ne']
  simp only [PB, inner_vec h]
  push_cast at e; linarith

theorem cosY {i a : ℕ} (hi : i < 25) (ha : a < 25) : idY i a < 126 ∧ cosSq (PY i) (PY a) = val t (idY i a) := by
  obtain ⟨c1, c2, c3⟩ := cosY_check ⟨i, hi⟩ ⟨a, ha⟩
  refine ⟨c1, ?_⟩
  have p : (0 : ℝ) < (valN (idY i a)).2 := by exact_mod_cast vals_pos ⟨_, c1⟩
  have q1 := pos_of_ne (sysY.ne i hi)
  have q2 := pos_of_ne (sysY.ne a ha)
  have e : ((valN (idY i a)).2 : ℝ) * ((dotZ (ptY i) (ptY a) : ℝ) * dotZ (ptY i) (ptY a)) = (valN (idY i a)).1.1 * ((dotZ (ptY i) (ptY i) : ℝ) * dotZ (ptY a) (ptY a)) := by exact_mod_cast c3
  have v : ev t (valN (idY i a)).1 = (valN (idY i a)).1.1 := by have c2 : (valN (idY i a)).1.2 = 0 := c2; simp [ev, c2]
  rw [cosSq_inner, val, v, div_eq_div_iff (mul_pos q1 q2).ne' p.ne']
  simp only [PY, inner_rv']
  linarith

theorem val_inj (h : IsRoot t) {a b : ℕ} (ha : a < 126) (hb : b < 126) (e : val t a = val t b) : a = b := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 vals_ne a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at k
  refine k.resolve_right fun n => n ?_
  have p : (0 : ℝ) < (valN a).2 := by exact_mod_cast vals_pos ⟨a, ha⟩
  have q : (0 : ℝ) < (valN b).2 := by exact_mod_cast vals_pos ⟨b, hb⟩
  rw [val, val, div_eq_div_iff p.ne' q.ne'] at e
  rw [← sub_eq_zero, ← ev_zero h, ev_sub, ev_sm, ev_sm]
  push_cast; linarith

theorem compat_BB (h : IsRoot t) {i i' a a' : ℕ} (hi : i < 30) (hi' : i' < 30) (ha : a < 30) (ha' : a' < 30) (e : cosSq (PB t i) (PB t a) = cosSq (PB t i') (PB t a')) : idB i a = idB i' a' := by
  obtain ⟨b1, e1⟩ := cosB h hi ha
  obtain ⟨b2, e2⟩ := cosB h hi' ha'
  exact val_inj h b1 b2 (by rw [← e1, ← e2, e])

theorem compat_BY (h : IsRoot t) {i i' a a' : ℕ} (hi : i < 30) (hi' : i' < 25) (ha : a < 30) (ha' : a' < 25) (e : cosSq (PB t i) (PB t a) = cosSq (PY i') (PY a')) : idB i a = idY i' a' := by
  obtain ⟨b1, e1⟩ := cosB h hi ha
  obtain ⟨b2, e2⟩ := cosY (t := t) hi' ha'
  exact val_inj h b1 b2 (by rw [← e1, ← e2, e])

/-- Copies in the sense of `IsCopy` as systems. -/
theorem at_of_copy {n : ℕ} (n0 : 0 < n) {y : W → E} (hy : RealRays y) {S : Finset W} {z : Fin n → E} {P : ℕ → E} (hP : ∀ i : Fin n, P i = z i) (h : IsCopy (part y S) z) : ∃ U f, At y n P U f S := by
  obtain ⟨e, U, k⟩ := h
  refine ⟨U, fun i => if hi : i < n then (e ⟨i, hi⟩).1 else (e ⟨0, n0⟩).1, fun i hi => ?_, fun w hw => ?_, fun i hi => ?_⟩
  · simp only [hi, dite_true]; exact (e ⟨i, hi⟩).2
  · refine ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, ?_⟩
    simp
  · obtain ⟨r, hr⟩ := k ⟨i, hi⟩
    simp only [hi, dite_true]
    rw [← hP] at hr
    exact ⟨r, by rintro rfl; exact hy.1 (e ⟨i, hi⟩).1 (by have : y (e ⟨i, hi⟩).1 = _ := hr; rw [this, zero_smul]), hr⟩

end RigidFifteen
