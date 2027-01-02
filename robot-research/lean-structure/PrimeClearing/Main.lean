import PrimeClearing.Two

/-!
# The component tests at 3 and 5, and the consequence (math-model 110e, section 3)
-/

open PrimeRetraction Matrix

namespace PrimeClearing
variable {V : Type} {x : V → Q3} {L : V → ℤ}

/-- **At 3, in coordinates**: level zero at one vector of every `A` component and one of every `D, W` component suffices; a `D, W` component also passes when a `W` in it has two `C` neighbours at level zero. -/
theorem at_three [Fintype V] (F : Family15 x L) (hA : ∀ a, L a = 1 → ∃ t, Conn x L {1} t a ∧ AtV 3 (x t))
    (hD : ∀ d, L d = 3 ∨ L d = 6 → ∃ t, Conn x L {3, 6} t d ∧ (AtV 3 (x t) ∨ L t = 3 ∧ ∃ c c', c ≠ c' ∧ L c = 2 ∧ L c' = 2 ∧ dq (x t) (x c) = 0 ∧ dq (x t) (x c') = 0 ∧ AtV 3 (x c) ∧ AtV 3 (x c'))) :
    ∀ v, AtV 3 (x v) := by
  have one : ∀ v, L v = 1 → AtV 3 (x v) := fun v hv => by
    obtain ⟨t, h, z⟩ := hA v hv
    exact pass_conn three F (s := {1}) (fun d hd => ok3 d (Or.inl hd)) h z
  have dw : ∀ v, L v = 3 ∨ L v = 6 → AtV 3 (x v) := fun v hv => by
    obtain ⟨t, h, z⟩ := hD v hv
    refine pass_conn three F (s := {3, 6}) (fun d hd => ok3 d (Or.inr hd)) h (z.elim id ?_)
    rintro ⟨ht, c, c', ne, hc, hc', tc, tc', z, z'⟩
    exact two_C F ht hc hc' ne tc tc' z z'
  intro v
  rcases F.labels v with e | e | e | e | e
  · exact one v e
  · obtain ⟨u, uv, h⟩ := (mates F v).2.1 e
    exact pass three F uv (h.elim (one u) fun h => dw u (Or.inl h)) (ok3 _ (by omega))
  · exact dw v (Or.inl e)
  · obtain ⟨u, uv, h⟩ := (mates F v).1 e
    exact pass three F uv (one u h) (ok3 _ (by omega))
  · exact dw v (Or.inr e)

/-- **At 5, in coordinates**: level zero at one vector of every `B` component and one of every `C, W` component suffices, even for `A` components without contact with them. -/
theorem at_five [Fintype V] (F : Family15 x L) (hB : ∀ b, L b = 5 → ∃ t, Conn x L {5} t b ∧ AtV 5 (x t)) (hC : ∀ c, L c = 2 ∨ L c = 3 → ∃ t, Conn x L {2, 3} t c ∧ AtV 5 (x t)) :
    ∀ v, AtV 5 (x v) := by
  have b5 : ∀ v, L v = 5 → AtV 5 (x v) := fun v hv => by
    obtain ⟨t, h, z⟩ := hB v hv
    exact pass_conn five F (s := {5}) (fun d hd => ok5 d (Or.inr (Or.inr hd))) h z
  have cw : ∀ v, L v = 2 ∨ L v = 3 → AtV 5 (x v) := fun v hv => by
    obtain ⟨t, h, z⟩ := hC v hv
    exact pass_conn five F (s := {2, 3}) (fun d hd => ok5 d (by rcases hd with e | e; exacts [Or.inl e, Or.inr (Or.inl e)])) h z
  have rest : ∀ v, L v ≠ 1 → AtV 5 (x v) := fun v hv => by
    rcases F.labels v with e | e | e | e | e
    · exact absurd e hv
    · exact cw v (Or.inl e)
    · exact cw v (Or.inr e)
    · exact b5 v e
    · obtain ⟨u, uv, h⟩ := (mates F v).2.2.1 e
      exact pass five F uv (cw u (Or.inr h)) (ok5 _ (by omega))
  by_contra no
  push Not at no
  obtain ⟨w, hw⟩ := no
  haveI : Nonempty V := ⟨w⟩
  obtain ⟨v, top⟩ := Finite.exists_max fun u => lev 5 (x u)
  have nv : ¬AtV 5 (x v) := fun h => hw ((lev_zero five).1 (Nat.le_zero.1 ((top w).trans ((lev_zero five).2 h).le)))
  have v1 : L v = 1 := by_contra fun h => nv (rest v h)
  have all : ∀ u, dq (x v) (x u) = 0 → L u = 1 := fun u vu => by
    by_contra h
    have := nbr_A F vu v1
    exact nv (pass five F (u := u) (by rw [dq_comm]; exact vu) (rest u h) (ok5 _ (by omega)))
  obtain ⟨R, o, h⟩ := star_integral F v (ok3 _ (by omega)) (Or.inr top)
  exact no_unit_star F v v1 all o h

theorem conn_turn {q : ℕ} {R : Matrix (Fin 3) (Fin 3) ℚ} (t : Turn q R) {s : Set ℤ} {u v : V} (h : Conn x L s u v) : Conn (fun v => R *ᵥ x v) L s u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.tail ih ⟨by rw [dq_turn t.orth]; exact h.1, h.2⟩

/-- **The test at 3**: the row of dot products of one fixed `A`, at one vector of every `A` component and of every `D, W` component. -/
theorem test_three [Fintype V] (F : Family15 x L) (a : V) (ha : L a = 1) (hA : ∀ v, L v = 1 → ∃ t, Conn x L {1} t v ∧ At 3 (dq (x a) (x t)))
    (hD : ∀ v, L v = 3 ∨ L v = 6 → ∃ t, Conn x L {3, 6} t v ∧ At 3 (dq (x a) (x t))) : ∃ R, Turn 3 R ∧ ∀ v, AtV 3 (R *ᵥ x v) := by
  obtain ⟨R, t, h⟩ := clear_vector three (x a) (self_at three F a)
  have F' := F.turned (Or.inl rfl) t
  have row : ∀ u, At 3 (dq (x a) (x u)) → AtV 3 (R *ᵥ x u) := fun u hu => nonsplit_row three h (F'.len a) (by rw [ha]; exact ns31) (self_at three F' u) (by rw [dq_turn t.orth]; exact hu)
  refine ⟨R, t, at_three F' (fun v hv => ?_) fun v hv => ?_⟩
  · obtain ⟨u, c, k⟩ := hA v hv; exact ⟨u, conn_turn t c, row u k⟩
  · obtain ⟨u, c, k⟩ := hD v hv; exact ⟨u, conn_turn t c, Or.inl (row u k)⟩

/-- **The test at 5**: the row of one fixed `C` or `W`, at one vector of every `B` component and of every `C, W` component. -/
theorem test_five [Fintype V] (F : Family15 x L) (r : V) (hr : L r = 2 ∨ L r = 3) (hB : ∀ v, L v = 5 → ∃ t, Conn x L {5} t v ∧ At 5 (dq (x r) (x t)))
    (hC : ∀ v, L v = 2 ∨ L v = 3 → ∃ t, Conn x L {2, 3} t v ∧ At 5 (dq (x r) (x t))) : ∃ R, Turn 5 R ∧ ∀ v, AtV 5 (R *ᵥ x v) := by
  obtain ⟨R, t, h⟩ := clear_vector five (x r) (self_at five F r)
  have F' := F.turned (Or.inr rfl) t
  have ns : Nonsplit 5 (L r) := by rcases hr with e | e <;> rw [e]; exacts [ns52, ns53]
  have row : ∀ u, At 5 (dq (x r) (x u)) → AtV 5 (R *ᵥ x u) := fun u hu => nonsplit_row five h (F'.len r) ns (self_at five F' u) (by rw [dq_turn t.orth]; exact hu)
  refine ⟨R, t, at_five F' (fun v hv => ?_) fun v hv => ?_⟩
  · obtain ⟨u, c, k⟩ := hB v hv; exact ⟨u, conn_turn t c, row u k⟩
  · obtain ⟨u, c, k⟩ := hC v hv; exact ⟨u, conn_turn t c, row u k⟩

/-- The rays in `U` have a KS colouring: no two at a right angle are chosen, and every base inside `U` has a chosen ray. -/
def Col (x : V → Q3) (U : Set V) : Prop := ∃ f : V → Prop, (∀ u ∈ U, ∀ v ∈ U, dq (x u) (x v) = 0 → ¬(f u ∧ f v)) ∧
  ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, dq (x u) (x v) = 0 → dq (x u) (x w) = 0 → dq (x v) (x w) = 0 → f u ∨ f v ∨ f w

/-- Not colourable, but colourable without any one ray. -/
def Critical (x : V → Q3) : Prop := ¬Col x Set.univ ∧ ∀ v, Col x {v}ᶜ

set_option maxHeartbeats 1000000 in
/-- **Every `D, W` component has a `W` with two `C` neighbours**, in a critical family. -/
theorem component_has (F : Family15 x L) (K : Critical x) (d : V) (hd : L d = 3 ∨ L d = 6) :
    ∃ t, Conn x L {3, 6} t d ∧ L t = 3 ∧ ∃ c c', c ≠ c' ∧ L c = 2 ∧ L c' = 2 ∧ dq (x t) (x c) = 0 ∧ dq (x t) (x c') = 0 := by
  by_contra no
  obtain ⟨f, f1, f2⟩ := K.2 d
  let U : Set V := {v | Conn x L {3, 6} v d}
  have dU : d ∈ U := Relation.ReflTransGen.refl
  have mem : ∀ {u v}, v ∈ U → dq (x u) (x v) = 0 → (L u = 3 ∨ L u = 6) → (L v = 3 ∨ L v = 6) → u ∈ U := fun hv h a b => Relation.ReflTransGen.head ⟨h, a, b⟩ hv
  have lab : ∀ v ∈ U, L v = 3 ∨ L v = 6 := fun v hv => by
    rcases Relation.ReflTransGen.cases_head hv with e | ⟨w, h, -⟩
    · rw [e]; exact hd
    · exact h.2.1
  have out : ∀ v, v ∉ U → v ∈ ({d}ᶜ : Set V) := fun v hv e => hv (by rw [Set.mem_singleton_iff.1 e]; exact dU)
  -- a `W` of the component has one `C` neighbour only
  have sole : ∀ w ∈ U, L w = 3 → ∀ c c', L c = 2 → L c' = 2 → dq (x w) (x c) = 0 → dq (x w) (x c') = 0 → c = c' := fun w hw h3 c c' hc hc' h h' =>
    by_contra fun ne => no ⟨w, hw, h3, c, c', ne, hc, hc', h, h'⟩
  have C2 : ∀ {v}, L v = 2 → v ∉ U := fun h k => by rcases lab _ k with e | e <;> omega
  let g : V → Prop := fun v => (v ∈ U ∧ L v = 3 ∧ ∀ c, L c = 2 → dq (x v) (x c) = 0 → ¬f c) ∨ (v ∉ U ∧ f v)
  have g6 : ∀ {v}, L v = 6 → v ∈ U → ¬g v := fun h k => by
    rintro (⟨-, e, -⟩ | ⟨e, -⟩); exacts [by omega, e k]
  have half : ∀ u v, dq (x u) (x v) = 0 → u ∈ U → g u → g v → False := fun u v h hu gu gv => by
    rcases gu with ⟨-, u3, gu⟩ | ⟨e, -⟩
    · rcases nbr_W F h u3 with v2 | v6
      · rcases gv with ⟨e, -⟩ | ⟨-, e⟩
        exacts [C2 v2 e, gu v v2 h e]
      · exact g6 v6 (mem hu (by rw [dq_comm]; exact h) (Or.inr v6) (Or.inl u3)) gv
    · exact e hu
  -- a base with a `W` of the component
  have good : ∀ w ∈ U, L w = 3 → ∀ c, L c = 2 → dq (x w) (x c) = 0 → g w ∨ g c := fun w hw h3 c hc h => by
    by_cases fc : f c
    · exact Or.inr (Or.inr ⟨C2 hc, fc⟩)
    · exact Or.inl (Or.inl ⟨hw, h3, fun c' hc' h' => sole w hw h3 c c' hc hc' h h' ▸ fc⟩)
  refine K.1 ⟨g, fun u _ v _ h => ?_, fun u _ v _ w _ uv uw vw => ?_⟩
  · rintro ⟨gu, gv⟩
    by_cases hu : u ∈ U
    · exact half u v h hu gu gv
    by_cases hv : v ∈ U
    · exact half v u (by rw [dq_comm]; exact h) hv gv gu
    · exact f1 u (out u hu) v (out v hv) h ⟨(gu.resolve_left fun k => hu k.1).2, (gv.resolve_left fun k => hv k.1).2⟩
  · have vu := (dq_comm (x v) (x u)).trans uv
    have wu := (dq_comm (x w) (x u)).trans uw
    have wv := (dq_comm (x w) (x v)).trans vw
    by_cases hU : u ∈ U ∨ v ∈ U ∨ w ∈ U
    · have l := lab u; have l' := lab v; have l'' := lab w
      have n1 := nbr_A F uv; have n2 := nbr_A F uw; have n3 := nbr_A F vu; have n4 := nbr_A F vw; have n5 := nbr_A F wu; have n6 := nbr_A F wv
      rcases base_type F uv uw vw with e | e | e | e | e | e | e | e | e
      · exfalso; rcases hU with h | h | h
        exacts [by have := l h; omega, by have := l' h; have := n1 e.1; omega, by have := l'' h; have := n2 e.1; omega]
      · exfalso; rcases hU with h | h | h
        exacts [by have := l h; have := n3 e.1; omega, by have := l' h; omega, by have := l'' h; have := n4 e.1; omega]
      · exfalso; rcases hU with h | h | h
        exacts [by have := l h; have := n5 e.1; omega, by have := l' h; have := n6 e.1; omega, by have := l'' h; omega]
      · have hu : u ∈ U := by
          rcases hU with h | h | h
          exacts [h, absurd h (C2 e.2.1), mem h uw (Or.inl e.1) (Or.inr e.2.2)]
        rcases good u hu e.1 v e.2.1 uv with k | k
        exacts [Or.inl k, Or.inr (Or.inl k)]
      · have hu : u ∈ U := by
          rcases hU with h | h | h
          exacts [h, mem h uv (Or.inl e.1) (Or.inr e.2.1), absurd h (C2 e.2.2)]
        rcases good u hu e.1 w e.2.2 uw with k | k
        exacts [Or.inl k, Or.inr (Or.inr k)]
      · have hv : v ∈ U := by
          rcases hU with h | h | h
          exacts [absurd h (C2 e.1), h, mem h vw (Or.inl e.2.1) (Or.inr e.2.2)]
        rcases good v hv e.2.1 u e.1 vu with k | k
        exacts [Or.inr (Or.inl k), Or.inl k]
      · have hw : w ∈ U := by
          rcases hU with h | h | h
          exacts [absurd h (C2 e.1), mem h wv (Or.inl e.2.2) (Or.inr e.2.1), h]
        rcases good w hw e.2.2 u e.1 wu with k | k
        exacts [Or.inr (Or.inr k), Or.inl k]
      · have hv : v ∈ U := by
          rcases hU with h | h | h
          exacts [mem h vu (Or.inl e.2.1) (Or.inr e.1), h, absurd h (C2 e.2.2)]
        rcases good v hv e.2.1 w e.2.2 vw with k | k
        exacts [Or.inr (Or.inl k), Or.inr (Or.inr k)]
      · have hw : w ∈ U := by
          rcases hU with h | h | h
          exacts [mem h wu (Or.inl e.2.2) (Or.inr e.1), absurd h (C2 e.2.1), h]
        rcases good w hw e.2.2 v e.2.1 wv with k | k
        exacts [Or.inr (Or.inr k), Or.inr (Or.inl k)]
    · push Not at hU
      rcases f2 u (out u hU.1) v (out v hU.2.1) w (out w hU.2.2) uv uw vw with k | k | k
      exacts [Or.inl (Or.inr ⟨hU.1, k⟩), Or.inr (Or.inl (Or.inr ⟨hU.2.1, k⟩)), Or.inr (Or.inr (Or.inr ⟨hU.2.2, k⟩))]

/-- **A connected `A` graph that all `C` rays touch** clears the prime 3. -/
theorem connected_A [Fintype V] (F : Family15 x L) (K : Critical x) (a : V) (ha : L a = 1) (con : ∀ v, L v = 1 → Conn x L {1} a v) (touch : ∀ c, L c = 2 → ∃ v, L v = 1 ∧ dq (x v) (x c) = 0) :
    ∃ R, Turn 3 R ∧ ∀ v, AtV 3 (R *ᵥ x v) := by
  obtain ⟨R, t, h⟩ := clear_vector three (x a) (self_at three F a)
  have F' := F.turned (Or.inl rfl) t
  have one : ∀ v, L v = 1 → AtV 3 (R *ᵥ x v) := fun v hv => pass_conn three F' (s := {1}) (fun d hd => ok3 d (Or.inl hd)) (conn_turn t (con v hv)) h
  have two : ∀ c, L c = 2 → AtV 3 (R *ᵥ x c) := fun c hc => by
    obtain ⟨v, hv, vc⟩ := touch c hc
    exact pass three F' (u := v) (v := c) (by rw [dq_turn t.orth]; exact vc) (one v hv) (ok3 _ (by omega))
  refine ⟨R, t, at_three F' (fun v hv => ⟨a, conn_turn t (con v hv), h⟩) fun d hd => ?_⟩
  obtain ⟨w, wd, w3, c, c', ne, hc, hc', wc, wc'⟩ := component_has F K d hd
  exact ⟨w, conn_turn t wd, Or.inr ⟨w3, c, c', ne, hc, hc', by rw [dq_turn t.orth]; exact wc, by rw [dq_turn t.orth]; exact wc', two c hc, two c' hc'⟩⟩

/-- **110d, the single-prime theorem** (used as a hypothesis): at most thirty rays with the five squared lengths and coordinates integral at all primes but one have a colouring. -/
def SinglePrime : Prop := ∀ p : ℕ, p.Prime → ∀ (W : Type) [Fintype W] (y : W → Q3), (∀ v, dq (y v) (y v) = 1 ∨ dq (y v) (y v) = 2 ∨ dq (y v) (y v) = 3 ∨ dq (y v) (y v) = 5 ∨ dq (y v) (y v) = 6) →
  (∀ q : ℕ, q.Prime → q ≠ p → ∀ v, AtV q (y v)) → Fintype.card W ≤ 30 → Col y Set.univ

/-- At most one unavoidable prime: at least 31 rays (section 1). -/
theorem one_bad_prime (H : SinglePrime) {W : Type} [Fintype W] (y : W → Q3) (len : ∀ v, dq (y v) (y v) = 1 ∨ dq (y v) (y v) = 2 ∨ dq (y v) (y v) = 3 ∨ dq (y v) (y v) = 5 ∨ dq (y v) (y v) = 6)
    (p : ℕ) (hp : p.Prime) (one : bad y ⊆ {p}) (un : ¬Col y Set.univ) : 31 ≤ Fintype.card W := by
  by_contra k
  have n0 : ∀ v, y v ≠ 0 := fun v e => by have := len v; rw [e] at this; norm_num [dq] at this
  obtain ⟨R, o, h⟩ := (bad_subset_iff y n0 {p}).2 one
  have col := H p hp W (fun v => R *ᵥ y v) (fun v => by rw [dq_turn o]; exact len v) (fun q hq ne v => h q hq (by simpa using ne) v) (by omega)
  refine un ?_
  unfold Col at col ⊢; simpa only [dq_turn o] using col

/-- A factor `q ^ i` of the lengths adds to the denominator. -/
theorem den_up {q : ℕ} (hq : q.Prime) {s : ℚ} {j i : ℕ} {n : ℤ} (n0 : n ≠ 0) (hj : 1 ≤ j) (h : q ^ j ∣ s.den) (hn : (q : ℤ) ^ i ∣ n) : q ^ (j + i) ∣ (s / n).den := by
  have n0' : (n : ℚ) ≠ 0 := by exact_mod_cast n0
  have e : s.num * ((s / n).den : ℤ) = (s / n).num * n * s.den := by
    have a := Rat.mul_den_eq_num s
    have b := Rat.mul_den_eq_num (s / n)
    have : (s.num : ℚ) * (s / n).den = (s / n).num * n * s.den := by rw [← a, ← b]; field_simp
    exact_mod_cast this
  have ns : ¬(q : ℤ) ∣ s.num := fun k => by
    have := Nat.dvd_gcd (Int.natCast_dvd.1 k) ((dvd_pow_self q (by omega)).trans h)
    rw [s.reduced.gcd_eq_one] at this; exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have d : (q : ℤ) ^ (j + i) ∣ s.num * ((s / n).den : ℤ) := by
    rw [e, show (s / n).num * n * (s.den : ℤ) = (s / n).num * (s.den * n) by ring, pow_add]
    exact (mul_dvd_mul (by exact_mod_cast h) hn).mul_left _
  have := (((Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd.2 ns).pow_left).dvd_of_dvd_mul_left d
  exact_mod_cast this

/-- The squared cosine of two rays. -/
noncomputable def cos2 (x y : Q3) : ℚ := dq x y ^ 2 / (dq x x * dq y y)

theorem uncol_turn (F : Family15 x L) [Fintype V] (un : ¬Col x Set.univ) (card : Fintype.card V ≤ 30) (H : SinglePrime) {p r : ℕ} (hp : p.Prime) (pr : p = 3 ∧ r = 5 ∨ p = 5 ∧ r = 3) {R : Matrix (Fin 3) (Fin 3) ℚ} (t : Turn p R)
    (h : ∀ v, AtV p (R *ᵥ x v)) : False := by
  have F' := F.turned (by omega) t
  have hr : r.Prime := by rcases pr with e | e <;> rw [e.2]; exacts [five, three]
  have col := H r hr V (fun v => R *ᵥ x v) (fun v => by rw [F'.len]; exact_mod_cast F.labels v) (fun q hq ne v => by
    by_cases e : q = p
    · rw [e]; exact h v
    · exact F'.away q hq (by omega) (by omega) v) card
  refine un ?_
  unfold Col at col ⊢; simpa only [dq_turn t.orth] using col

/-- **The consequence at 3**: in an uncolourable family of at most thirty rays, for every choice `T` of tested rays and every fixed `A`, some tested squared cosine has a denominator divisible by 9, by 27 for a `D` or `W`. -/
theorem denominator_three [Fintype V] (H : SinglePrime) (F : Family15 x L) (un : ¬Col x Set.univ) (card : Fintype.card V ≤ 30) (T : Set V) (hA : ∀ v, L v = 1 → ∃ t ∈ T, Conn x L {1} t v)
    (hD : ∀ v, L v = 3 ∨ L v = 6 → ∃ t ∈ T, Conn x L {3, 6} t v) (a : V) (ha : L a = 1) :
    ∃ t ∈ T, (L t = 1 ∧ 9 ∣ (cos2 (x a) (x t)).den) ∨ ((L t = 3 ∨ L t = 6) ∧ 27 ∣ (cos2 (x a) (x t)).den) := by
  by_contra no
  have start : ∀ {s : Set ℤ} {t v}, Conn x L s t v → L v ∈ s → L t ∈ s := fun h hv => by
    rcases Relation.ReflTransGen.cases_head h with e | ⟨w, h, -⟩
    exacts [e ▸ hv, h.2.1]
  have c : ∀ t, cos2 (x a) (x t) = dq (x a) (x t) ^ 2 / (L t : ℤ) := fun t => by rw [cos2, F.len, F.len, ha]; simp
  have pos : ∀ t, L t ≠ 0 := fun t => by have := F.labels t; omega
  obtain ⟨R, t, h⟩ := test_three F a ha (fun v hv => by
    obtain ⟨t, tT, k⟩ := hA v hv
    refine ⟨t, k, by_contra fun n => no ⟨t, tT, Or.inl ⟨start k hv, ?_⟩⟩⟩
    rw [c]; exact den_up three (j := 2) (i := 0) (pos t) (by norm_num) (deficit _ n) (by simp)) (fun v hv => by
    obtain ⟨t, tT, k⟩ := hD v hv
    have lt : L t = 3 ∨ L t = 6 := start k hv
    refine ⟨t, k, by_contra fun n => no ⟨t, tT, Or.inr ⟨lt, ?_⟩⟩⟩
    rw [c]; exact den_up three (j := 2) (i := 1) (pos t) (by norm_num) (deficit _ n) (by rcases lt with e | e <;> rw [e] <;> decide))
  exact uncol_turn F un card H three (Or.inl ⟨rfl, rfl⟩) t h

/-- **The consequence at 5**: for every fixed `C` or `W`, some tested squared cosine has a denominator divisible by 25, by 125 for a `B`. -/
theorem denominator_five [Fintype V] (H : SinglePrime) (F : Family15 x L) (un : ¬Col x Set.univ) (card : Fintype.card V ≤ 30) (T : Set V) (hB : ∀ v, L v = 5 → ∃ t ∈ T, Conn x L {5} t v)
    (hC : ∀ v, L v = 2 ∨ L v = 3 → ∃ t ∈ T, Conn x L {2, 3} t v) (r : V) (hr : L r = 2 ∨ L r = 3) :
    ∃ t ∈ T, ((L t = 2 ∨ L t = 3) ∧ 25 ∣ (cos2 (x r) (x t)).den) ∨ (L t = 5 ∧ 125 ∣ (cos2 (x r) (x t)).den) := by
  by_contra no
  have start : ∀ {s : Set ℤ} {t v}, Conn x L s t v → L v ∈ s → L t ∈ s := fun h hv => by
    rcases Relation.ReflTransGen.cases_head h with e | ⟨w, h, -⟩
    exacts [e ▸ hv, h.2.1]
  have c : ∀ t, cos2 (x r) (x t) = dq (x r) (x t) ^ 2 / (L r * L t : ℤ) := fun t => by rw [cos2, F.len, F.len]; push_cast; rfl
  have pos : ∀ t, L r * L t ≠ 0 := fun t => mul_ne_zero (by omega) (by have := F.labels t; omega)
  obtain ⟨R, t, h⟩ := test_five F r hr (fun v hv => by
    obtain ⟨t, tT, k⟩ := hB v hv
    have lt : L t = 5 := start k hv
    refine ⟨t, k, by_contra fun n => no ⟨t, tT, Or.inr ⟨lt, ?_⟩⟩⟩
    rw [c]; exact den_up five (j := 2) (i := 1) (pos t) (by norm_num) (deficit _ n) (by rw [lt]; exact ⟨L r, by push_cast; ring⟩)) (fun v hv => by
    obtain ⟨t, tT, k⟩ := hC v hv
    refine ⟨t, k, by_contra fun n => no ⟨t, tT, Or.inl ⟨start k hv, ?_⟩⟩⟩
    rw [c]; exact den_up five (j := 2) (i := 0) (pos t) (by norm_num) (deficit _ n) (by simp))
  exact uncol_turn F un card H five (Or.inr ⟨rfl, rfl⟩) t h
end PrimeClearing
