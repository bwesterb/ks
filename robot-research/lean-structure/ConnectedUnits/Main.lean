import ConnectedUnits.Local
import PrimeClearing.Main

/-!
# One connected set of `A` rays (081i): at least 31 rays, given the single-prime theorem
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable

namespace ConnectedUnits

variable {V : Type} {x : V → E}

/-! ### Criticality -/

/-- No labelling of all rays. -/
theorem no_labelling (hx : RayCritical x) (f : V → Prop) (h1 : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → ¬(f u ∧ f v)) (h2 : ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → f u ∨ f v ∨ f w) : False := by
  obtain ⟨u, v, w, -, -, -, uv, uw, vw, n⟩ := hx.1.uncolourable {v | f v} (fun v hv w hw _ h => h1 v w h ⟨hv, hw⟩)
  rcases h2 u v w uv uw vw with h | h | h
  exacts [n.1 h, n.2.1 h, n.2.2 h]

/-- A labelling of all rays but one. -/
theorem labelling_without (hx : RayCritical x) (o : V) : ∃ f : V → Prop, (∀ u v, u ≠ o → v ≠ o → ⟪x u, x v⟫_ℝ = 0 → ¬(f u ∧ f v)) ∧
    ∀ u v w, u ≠ o → v ≠ o → w ≠ o → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → f u ∨ f v ∨ f w := by
  by_contra no
  have nz := hx.1.isRays.ne_zero
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h e => nz v (by rw [e] at h; exact inner_self_eq_zero.1 h)
  refine hx.2 o ⟨fun w => nz w.1, fun v w vw r => hx.1.isRays.not_parallel v.1 w.1 (fun e => vw (Subtype.ext e)) r, fun c hc => ?_⟩
  by_contra k
  refine no ⟨fun u => ∃ h : u ≠ o, (⟨u, h⟩ : {w // w ≠ o}) ∈ c, fun u v hu hv h => ?_, fun u v w hu hv hw uv uw vw => ?_⟩
  · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩
    exact hc _ a _ b (fun e => ne h (congrArg Subtype.val e)) h
  · by_contra n; push Not at n
    exact k ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, fun e => ne uv (congrArg Subtype.val e), fun e => ne uw (congrArg Subtype.val e), fun e => ne vw (congrArg Subtype.val e), uv, uw, vw, n.1 hu, n.2.1 hv, n.2.2 hw⟩

/-- **A critical system is connected** by right angles. -/
theorem all_linked (hx : RayCritical x) (u v : V) : Link x (fun _ => True) u v := by
  classical
  by_contra n
  obtain ⟨f, f1, f2⟩ := labelling_without hx v
  obtain ⟨g, g1, g2⟩ := labelling_without hx u
  let C : V → Prop := fun w => Link x (fun _ => True) u w
  have cu : C u := Relation.ReflTransGen.refl
  have sym : ∀ {a b}, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have st : ∀ {a b}, ⟪x a, x b⟫_ℝ = 0 → (C a ↔ C b) := fun h => ⟨fun k => k.tail ⟨h, trivial, trivial⟩, fun k => k.tail ⟨sym h, trivial, trivial⟩⟩
  have inn : ∀ {a}, C a → a ≠ v := fun h e => n (e ▸ h)
  have out : ∀ {a}, ¬C a → a ≠ u := fun h e => h (e ▸ cu)
  refine no_labelling hx (fun w => if C w then f w else g w) (fun a b h => ?_) fun a b c ab ac bc => ?_
  · by_cases k : C a
    · simp only [k, (st h).1 k, if_true]; exact f1 a b (inn k) (inn ((st h).1 k)) h
    · have k' : ¬C b := fun m => k ((st h).2 m)
      simp only [k, k', if_false]; exact g1 a b (out k) (out k') h
  · by_cases k : C a
    · simp only [k, (st ab).1 k, (st ac).1 k, if_true]; exact f2 a b c (inn k) (inn ((st ab).1 k)) (inn ((st ac).1 k)) ab ac bc
    · have k' : ¬C b := fun m => k ((st ab).2 m)
      have k'' : ¬C c := fun m => k ((st ac).2 m)
      simp only [k, k', k'', if_false]; exact g2 a b c (out k) (out k') (out k'') ab ac bc

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y)
include R

/-- The bases with a `D` ray have the labels `D, W, C`. -/
theorem Rep.base_D {u v w : V} (uv : ⟪x u, x v⟫_ℝ = 0) (uw : ⟪x u, x w⟫_ℝ = 0) (vw : ⟪x v, x w⟫_ℝ = 0) (lu : L u = .D) : (L v = .W ∧ L w = .C) ∨ (L v = .C ∧ L w = .W) := by
  have t1 := (R.types u v uv).2.1 lu
  have t2 := (R.types u w uw).2.1 lu
  have t3 := R.types v w vw
  have sq := base_square (y u) (y v) (y w) ((R.orth _ _).2 uv) ((R.orth _ _).2 uw) ((R.orth _ _).2 vw)
  rw [R.len, R.len, R.len, lu] at sq
  have n6 : ¬IsSquare ((6 : ℕ) : ℚ) := by 
    rw [Rat.isSquare_natCast_iff]; rintro ⟨m, hm⟩
    have : m < 3 := by nlinarith
    interval_cases m <;> omega
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast R.sqa.ne_zero
  obtain ⟨D, sq⟩ : ∃ D : ℚ, D ^ 2 = _ := ⟨_, sq⟩
  rcases t1 with h | h | h <;> rcases t2 with h' | h' | h' <;> rw [h, h'] at sq t3 <;> rw [h, h']
  · exact (n6 ⟨D / a, by rw [div_mul_div_comm, eq_div_iff (mul_ne_zero a0 a0), ← _root_.sq D, sq]; simp only [val]; push_cast; ring⟩).elim
  · exact absurd rfl (t3.2.2.2.1 rfl)
  · exact absurd (t3.2.2.1) (by have := (R.types w v (R.symm' vw)).2.2.1 h'; rw [h] at this; simp at this)
  · exact absurd rfl (t3.2.2.2.2 rfl)
  · exact (n6 ⟨D / 2, by rw [div_mul_div_comm, eq_div_iff (by norm_num), ← _root_.sq D, sq]; simp only [val]; push_cast; ring⟩).elim
  · exact Or.inr ⟨rfl, rfl⟩
  · have := t3.2.2.1 rfl; simp at this
  · exact Or.inl ⟨rfl, rfl⟩
  · have := t3.2.2.1 rfl; simp at this

/-- The bases with a `W` ray. -/
theorem Rep.base_W {u v w : V} (uv : ⟪x u, x v⟫_ℝ = 0) (uw : ⟪x u, x w⟫_ℝ = 0) (vw : ⟪x v, x w⟫_ℝ = 0) (lu : L u = .W) : (L v = .C ∧ L w = .D) ∨ (L v = .D ∧ L w = .C) := by
  rcases (R.types u v uv).2.2.1 lu with h | h
  · rcases (R.types u w uw).2.2.1 lu with h' | h'
    · exact absurd h' (R.wcc u v w uv uw vw lu h)
    · exact Or.inl ⟨h, h'⟩
  · rcases R.base_D (R.symm' uv) vw uw h with k | k
    · exact Or.inr ⟨h, k.2⟩
    · rw [lu] at k; cases k.1

/-- **Every component of `D` and `W` has a `W` with two `C` neighbours**, whatever `a` is. -/
theorem Rep.component {d : V} (hd : L d = .D ∨ L d = .W) : ∃ w, Link x (fun v => L v = .D ∨ L v = .W) w d ∧ L w = .W ∧ ∃ c c', c ≠ c' ∧ L c = .C ∧ L c' = .C ∧ ⟪x w, x c⟫_ℝ = 0 ∧ ⟪x w, x c'⟫_ℝ = 0 := by
  by_contra no
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  obtain ⟨f, f1, f2⟩ := labelling_without R.crit d
  let U : V → Prop := fun v => Link x (fun v => L v = .D ∨ L v = .W) v d
  have dU : U d := Relation.ReflTransGen.refl
  have mem : ∀ {u v}, U v → ⟪x u, x v⟫_ℝ = 0 → (L u = .D ∨ L u = .W) → (L v = .D ∨ L v = .W) → U u := fun hv h a b => Relation.ReflTransGen.head ⟨h, a, b⟩ hv
  have lab : ∀ v, U v → L v = .D ∨ L v = .W := fun v hv => by
    rcases Relation.ReflTransGen.cases_head hv with e | ⟨w, h, -⟩
    · rw [e]; exact hd
    · exact h.2.1
  have out : ∀ {v}, ¬U v → v ≠ d := fun hv e => hv (e ▸ dU)
  have C2 : ∀ {v}, L v = .C → ¬U v := fun h k => by rcases lab _ k with e | e <;> rw [h] at e <;> cases e
  let g : V → Prop := fun v => (U v ∧ L v = .W ∧ ∀ c, L c = .C → ⟪x v, x c⟫_ℝ = 0 → ¬f c) ∨ (¬U v ∧ f v)
  have g6 : ∀ {v}, L v = .D → U v → ¬g v := fun h k => by
    rintro (⟨-, e, -⟩ | ⟨e, -⟩); exacts [(by rw [h] at e; cases e), e k]
  have half : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → U u → g u → g v → False := fun u v h hu gu gv => by
    rcases gu with ⟨-, u3, gu⟩ | ⟨e, -⟩
    · rcases (R.types u v h).2.2.1 u3 with v2 | v6
      · rcases gv with ⟨e, -⟩ | ⟨-, e⟩
        exacts [C2 v2 e, gu v v2 h e]
      · exact g6 v6 (mem hu (sym h) (Or.inl v6) (Or.inr u3)) gv
    · exact e hu
  have good : ∀ w, U w → L w = .W → ∀ c, L c = .C → ⟪x w, x c⟫_ℝ = 0 → g w ∨ g c := fun w hw h3 c hc h => by
    by_cases fc : f c
    · exact Or.inr (Or.inr ⟨C2 hc, fc⟩)
    · exact Or.inl (Or.inl ⟨hw, h3, fun c' hc' h' => by
        have : c = c' := by_contra fun ne => no ⟨w, hw, h3, c, c', ne, hc, hc', h, h'⟩
        exact this ▸ fc⟩)
  have base : ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → U u → g u ∨ g v ∨ g w := fun u v w uv uw vw hu => by
    rcases lab u hu with lu | lu
    · rcases R.base_D uv uw vw lu with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inr (good v (mem hu (sym uv) (Or.inr h) (Or.inl lu)) h w h' vw)
      · exact Or.inr (good w (mem hu (sym uw) (Or.inr h') (Or.inl lu)) h' v h (sym vw)).symm
    · rcases R.base_W uv uw vw lu with ⟨h, -⟩ | ⟨-, h⟩
      · rcases good u hu lu v h uv with k | k; exacts [Or.inl k, Or.inr (Or.inl k)]
      · rcases good u hu lu w h uw with k | k; exacts [Or.inl k, Or.inr (Or.inr k)]
  refine no_labelling R.crit g (fun u v h => ?_) fun u v w uv uw vw => ?_
  · rintro ⟨gu, gv⟩
    by_cases hu : U u
    · exact half u v h hu gu gv
    by_cases hv : U v
    · exact half v u (sym h) hv gv gu
    · exact f1 u v (out hu) (out hv) h ⟨(gu.resolve_left fun k => hu k.1).2, (gv.resolve_left fun k => hv k.1).2⟩
  · by_cases hu : U u
    · exact base u v w uv uw vw hu
    by_cases hv : U v
    · rcases base v u w (sym uv) vw uw hv with k | k | k; exacts [Or.inr (Or.inl k), Or.inl k, Or.inr (Or.inr k)]
    by_cases hw : U w
    · rcases base w u v (sym uw) (sym vw) uv hw with k | k | k; exacts [Or.inr (Or.inr k), Or.inl k, Or.inr (Or.inl k)]
    rcases f2 u v w (out hu) (out hv) (out hw) uv uw vw with k | k | k
    exacts [Or.inl (Or.inr ⟨hu, k⟩), Or.inr (Or.inl (Or.inr ⟨hv, k⟩)), Or.inr (Or.inr (Or.inr ⟨hw, k⟩))]

/-- **The local conclusion** (section 1): `a = 5`, and all dot products of the representatives have denominators with the primes 3 and 5 only. -/
theorem local_dots (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) {a1 a2 c1 c2 w a3 b b' d : V} (C : Config x L a1 a2 c1 c2 w a3 b b' d) :
    a = 5 ∧ ∀ p : ℕ, p.Prime → p ≠ 3 → p ≠ 5 → ∀ u v, At p (dq (y u) (y v)) := by
  have hx := R.crit.1.isRays
  obtain ⟨Ax, -⟩ : ∃ A : Axes x, True := ⟨(exists_axes hx).some, trivial⟩
  have mod := R.a5
  have a5 : a = 5 := by
    have sub : ∀ q, q.Prime → q ∣ a → q = 5 := fun q hq qa => by
      by_contra n
      have : q ≤ 5 := by
        by_contra k
        obtain ⟨P, hP⟩ := exists_over hq
        obtain ⟨v, u, z, t, -, h⟩ := R.exA q hq qa P hP
        exact h (no_move R hr h4 C hq (by omega) hP v u z t)
      have := hq.two_le
      have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have := Nat.prod_primeFactors_of_squarefree R.sqa
    have e : a.primeFactors = {5} := by
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨?_, fun q hq => sub q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)⟩
      rw [Nat.nonempty_primeFactors]; omega
    rw [e, Finset.prod_singleton] at this; exact this.symm
  refine ⟨a5, fun p pp p3 p5 u v => ?_⟩
  by_cases p2 : p = 2
  · subst p2; exact at_dq pp (R.two u) (R.two v)
  have big : 5 < p := by
    have := pp.two_le
    by_contra k
    have : p = 4 := by omega
    subst this; revert pp; decide
  obtain ⟨P, hP⟩ := exists_over pp
  have N := no_move R hr h4 C pp big hP
  have rel : ∀ {u v}, Link x (fun _ => True) u v → ∀ {F G : Frame (orthGraph x)}, u ∈ F → v ∈ G → (realSystem hx Ax).Rel P F G := fun {u v} h => by
    induction h with
    | refl => exact fun hF hG => rel_of_turns hx Ax hF hG fun _ _ => N _ _ _
    | tail _ h ih =>
      intro F G hF hG
      obtain ⟨-, K, k1, k2⟩ := frame_with hx h.1
      exact (realSystem hx Ax).rel_equiv.trans (ih hF k1) (rel_of_turns hx Ax k2 hG fun _ _ => N _ _ _)
  have fr : ∀ v, ∃ F : Frame (orthGraph x), v ∈ F := fun v => by
    obtain ⟨u, _, h, -⟩ := R.crit.tight.base v
    obtain ⟨-, F, hF, -⟩ := frame_with hx h
    exact ⟨F, hF⟩
  obtain ⟨F, hF⟩ := fr u
  obtain ⟨G, hG⟩ := fr v
  have m := cos_of_rel hx Ax hF hG (rel (all_linked R.crit u v) hF hG)
  rw [R.cos, rat_mem pp hP] at m
  have l0 : ∀ v, dq (y v) (y v) ≠ 0 := fun v => by
    rw [R.len]; have := R.sqa.ne_zero
    exact_mod_cast (by cases L v <;> simp [val, this])
  rw [← at_sq pp]
  have e : dq (y u) (y v) ^ 2 = ((val a (L u) * val a (L v) : ℕ) : ℤ) * TwoPrimePentagons.co (y u) (y v) := by
    unfold TwoPrimePentagons.co
    have k := mul_ne_zero (l0 u) (l0 v)
    have : (((val a (L u) * val a (L v) : ℕ) : ℤ) : ℚ) = dq (y u) (y u) * dq (y v) (y v) := by rw [R.len, R.len]; push_cast; ring
    rw [this, mul_div_cancel₀ _ k]
  rw [e]; exact at_mul pp (at_int pp _) m

/-- **Common coordinates in `ℤ[1/15]³`** from the configuration of section 1. -/
theorem family15 (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) {a1 a2 c1 c2 w a3 b b' d : V} (C : Config x L a1 a2 c1 c2 w a3 b b' d) :
    a = 5 ∧ ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M * Mᵀ = 1 ∧ Family15 (fun v => M *ᵥ y v) fun v => (val 5 (L v) : ℕ) := by
  obtain ⟨a5, h⟩ := local_dots R hr h4 C
  have := R.crit.finite
  have := Fintype.ofFinite V
  have hx := R.crit.1.isRays
  obtain ⟨M, o, hM⟩ := (proposition y {3, 5}).2 fun q hq hn u v => h q hq (fun e => hn (by simp [e])) (fun e => hn (by simp [e])) u v
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  refine ⟨a5, M, o, ⟨fun v => ?_, fun v => ?_, fun q hq q3 q5 v => hM q hq (by simp [q3, q5]) v, fun u v uv c e => ?_, fun v => ?_, fun v => ?_⟩⟩
  · rw [dq_turn o, R.len, a5]; norm_cast
  · cases L v <;> simp [val]
  · -- the same line: two common normals
    obtain ⟨s, t, us, ut, st⟩ := R.crit.tight.base u
    have k : ∀ {s}, ⟪x u, x s⟫_ℝ = 0 → ⟪x v, x s⟫_ℝ = 0 := fun {s} h => by
      have z : dq (M *ᵥ y u) (M *ᵥ y s) = 0 := by rw [dq_turn o]; exact (R.orth _ _).2 h
      have e : M *ᵥ y u = c • (M *ᵥ y v) := e
      have e2 : dq (M *ᵥ y u) (M *ᵥ y s) = c * dq (y v) (y s) := by rw [← dq_turn o (y v), e]; simp only [dq, Pi.smul_apply, smul_eq_mul]; ring
      rw [z] at e2
      rcases mul_eq_zero.1 e2.symm with c0 | c0
      · have l := R.len u
        rw [← dq_turn o, e, c0] at l
        have : ((val a (L u) : ℕ) : ℚ) ≠ 0 := by have := R.sqa.ne_zero; exact_mod_cast (by cases L u <;> simp [val, this])
        exact absurd l.symm (by simpa [dq] using this)
      · exact (R.orth _ _).1 c0
    exact OneCut.noSquare_orthGraph hx u s v t uv (ne st) ⟨ne us, us⟩ ⟨(ne (k us)).symm, R.symm' (k us)⟩ ⟨ne (k ut), k ut⟩ ⟨(ne ut).symm, R.symm' ut⟩
  · obtain ⟨s, t, us, ut, st⟩ := R.crit.tight.base v
    refine ⟨s, t, ?_, ?_, ?_⟩ <;> rw [dq_turn o] <;> exact (R.orth _ _).2 (by assumption)
  · obtain ⟨s, t, us, ut, st⟩ := R.crit.tight.base v
    obtain ⟨p, q, up, uq, pq, npq⟩ := R.crit.tight.turn v
    obtain ⟨r, ur, rs, rt⟩ : ∃ r, ⟪x v, x r⟫_ℝ = 0 ∧ r ≠ s ∧ r ≠ t := by
      by_contra k; push Not at k
      by_cases e : p = s
      · by_cases e' : q = s
        · exact pq (e.trans e'.symm)
        · exact npq (by rw [e, k q uq e']; exact st)
      · by_cases e' : q = s
        · exact npq (by rw [e', k p up e]; exact R.symm' st)
        · exact pq ((k p up e).trans (k q uq e').symm)
    refine ⟨![r, s, t], fun i j h => ?_, fun i => ?_⟩
    · have := ne st
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact rs h | exact rs h.symm | exact rt h | exact rt h.symm | exact this h | exact this h.symm
    · rw [dq_turn o]; refine (R.orth _ _).2 ?_
      fin_cases i; exacts [ur, us, ut]

/-- **Clearing all primes but five**: `A` connected, and in every `D, W` component a `W` with two `C` neighbours that have `A` neighbours. -/
theorem Rep.clear (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v)
    (touch : ∀ d, L d = .D ∨ L d = .W → ∃ w, Link x (fun v => L v = .D ∨ L v = .W) w d ∧ L w = .W ∧ ∃ c c', c ≠ c' ∧ L c = .C ∧ L c' = .C ∧ ⟪x w, x c⟫_ℝ = 0 ∧ ⟪x w, x c'⟫_ℝ = 0 ∧
      (∃ u, L u = .A ∧ ⟪x u, x c⟫_ℝ = 0) ∧ ∃ u, L u = .A ∧ ⟪x u, x c'⟫_ℝ = 0) :
    a = 5 ∧ ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M * Mᵀ = 1 ∧ ∀ q : ℕ, q.Prime → q ≠ 5 → ∀ v, AtV q (M *ᵥ y v) := by
  have := R.crit.finite
  have := Fintype.ofFinite V
  obtain ⟨b, d, bd, lb, ld⟩ := R.bd
  obtain ⟨a3, la3, ba⟩ := R.baseB b lb
  obtain ⟨w, lk, lw, c, c', cc, lc, lc', wc, wc', ⟨a1, la1, h1⟩, ⟨a2, la2, h2⟩⟩ := touch d (Or.inl ld)
  obtain ⟨a5, M, o, F⟩ := family15 R hr h4 (⟨la1, la2, lc, lc', lw, la3, lb, lb, ld, cc, wc, wc', h1, h2, con _ _ la1 la2, con _ _ la1 la3, R.symm' ba, Relation.ReflTransGen.refl, bd, lk⟩ : Config x L a1 a2 c c' w a3 b b d)
  obtain ⟨T, t, hT⟩ := clear_vector three (M *ᵥ y a1) (self_at three F a1)
  have F' := F.turned (Or.inl rfl) t
  have o2 : ∀ u v, dq (T *ᵥ M *ᵥ y u) (T *ᵥ M *ᵥ y v) = dq (y u) (y v) := fun u v => by rw [dq_turn t.orth, dq_turn o]
  have v1 : ∀ {v}, L v = .A → ((val 5 (L v) : ℕ) : ℤ) = 1 := fun h => by rw [h]; rfl
  have lk1 : ∀ {u v}, Link x (fun v => L v = .A) u v → Conn (fun v => T *ᵥ M *ᵥ y v) (fun v => ((val 5 (L v) : ℕ) : ℤ)) {1} u v := fun h =>
    Relation.ReflTransGen.mono (fun u v k => ⟨by rw [o2]; exact (R.orth _ _).2 k.1, v1 k.2.1, v1 k.2.2⟩) _ _ h
  have dw : ∀ {v}, L v = .D ∨ L v = .W → ((val 5 (L v) : ℕ) : ℤ) ∈ ({3, 6} : Set ℤ) := fun h => by rcases h with h | h <;> rw [h] <;> simp [val]
  have lk2 : ∀ {u v}, Link x (fun v => L v = .D ∨ L v = .W) u v → Conn (fun v => T *ᵥ M *ᵥ y v) (fun v => ((val 5 (L v) : ℕ) : ℤ)) {3, 6} u v := fun h =>
    Relation.ReflTransGen.mono (fun u v k => ⟨by rw [o2]; exact (R.orth _ _).2 k.1, dw k.2.1, dw k.2.2⟩) _ _ h
  have isA : ∀ {v}, ((val 5 (L v) : ℕ) : ℤ) = 1 → L v = .A := fun {v} => by cases L v <;> simp [val]
  have isDW : ∀ {v}, ((val 5 (L v) : ℕ) : ℤ) = 3 ∨ ((val 5 (L v) : ℕ) : ℤ) = 6 → L v = .D ∨ L v = .W := fun {v} => by cases L v <;> simp [val]
  have z1 : ∀ v, L v = .A → AtV 3 (T *ᵥ M *ᵥ y v) := fun v hv => pass_conn three F' (s := {1}) (fun d hd => ok3 d (Or.inl hd)) (lk1 (con a1 v la1 hv)) hT
  have z2 : ∀ {u c}, L u = .A → ⟪x u, x c⟫_ℝ = 0 → AtV 3 (T *ᵥ M *ᵥ y c) := fun {u c} hu h => pass three F' (by rw [o2]; exact (R.orth _ _).2 h) (z1 u hu) (ok3 _ (Or.inl (v1 hu)))
  have all := at_three F' (fun v hv => ⟨v, Relation.ReflTransGen.refl, z1 v (isA hv)⟩) fun d hd => by
    obtain ⟨w, lk, lw, c, c', cc, lc, lc', wc, wc', ⟨u, lu, h1⟩, ⟨u', lu', h2⟩⟩ := touch d (isDW hd)
    exact ⟨w, lk2 lk, Or.inr ⟨by rw [lw]; rfl, c, c', cc, by rw [lc]; rfl, by rw [lc']; rfl, by rw [o2]; exact (R.orth _ _).2 wc, by rw [o2]; exact (R.orth _ _).2 wc', z2 lu h1, z2 lu' h2⟩⟩
  have cl : ∀ q : ℕ, q.Prime → q ≠ 5 → ∀ v, AtV q (T *ᵥ M *ᵥ y v) := fun q hq q5 v => by
    by_cases q3 : q = 3
    · subst q3; exact all v
    · exact F'.away q hq q3 q5 v
  have TM : T * M * (T * M)ᵀ = 1 := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, o, Matrix.one_mul, t.orth]
  exact ⟨a5, T * M, TM, fun q hq q5 v => by rw [← mulVec_mulVec]; exact cl q hq q5 v⟩

/-- With the single-prime theorem: at least 31 rays. -/
theorem Rep.main (H : SinglePrime) (c : a = 5 ∧ ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M * Mᵀ = 1 ∧ ∀ q : ℕ, q.Prime → q ≠ 5 → ∀ v, AtV q (M *ᵥ y v)) : 31 ≤ Nat.card V := by
  have := R.crit.finite
  have := Fintype.ofFinite V
  obtain ⟨a5, M, o, h⟩ := c
  rw [Nat.card_eq_fintype_card]
  by_contra k
  obtain ⟨f, f1, f2⟩ := H 5 five V (fun v => M *ᵥ y v) (fun v => by rw [dq_turn o, R.len, a5]; cases L v <;> simp [val]) h (by omega)
  have k : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → dq (M *ᵥ y u) (M *ᵥ y v) = 0 := fun h => by rw [dq_turn o]; exact (R.orth _ _).2 h
  exact no_labelling R.crit f (fun u v h => f1 u trivial v trivial (k h)) fun u v w uv uw vw => f2 u trivial v trivial w trivial (k uv) (k uw) (k vw)

/-- The labels of a representation in terms of the system alone. -/
theorem Rep.label_iff (hr : FiveClasses.RationalSquaredCosines x) (v : V) : (HasLabel x v 1 ↔ L v = .A) ∧ (HasLabel x v 2 ↔ L v = .C) ∧ (HasLabel x v 6 ↔ L v = .D) ∧ (HasLabel x v 3 ↔ L v = .W) := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates R.crit.1 hr
  have h := R.hasLabel v
  have mod := R.a5
  have u := fun {s} (k : HasLabel x v s) => label_unique R.crit hz h k
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩
  all_goals first
    | (have := u k; revert this; cases L v <;> simp only [val] <;> first | (intros; rfl) | (intro h; omega))
    | (rw [k] at h; exact h)

end

/-- **Theorem (081i, the weaker hypothesis).**  A ray-critical system with rational squared cosines and turn rank four.  The rays of label 1 are connected by right angles; and every component of the
rays of labels 3 and 6 has a ray of label 3 with two neighbours of label 2 that have neighbours of label 1.  If families at one prime have at least 31 rays (110), then there are at least 31 rays. -/
theorem at_least_31 (H : SinglePrime) (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v)
    (touch : ∀ d, HasLabel x d 6 ∨ HasLabel x d 3 → ∃ w, Link x (fun v => HasLabel x v 6 ∨ HasLabel x v 3) w d ∧ HasLabel x w 3 ∧ ∃ c c', c ≠ c' ∧ HasLabel x c 2 ∧ HasLabel x c' 2 ∧
      ⟪x w, x c⟫_ℝ = 0 ∧ ⟪x w, x c'⟫_ℝ = 0 ∧ (∃ u, HasLabel x u 1 ∧ ⟪x u, x c⟫_ℝ = 0) ∧ ∃ u, HasLabel x u 1 ∧ ⟪x u, x c'⟫_ℝ = 0) : 31 ≤ Nat.card V := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1, (l _).2.1, (l _).2.2.1, (l _).2.2.2] at con touch
  exact R.main H (R.clear hr h4 con touch)

/-- **Theorem (081i).**  The same if every ray of label 2 has a neighbour of label 1. -/
theorem at_least_31' (H : SinglePrime) (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v) (touch : ∀ c, HasLabel x c 2 → ∃ u, HasLabel x u 1 ∧ ⟪x u, x c⟫_ℝ = 0) : 31 ≤ Nat.card V := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1, (l _).2.1] at con touch
  refine R.main H (R.clear hr h4 con fun d hd => ?_)
  obtain ⟨w, h1, h2, c, c', h3, h4, h5, h6, h7⟩ := R.component hd
  exact ⟨w, h1, h2, c, c', h3, h4, h5, h6, h7, touch c h4, touch c' h5⟩

/-- **What needs no hypothesis about programs**: under the same conditions `a = 5`, and the rays have representatives of squared lengths 1, 5, 2, 6, 3 whose coordinates have denominators a power of five. -/
theorem powers_of_five (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v) (touch : ∀ c, HasLabel x c 2 → ∃ u, HasLabel x u 1 ∧ ⟪x u, x c⟫_ℝ = 0) :
    ∃ (L : V → Lab) (y : V → Fin 3 → ℚ), (∀ v, HasLabel x v (val 5 (L v))) ∧ (∀ v, dq (y v) (y v) = (val 5 (L v) : ℕ)) ∧
      (∀ u v, dq (y u) (y v) ^ 2 / (dq (y u) (y u) * dq (y v) (y v)) = sqCos (x u) (x v)) ∧ ∀ q : ℕ, q.Prime → q ≠ 5 → ∀ v, AtV q (y v) := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1, (l _).2.1] at con touch
  obtain ⟨a5, M, o, h⟩ := R.clear hr h4 con fun d hd => by
    obtain ⟨w, h1, h2, c, c', h3, h4, h5, h6, h7⟩ := R.component hd
    exact ⟨w, h1, h2, c, c', h3, h4, h5, h6, h7, touch c h4, touch c' h5⟩
  subst a5
  refine ⟨L, fun v => M *ᵥ y v, R.hasLabel, fun v => by rw [dq_turn o]; exact R.len v, fun u v => ?_, h⟩
  rw [dq_turn o, dq_turn o, dq_turn o, R.cos]; unfold TwoPrimePentagons.co; push_cast; rfl

end ConnectedUnits
