import MissingSignPaths.Three
import FourSignPaths.Repeat

/-! # Selections on one path that avoid one plane ray, and repeated slots (math-model 107q, section 2) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- The outward choice from the slot of `q` in the plane `l`: outside the slot every other interior, beginning at distance one from it. -/
def Out (G : SimpleGraph V) (S : Set V) (a : V → Fin 3 → ℝ) (q : Ints a) (l : Fin 3) (w : Ints a) : Prop :=
  ∃ p : (H G S a).Walk q w, p.IsPath ∧ 0 < p.length ∧ ((Lab G S a l (p.getVert 0).1 (p.getVert 1).1 ∧ p.length % 2 = 0) ∨ (¬Lab G S a l (p.getVert 0).1 (p.getVert 1).1 ∧ p.length % 2 = 1))

section
variable (P : Pl G F S a b)
include P

omit [Fintype V] in
/-- Paths from one interior to two neighbours: one continues the other. -/
theorem Pl.extend {q w w' : Ints a} (h : (H G S a).Adj w w') {p : (H G S a).Walk q w} {p' : (H G S a).Walk q w'} (hp : p.IsPath) (hp' : p'.IsPath) :
    (p'.length = p.length + 1 ∧ ∀ i ≤ p.length, p'.getVert i = p.getVert i) ∨ (p.length = p'.length + 1 ∧ ∀ i ≤ p'.length, p.getVert i = p'.getVert i) := by
  have key : ∀ {w w' : Ints a} (h : (H G S a).Adj w w') {p : (H G S a).Walk q w} {p' : (H G S a).Walk q w'}, p.IsPath → p'.IsPath → w ∈ p'.support →
      p'.length = p.length + 1 ∧ ∀ i ≤ p.length, p'.getVert i = p.getVert i := fun {w w'} h {p p'} hp hp' m => by
    have e := P.acyclic.path_concat hp hp' h m
    subst e
    refine ⟨SimpleGraph.Walk.length_concat _ _, fun i hi => ?_⟩
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
    split_ifs with k
    · rfl
    · have : i = p.length := by omega
      subst this; simp
  by_cases m : w ∈ p'.support
  · exact Or.inl (key h hp hp' m)
  · exact Or.inr (key h.symm hp' hp (P.acyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hp' h m))

omit P [Fintype V] in
theorem Out.reach {q w : Ints a} {l : Fin 3} (h : Out G S a q l w) : (H G S a).Reachable q w := by obtain ⟨p, -⟩ := h; exact ⟨p⟩

omit [Fintype V] in
theorem Pl.out_indep {q w w' : Ints a} {l : Fin 3} (h : Out G S a q l w) (h' : Out G S a q l w') : ¬G.Adj w.1 w'.1 := fun k => by
  have e := P.induced (h.reach.symm.trans h'.reach) k
  obtain ⟨p, hp, p0, c⟩ := h; obtain ⟨p', hp', p0', c'⟩ := h'
  rcases P.extend e hp hp' with ⟨l1, g⟩ | ⟨l1, g⟩
  · rw [g 0 (by omega), g 1 (by omega)] at c'
    rcases c with c | c <;> rcases c' with c' | c'
    · omega
    · exact c'.1 c.1
    · exact c.1 c'.1
    · omega
  · rw [g 0 (by omega), g 1 (by omega)] at c
    rcases c with c | c <;> rcases c' with c' | c'
    · omega
    · exact c'.1 c.1
    · exact c.1 c'.1
    · omega

omit [Fintype V] in
theorem Pl.out_cover {q w w' : Ints a} {l : Fin 3} (r : (H G S a).Reachable q w) (h : (H G S a).Adj w w') (n : ¬(Lab G S a l w.1 w'.1 ∧ (w = q ∨ w' = q))) : Out G S a q l w ∨ Out G S a q l w' := by
  have key : ∀ {w w' : Ints a}, (H G S a).Adj w w' → ¬(Lab G S a l w.1 w'.1 ∧ (w = q ∨ w' = q)) → ∀ {p : (H G S a).Walk q w} {p' : (H G S a).Walk q w'}, p.IsPath → p'.IsPath → p'.length = p.length + 1 →
      (∀ i ≤ p.length, p'.getVert i = p.getVert i) → Out G S a q l w ∨ Out G S a q l w' := fun {w w'} h n {p p'} hp hp' e g => by
    by_cases z : p.length = 0
    · have wq : q = w := SimpleGraph.Walk.eq_of_length_eq_zero z
      subst wq
      have e1 : p'.getVert 1 = w' := by rw [show 1 = p'.length by omega]; exact p'.getVert_length
      refine Or.inr ⟨p', hp', by omega, Or.inr ⟨fun k => n ⟨?_, Or.inl rfl⟩, by omega⟩⟩
      rwa [p'.getVert_zero, e1] at k
    · have g0 := g 0 (by omega); have g1 := g 1 (by omega)
      by_cases k : Lab G S a l (p.getVert 0).1 (p.getVert 1).1
      · rcases Nat.mod_two_eq_zero_or_one p.length with m | m
        · exact Or.inl ⟨p, hp, by omega, Or.inl ⟨k, m⟩⟩
        · exact Or.inr ⟨p', hp', by omega, Or.inl ⟨by rw [g0, g1]; exact k, by omega⟩⟩
      · rcases Nat.mod_two_eq_zero_or_one p.length with m | m
        · exact Or.inr ⟨p', hp', by omega, Or.inr ⟨by rw [g0, g1]; exact k, by omega⟩⟩
        · exact Or.inl ⟨p, hp, by omega, Or.inr ⟨k, m⟩⟩
  obtain ⟨p, hp⟩ := r.exists_isPath
  obtain ⟨p', hp'⟩ := (r.trans h.reachable).exists_isPath
  rcases P.extend h hp hp' with ⟨e, g⟩ | ⟨e, g⟩
  · exact key h n hp hp' e g
  · exact (key h.symm (fun k => n ⟨k.1.symm, k.2.symm⟩) hp' hp e g).symm

omit [Fintype V] in
/-- Nothing chosen is in the slot. -/
theorem Pl.out_slot {q w : Ints a} {l : Fin 3} (h : Out G S a q l w) : ¬(w = q ∨ Lab G S a l q.1 w.1) := by
  obtain ⟨p, hp, p0, c⟩ := h
  rintro (rfl | k)
  · have := SimpleGraph.Walk.isPath_iff_eq_nil.1 hp
    rw [this] at p0; exact absurd p0 (by simp)
  · have hq : (SimpleGraph.Walk.cons (show (H G S a).Adj q w from ⟨l, k⟩) SimpleGraph.Walk.nil).IsPath := by
      have : q ≠ w := (show (H G S a).Adj q w from ⟨l, k⟩).ne
      simpa using this
    have e : p = SimpleGraph.Walk.cons (show (H G S a).Adj q w from ⟨l, k⟩) SimpleGraph.Walk.nil := congrArg Subtype.val ((P.acyclic.subsingleton_path q w).elim ⟨p, hp⟩ ⟨_, hq⟩)
    subst e
    rcases c with c | c
    · simp at c
    · exact c.1 (by simpa using k)

omit [Fintype V] in
/-- The size of `D` at the outward choice. -/
theorem Pl.out_D {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {q w : Ints a} (t : Ty a b m q.1) (h : Out G S a q l w) : 1 + ra a m l w.1 ^ 2 < ra a m k q.1 ^ 2 * ra a m k w.1 ^ 2 := by
  obtain ⟨p, hp, p0, c⟩ := h
  rcases c with ⟨c, e⟩ | ⟨c, e⟩
  · have A := P.path_alt lk lm km p hp t fun _ => c
    have := A.out' p0 e
    simpa [ra] using this
  · obtain ⟨i, hi⟩ := p.adj_getVert_succ p0
    have t0 : Ty a b m (p.getVert 0).1 := by rw [p.getVert_zero]; exact t
    have im := (P.lab_ty (p.getVert 0).2 hi t0).1
    have ik : i = k := by rcases all3 lk lm km i with rfl | rfl | rfl; exacts [absurd hi c, rfl, absurd rfl im]
    subst ik
    have A := P.path_alt lk.symm km lm p hp t fun _ => hi
    have := A.out p0 e
    simpa [ra] using this

omit [Fintype V] in
/-- Contacts of one plane ray have the same ratio. -/
theorem Pl.contact_same {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v y z : V} (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (hy : Int a y) (hz : Int a z) (h : G.Adj v y) (h' : G.Adj v z) :
    ra a m k y = ra a m k z := by
  have e := P.contact lk lm km ax v0 hy h; have e' := P.contact lk lm km ax v0 hz h'
  have : a v k / a v m ≠ 0 := fun k0 => by rw [k0] at e; simp at e
  exact mul_right_cancel₀ this (e.trans e'.symm)

omit [Fintype V] in
/-- Plane rays of one plane with contacts of the same ratio are the same. -/
theorem Pl.normal_eq {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v v' y y' : V} (ax : ∀ j, v ≠ F j) (bx : ∀ j, v' ≠ F j) (v0 : a v l = 0) (v0' : a v' l = 0) (hy : Int a y) (hy' : Int a y')
    (h : G.Adj v y) (h' : G.Adj v' y') (q : ra a m k y = ra a m k y') : v = v' := by
  have c := P.contact lk lm km ax v0 hy h; have c' := P.contact lk lm km bx v0' hy' h'
  rw [← q] at c'
  have := mul_left_cancel₀ (ra_ne hy) (c.trans c'.symm)
  rw [div_eq_div_iff (P.side ax lm v0) (P.side bx lm v0')] at this
  exact P.T.A.para lk lm km v0 v0' (this.trans (mul_comm _ _))

omit [Fintype V] in
/-- **Reciprocal values** of one plane ray in two types. -/
theorem Pl.recip {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v y z : V} (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (hy : Int a y) (hz : Int a z) (h : G.Adj v y) (h' : G.Adj v z) :
    ra a m k y * ra a k m z = 1 := by
  have e := P.contact lk lm km ax v0 hy h; have e' := P.contact lm lk km.symm ax v0 hz h'
  have n1 := P.side ax lk v0; have n2 := P.side ax lm v0
  have : ra a m k y * (a v k / a v m) * (ra a k m z * (a v m / a v k)) = 1 := by rw [e, e']; norm_num
  rw [← this]; field_simp

omit [Fintype V] in
/-- With a ratio of size at most one a plane ray has only one slot on the path. -/
theorem Pl.single {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v : V} {q w : Ints a} (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (t : Ty a b m q.1) (h : G.Adj v q.1) (le : |ra a m k q.1| ≤ 1)
    (r : (H G S a).Reachable q w) (h' : G.Adj v w.1) : w = q ∨ Lab G S a l q.1 w.1 := by
  by_cases n : w = q
  · exact Or.inl n
  refine Or.inr (P.slot lk.symm km lm r t (Ne.symm n) ?_)
  rw [← P.contact_same lk lm km ax v0 q.2 w.2 h h', abs_mul]
  exact mul_le_one₀ le (abs_nonneg _) le

omit [Fintype V] in
/-- The blocker of a side is the plane ray of its slot. -/
theorem Pl.blocker_eq {l : Fin 3} {v s y : V} (ax : ∀ j, v ≠ F j) (hs : s ∈ S) (v0 : a v l = 0) (s0 : a s l = 0) (hy : Int a y) (h : G.Adj v y) (h' : G.Adj s y) : s = v :=
  P.thin (P.int_ne hy l) h'.symm h.symm ((P.adjF (P.T.out hs l)).2 s0) ((P.adjF (ax l).symm).2 v0)

omit [Fintype V] in
/-- **A selection on a path** that avoids one given plane ray, if this has only one slot, or none. -/
theorem Pl.arm {l m : Fin 3} {y0 : Ints a} (t : Ty a b m y0.1) (N : V → Prop) (hN : ∀ v, N v → (∀ j, v ≠ F j) ∧ a v l = 0)
    (one : ∀ v v' (w w' : Ints a), N v → N v' → (H G S a).Reachable y0 w → (H G S a).Reachable y0 w' → G.Adj v w.1 → G.Adj v' w'.1 → v = v')
    (single : ∀ v (w w' : Ints a), N v → (H G S a).Reachable y0 w → (H G S a).Reachable y0 w' → G.Adj v w.1 → G.Adj v w'.1 → w' = w ∨ Lab G S a l w.1 w'.1) :
    ∃ T : Ints a → Prop, (∀ w, T w → (H G S a).Reachable y0 w) ∧ (∀ w w', T w → T w' → ¬G.Adj w.1 w'.1) ∧ (∀ v w, N v → T w → ¬G.Adj v w.1) ∧
      ∀ i s (w w' : Ints a), (H G S a).Reachable y0 w → s ∈ S → a s i = 0 → Base G s w.1 w'.1 → N s ∨ T w ∨ T w' := by
  by_cases ex : ∃ v, ∃ q : Ints a, N v ∧ (H G S a).Reachable y0 q ∧ G.Adj v q.1
  · obtain ⟨v, q, hv, r, h⟩ := ex
    refine ⟨Out G S a q l, fun w hw => r.trans hw.reach, fun w w' => P.out_indep, fun v' w hv' hw k => ?_, fun i s w w' rw' hs s0 hb => ?_⟩
    · obtain rfl := one v v' q w hv hv' r (r.trans hw.reach) h k
      exact P.out_slot hw (single v q w hv r (r.trans hw.reach) h k)
    · by_cases c : Lab G S a l w.1 w'.1 ∧ (w = q ∨ w' = q)
      · left
        obtain ⟨⟨s', hs', s0', hb'⟩, c⟩ := c
        have e : s = s' := P.thin hb.2.2.ne hb.1.symm hb'.1.symm hb.2.1.symm hb'.2.1.symm
        subst e
        have : G.Adj s q.1 := by rcases c with rfl | rfl; exacts [hb.1, hb.2.1]
        rw [P.blocker_eq (hN v hv).1 hs (hN v hv).2 s0' q.2 h this]; exact hv
      · exact Or.inr (P.out_cover (r.symm.trans rw') ⟨i, s, hs, s0, hb⟩ c)
  · push Not at ex
    refine ⟨fun w => (H G S a).Reachable y0 w ∧ Sg a m w.1, fun w h => h.1, fun w w' h h' k => ?_, fun v w hv h => ex v w hv h.1, fun i s w w' r hs s0 hb => ?_⟩
    · obtain ⟨i, hi⟩ := P.induced (h.1.symm.trans h'.1) k
      exact (P.sg_side w.2 w'.2 (P.reach_ty h.1 t) hi).1 h.2 h'.2
    · have L : Lab G S a i w.1 w'.1 := ⟨s, hs, s0, hb⟩
      have sg := P.sg_side w.2 w'.2 (P.reach_ty r t) L
      have r' : (H G S a).Reachable y0 w' := r.trans (SimpleGraph.Adj.reachable ⟨i, L⟩)
      by_cases k : Sg a m w.1
      · exact Or.inr (Or.inl ⟨r, k⟩)
      · exact Or.inr (Or.inr ⟨r', by tauto⟩)

/-- **One path through the whole component.** -/
theorem Pl.cover (y0 : Ints a) : ∃ (y z : Ints a) (p : (H G S a).Walk y z), p.IsPath ∧ (H G S a).Reachable y0 y ∧ ∀ u, (H G S a).Reachable y0 u → ∃ i ≤ p.length, p.getVert i = u := by
  by_contra no
  push Not at no
  have long : ∀ n : ℕ, ∃ (y z : Ints a) (p : (H G S a).Walk y z), p.IsPath ∧ (H G S a).Reachable y0 y ∧ n ≤ p.length := fun n => by
    induction n with
    | zero => exact ⟨y0, y0, .nil, .nil, .refl _, le_rfl⟩
    | succ n ih =>
      obtain ⟨y, z, p, hp, r, hn⟩ := ih
      obtain ⟨u, hu, out⟩ := no y z p hp r
      obtain ⟨q⟩ := r.symm.trans hu
      obtain ⟨d, -, h1, h2⟩ := q.exists_boundary_dart {w | w ∈ p.support} p.start_mem_support fun h => by
        obtain ⟨i, e, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 h; exact out i hi e
      obtain ⟨i, e, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 h1
      have ad : (H G S a).Adj (p.getVert i) d.snd := e ▸ d.adj
      by_cases i0 : i = 0
      · subst i0
        rw [p.getVert_zero] at ad
        exact ⟨_, _, .cons ad.symm p, hp.cons h2, r.trans ad.reachable, by simp; omega⟩
      by_cases il : i = p.length
      · subst il
        rw [p.getVert_length] at ad
        exact ⟨_, _, p.concat ad, hp.concat h2 ad, r, by rw [SimpleGraph.Walk.length_concat]; omega⟩
      · exfalso
        have a1 := p.adj_getVert_succ (show i - 1 < p.length by omega)
        rw [show i - 1 + 1 = i by omega] at a1
        have a2 := p.adj_getVert_succ (show i < p.length by omega)
        have n1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun e => by have := hp.getVert_injOn (by simp; omega) (by simp; omega) e; omega
        have ms : ∀ j, p.getVert j ≠ d.snd := fun j e => h2 (by show d.snd ∈ p.support; rw [← e]; exact p.getVert_mem_support j)
        have c := P.degree_le (p.getVert i)
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at c
        have sub : ({p.getVert (i - 1), p.getVert (i + 1), d.snd} : Finset (Ints a)) ⊆ (H G S a).neighborFinset (p.getVert i) := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl; exacts [a1.symm, a2, ad]
        have := Finset.card_le_card sub
        rw [Finset.card_eq_three.2 ⟨_, _, _, n1, ms _, ms _, rfl⟩] at this
        omega
  obtain ⟨y, z, p, hp, -, h⟩ := long (Fintype.card (Ints a))
  have := hp.length_lt; omega

/-- **If a plane ray has two slots on a path, then the slots of the other plane are greater than one.** -/
theorem Pl.rep {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {v : V} {w w' : Ints a} (ax : ∀ j, v ≠ F j) (v0 : a v l = 0) (t : Ty a b m w.1) (r : (H G S a).Reachable w w') (h : G.Adj v w.1)
    (h' : G.Adj v w'.1) (n : ¬(w' = w ∨ Lab G S a l w.1 w'.1)) {u : Ints a} (ru : (H G S a).Reachable w u) : 1 < |ra a m l u.1| := by
  rw [not_or] at n
  obtain ⟨y, z, p, hp, r0, cov⟩ := P.cover w
  obtain ⟨i, hi, e⟩ := cov w (.refl _); obtain ⟨i', hi', e'⟩ := cov w' r; obtain ⟨j, hj, ej⟩ := cov u ru
  have ty := P.reach_ty r0 t
  have ii : i ≠ i' := fun q => n.1 (by rw [← e', ← e, q])
  obtain ⟨j1, k1, jk1, jm1, km1, first⟩ := P.exists_planes ty p (by omega)
  have A := P.path_alt jk1 jm1 km1 p hp ty fun _ => first
  have same := P.contact_same lk lm km ax v0 w.2 w'.2 h h'
  -- neighbours on the path with this ratio are joined in the plane of the ray
  have far : ∀ i i' : ℕ, i < p.length → p.getVert i = w → p.getVert (i + 1) = w' → False := fun i i' hi e e' => by
    obtain ⟨x, hx⟩ := p.adj_getVert_succ hi
    rw [e, e'] at hx
    rcases all3 lk lm km x with rfl | rfl | rfl
    · exact n.2 hx
    · have := (P.side_alg lk.symm km lm w.2 w'.2 hx).2
      have q : a w.1 x / a w.1 m = a w'.1 x / a w'.1 m := same
      rw [← q] at this; nlinarith [sq_nonneg (a w.1 x / a w.1 m), sq_nonneg (a w.1 l / a w.1 m)]
    · exact (P.lab_ty w.2 hx t).1 rfl
  have far' : ∀ i i' : ℕ, i < p.length → p.getVert i = w' → p.getVert (i + 1) = w → False := fun i i' hi e e' => by
    obtain ⟨x, hx⟩ := p.adj_getVert_succ hi
    rw [e, e'] at hx
    rcases all3 lk lm km x with rfl | rfl | rfl
    · exact n.2 hx.symm
    · have := (P.side_alg lk.symm km lm w.2 w'.2 hx.symm).2
      have q : a w.1 x / a w.1 m = a w'.1 x / a w'.1 m := same
      rw [← q] at this; nlinarith [sq_nonneg (a w.1 x / a w.1 m), sq_nonneg (a w.1 l / a w.1 m)]
    · exact (P.lab_ty w'.2 hx (P.reach_ty r t)).1 rfl
  have nx : i' ≠ i + 1 := fun q => far i i' (by omega) e (q ▸ e')
  have nx' : i ≠ i' + 1 := fun q => far' i' i (by omega) e' (q ▸ e)
  have R := Alt.rep A hi hi'
  have c : ∀ l k m j1 k1 : Fin 3, l ≠ k → l ≠ m → k ≠ m → j1 ≠ k1 → j1 ≠ m → k1 ≠ m → (j1 = k ∧ k1 = l) ∨ (j1 = l ∧ k1 = k) := by decide
  rcases c l k m j1 k1 lk lm km jk1 jm1 km1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := R.1 (by simp only [e, e']; exact same) (by unfold xs; split_ifs <;> omega) j hj
    simpa only [ej, ra] using this
  · have := R.2 (by simp only [e, e']; exact same) (by unfold ys; split_ifs <;> omega) j hj
    simpa only [ej, ra] using this

end

end MissingSignPaths
