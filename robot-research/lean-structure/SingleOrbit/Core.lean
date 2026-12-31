import SingleOrbit.Statement

/-!
# Extending a choice of interior rays to a colouring

Coordinates in `ℝ³`; the axes need not be among the rays, `V` may be infinite.  `S`: the interior rays with
value 1; the axis `k` gets 1 and the plane `k` gets 0.
-/

open EqualProducts

namespace SingleOrbit

variable {V : Type} {y : V → R3}

/-- Colouring of a family of vectors of `ℝ³`. -/
def Col (y : V → R3) (c : Set V) : Prop :=
  (∀ v ∈ c, ∀ w ∈ c, dot (y v) (y w) ≠ 0) ∧
    ∀ u v w, dot (y u) (y v) = 0 → dot (y u) (y w) = 0 → dot (y v) (y w) = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c

/-- `g` is forced to 0: at a right angle to a member of `S`. -/
def Zero (y : V → R3) (S : Set V) (g : R3) : Prop := ∃ v ∈ S, dot (y v) g = 0
/-- `g` is forced to 1: it completes two interior rays outside `S` to a base. -/
def One (y : V → R3) (S : Set V) (g : R3) : Prop :=
  ∃ u w, In (y u) ∧ In (y w) ∧ dot (y u) (y w) = 0 ∧ dot (y u) g = 0 ∧ dot (y w) g = 0 ∧ u ∉ S ∧ w ∉ S

theorem par_of_perp {i : Fin 3} {g h h' : R3} (p : Pl i g) (q : Pl i h) (q' : Pl i h') (a : dot g h = 0)
    (a' : dot g h' = 0) {v : R3} (e : dot v h = 0) : dot v h' = 0 := by
  obtain ⟨j, k, d⟩ := ex_D i
  rw [d.dot, p.1, zero_mul, zero_add] at a a'
  rw [d.dot, q.1, mul_zero, zero_add] at e
  rw [d.dot, q'.1, mul_zero, zero_add]
  have n1 := p.2 j d.1.symm
  have n2 := q.2 k d.2.1.symm
  have k1 : h j * h' k = h k * h' j := by
    apply mul_left_cancel₀ n1
    apply mul_left_cancel₀ (p.2 k d.2.1.symm)
    linear_combination (g k * h' k) * a - g k * h k * a'
  apply mul_left_cancel₀ n2
  rw [mul_zero]
  linear_combination h' k * e - v j * k1

/-- The value 1 in a plane `≠ k`. -/
def Sel (y : V → R3) (S : Set V) (i k : Fin 3) (h : V) : Prop :=
  One y S (y h) ∨ (¬Zero y S (y h) ∧ (∀ h', Pl i (y h') → dot (y h) (y h') = 0 → ¬One y S (y h')) ∧
    ((∃ h', Pl i (y h') ∧ dot (y h) (y h') = 0 ∧ Zero y S (y h')) ∨
      (∀ l, l ≠ i → l ≠ k → y h k ^ 2 > y h l ^ 2 ∨ (y h k ^ 2 = y h l ^ 2 ∧ 0 < y h k * y h l))))

theorem one_congr {S : Set V} {i : Fin 3} {g h h' : R3} (p : Pl i g) (q : Pl i h) (q' : Pl i h') (a : dot g h = 0)
    (a' : dot g h' = 0) (e : One y S h) : One y S h' := by
  obtain ⟨u, w, h1, h2, h3, h4, h5, h6⟩ := e
  exact ⟨u, w, h1, h2, h3, par_of_perp p q q' a a' h4, par_of_perp p q q' a a' h5, h6⟩

theorem zero_congr {S : Set V} {i : Fin 3} {g h h' : R3} (p : Pl i g) (q : Pl i h) (q' : Pl i h') (a : dot g h = 0)
    (a' : dot g h' = 0) (e : Zero y S h) : Zero y S h' := by
  obtain ⟨u, h1, h2⟩ := e
  exact ⟨u, h1, par_of_perp p q q' a a' h2⟩

/-- The free choice picks exactly one of two orthogonal rays of a plane. -/
theorem free_one {i k l : Fin 3} (d : D i k l) {g h : R3} (p : Pl i g) (q : Pl i h) (a : dot g h = 0) :
    (g k ^ 2 > g l ^ 2 ∨ (g k ^ 2 = g l ^ 2 ∧ 0 < g k * g l)) ↔
      ¬(h k ^ 2 > h l ^ 2 ∨ (h k ^ 2 = h l ^ 2 ∧ 0 < h k * h l)) := by
  rw [d.dot, p.1, zero_mul, zero_add] at a
  have n1 := p.2 k d.1.symm; have n2 := p.2 l d.2.1.symm
  have n3 := q.2 k d.1.symm; have n4 := q.2 l d.2.1.symm
  have s1 := sq_pos_of_ne_zero' n1; have s2 := sq_pos_of_ne_zero' n2
  have s3 := sq_pos_of_ne_zero' n3; have s4 := sq_pos_of_ne_zero' n4
  have e : g k ^ 2 * h k ^ 2 = g l ^ 2 * h l ^ 2 := by
    linear_combination (g k * h k - g l * h l) * a
  have e2 : (g k * g l) * (h k * h l) = -(g l * h l) ^ 2 := by
    linear_combination (g l * h l) * a
  have e3 : 0 < (g l * h l) ^ 2 := by positivity
  rcases lt_trichotomy (g k ^ 2) (g l ^ 2) with c | c | c
  · have : h l ^ 2 < h k ^ 2 := by
      by_contra n; push Not at n
      nlinarith [mul_lt_mul_of_pos_right c s3, mul_le_mul_of_nonneg_left n s2.le]
    constructor
    · rintro (r | r) <;> linarith [r]
    · intro r; exact absurd (Or.inl this) r
  · have : h k ^ 2 = h l ^ 2 := by
      rw [c] at e; exact mul_left_cancel₀ s2.ne' e
    constructor
    · rintro (r | ⟨-, r⟩)
      · linarith
      · rintro (r' | ⟨-, r'⟩)
        · linarith
        · nlinarith [mul_pos r r']
    · intro r
      refine .inr ⟨c, ?_⟩
      by_contra n
      have m : h k * h l ≤ 0 := not_lt.1 fun q => r (.inr ⟨this, q⟩)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 n) m]
  · have : h k ^ 2 < h l ^ 2 := by
      by_contra n; push Not at n
      nlinarith [mul_lt_mul_of_pos_right c s4, mul_le_mul_of_nonneg_left n s1.le]
    constructor
    · rintro - (r | r) <;> linarith [r]
    · exact fun _ => .inl c

/-- **The extension**: conditions on `S` under which it is the set of interior rays with value 1 of a colouring
in which nothing in the plane `k` has value 1. -/
theorem extend (h0 : ∀ v, y v ≠ 0) (k : Fin 3) (S : Set V) (hS : ∀ v ∈ S, In (y v))
    (ind : ∀ v ∈ S, ∀ w ∈ S, dot (y v) (y w) ≠ 0)
    (tri : ∀ u v w, In (y u) → In (y v) → In (y w) → dot (y u) (y v) = 0 → dot (y u) (y w) = 0 →
      dot (y v) (y w) = 0 → u ∈ S ∨ v ∈ S ∨ w ∈ S)
    (kk : ∀ h, Pl k (y h) → ¬One y S (y h))
    (marks : ∀ i, i ≠ k → ∀ h, Pl i (y h) → One y S (y h) → ¬Zero y S (y h))
    (ones : ∀ i, i ≠ k → ∀ h h', Pl i (y h) → Pl i (y h') → dot (y h) (y h') = 0 → One y S (y h) →
      ¬One y S (y h'))
    (zeros : ∀ i, i ≠ k → ∀ h h', Pl i (y h) → Pl i (y h') → dot (y h) (y h') = 0 → Zero y S (y h) →
      ¬Zero y S (y h')) :
    ∃ c, Col y c ∧ (∀ v, In (y v) → (v ∈ c ↔ v ∈ S)) ∧ ∀ h, y h k = 0 → h ∉ c := by
  -- two orthogonal rays in a plane
  have not_both : ∀ i, i ≠ k → ∀ h h', Pl i (y h) → Pl i (y h') → dot (y h) (y h') = 0 → Sel y S i k h →
      ¬Sel y S i k h' := by
    intro i hi h h' p p' a s s'
    have a' := (dot_comm _ _).trans a
    obtain ⟨l, d⟩ := ex_D2 hi
    rcases s with s | ⟨z, o, s⟩ <;> rcases s' with s' | ⟨z', o', s'⟩
    · exact ones i hi h h' p p' a s s'
    · exact o' h p a' s
    · exact o h' p' a s'
    · rcases s with ⟨g, pg, ag, zg⟩ | s
      · exact z' (zero_congr p pg p' ag a zg)
      rcases s' with ⟨g, pg, ag, zg⟩ | s'
      · exact z (zero_congr p' pg p ag a' zg)
      exact (free_one d p p' a).1 (s l d.2.1.symm d.2.2.symm) (s' l d.2.1.symm d.2.2.symm)
  have one_of : ∀ i, i ≠ k → ∀ h h', Pl i (y h) → Pl i (y h') → dot (y h) (y h') = 0 →
      Sel y S i k h ∨ Sel y S i k h' := by
    intro i hi h h' p p' a
    have a' := (dot_comm _ _).trans a
    obtain ⟨l, d⟩ := ex_D2 hi
    by_cases o : One y S (y h)
    · exact .inl (.inl o)
    by_cases o' : One y S (y h')
    · exact .inr (.inl o')
    have m : ∀ g, Pl i (y g) → dot (y h) (y g) = 0 → ¬One y S (y g) := fun g pg ag q =>
      o' (one_congr p pg p' ag a q)
    have m' : ∀ g, Pl i (y g) → dot (y h') (y g) = 0 → ¬One y S (y g) := fun g pg ag q =>
      o (one_congr p' pg p ag a' q)
    by_cases z : Zero y S (y h)
    · exact .inr (.inr ⟨zeros i hi h h' p p' a z, m', .inl ⟨h, p, a', z⟩⟩)
    by_cases z' : Zero y S (y h')
    · exact .inl (.inr ⟨z, m, .inl ⟨h', p', a, z'⟩⟩)
    have u : ∀ l', l' ≠ i → l' ≠ k → l' = l := fun l' h1 h2 => by
      rcases d.cov l' with e | e | e
      · exact absurd e h1
      · exact absurd e h2
      · exact e
    by_cases f : y h k ^ 2 > y h l ^ 2 ∨ (y h k ^ 2 = y h l ^ 2 ∧ 0 < y h k * y h l)
    · exact .inl (.inr ⟨z, m, .inr fun l' h1 h2 => by rw [u l' h1 h2]; exact f⟩)
    · exact .inr (.inr ⟨z', m', .inr fun l' h1 h2 => by
        rw [u l' h1 h2]; by_contra n; exact f ((free_one d p p' a).2 n)⟩)
  let c : Set V := {v | Ax k (y v) ∨ v ∈ S ∨ ∃ i, i ≠ k ∧ Pl i (y v) ∧ Sel y S i k v}
  have ck : ∀ v ∈ c, y v k ≠ 0 := by
    rintro v (h | h | ⟨i, hi, p, -⟩)
    · exact h.1
    · exact hS v h k
    · exact p.2 k hi.symm
  have axk : ∀ {v w}, Ax k (y v) → w ∈ c → dot (y v) (y w) ≠ 0 := by
    intro v w a hw
    obtain ⟨j, l, d⟩ := ex_D k
    rw [d.dot, a.2 j d.1.symm, a.2 l d.2.1.symm]
    simpa using ⟨a.1, ck w hw⟩
  have sp : ∀ {v w}, v ∈ S → (∃ i, i ≠ k ∧ Pl i (y w) ∧ Sel y S i k w) → dot (y v) (y w) ≠ 0 := by
    rintro v w hv ⟨i, hi, p, s | s⟩ e
    · exact marks i hi w p s ⟨v, hv, e⟩
    · exact s.1 ⟨v, hv, e⟩
  refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v hv w hw
    rcases id hv with h | h | h
    · exact axk h hw
    · rcases id hw with h' | h' | h'
      · rw [dot_comm]; exact axk h' hv
      · exact ind v h w h'
      · exact sp h h'
    · rcases id hw with h' | h' | h'
      · rw [dot_comm]; exact axk h' hv
      · rw [dot_comm]; exact sp h' h
      · obtain ⟨i, hi, p, s⟩ := h
        obtain ⟨j, hj, p', s'⟩ := h'
        by_cases e : i = j
        · subst e; exact fun a => not_both i hi v w p p' a s s'
        · have d : D i j k := ⟨e, hi, hj⟩
          rw [d.dot, p.1, p'.1]
          simpa using ⟨ck v hv, ck w hw⟩
  · -- a base with an axis
    have A : ∀ i u v w, Ax i (y u) → dot (y u) (y v) = 0 → dot (y u) (y w) = 0 → dot (y v) (y w) = 0 →
        u ∈ c ∨ v ∈ c ∨ w ∈ c := by
      intro i u v w a h1 h2 h3
      by_cases hi : i = k
      · subst hi; exact .inl (.inl a)
      obtain ⟨l, d⟩ := ex_D2 hi
      have z : ∀ {g}, dot (y u) g = 0 → g i = 0 := by
        intro g e
        rw [d.dot, a.2 k d.1.symm, a.2 l d.2.1.symm] at e
        simpa [a.1] using e
      have zv := z h1; have zw := z h2
      rw [d.dot, zv, zero_mul, zero_add] at h3
      have pl : ∀ {g : R3}, g i = 0 → g k ≠ 0 → g l ≠ 0 → Pl i g := fun h1 h2 h3 =>
        ⟨h1, fun j hj => by rcases d.cov j with e | e | e <;> subst e; exacts [absurd rfl hj, h2, h3]⟩
      have ax : ∀ {g : R3}, g i = 0 → g k ≠ 0 → g l = 0 → Ax k g := fun h1 h2 h3 =>
        ⟨h2, fun j hj => by rcases d.cov j with e | e | e <;> subst e; exacts [h1, absurd rfl hj, h3]⟩
      have nz : ∀ v, y v i = 0 → y v k = 0 → y v l ≠ 0 := fun v h1 h2 h3 => h0 v (by
        ext j; rcases d.cov j with e | e | e <;> subst e <;> assumption)
      by_cases vk : y v k = 0
      · have vl := nz v zv vk
        have wl : y w l = 0 := by rw [vk, zero_mul, zero_add] at h3; exact (mul_eq_zero.1 h3).resolve_left vl
        have wk : y w k ≠ 0 := fun e => nz w zw e wl
        exact .inr (.inr (.inl (ax zw wk wl)))
      by_cases vl : y v l = 0
      · exact .inr (.inl (.inl (ax zv vk vl)))
      by_cases wk : y w k = 0
      · rw [wk, mul_zero, zero_add] at h3
        exact absurd h3 (mul_ne_zero vl (nz w zw wk))
      by_cases wl : y w l = 0
      · exact .inr (.inr (.inl (ax zw wk wl)))
      have pv := pl zv vk vl; have pw := pl zw wk wl
      rcases one_of i hi v w pv pw (by rw [d.dot, zv, zero_mul, zero_add]; exact h3) with s | s
      · exact .inr (.inl (.inr (.inr ⟨i, hi, pv, s⟩)))
      · exact .inr (.inr (.inr (.inr ⟨i, hi, pw, s⟩)))
    -- a base with a ray in a plane and no axis
    have B : ∀ i u v w, Pl i (y u) → (∀ j, ¬Ax j (y v)) → (∀ j, ¬Ax j (y w)) → dot (y u) (y v) = 0 →
        dot (y u) (y w) = 0 → dot (y v) (y w) = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c := by
      intro i u v w p nv nw h1 h2 h3
      -- no second ray in a plane
      have key : ∀ v w, (∀ j, ¬Ax j (y w)) → (∀ j, ¬Ax j (y v)) → dot (y u) (y v) = 0 → dot (y u) (y w) = 0 →
          dot (y v) (y w) = 0 → In (y v) := by
        intro v w nw nv h1 h2 h3
        rcases kinds (h0 v) with ⟨j, a⟩ | ⟨j, q⟩ | a
        · exact absurd a (nv j)
        · exfalso
          by_cases e : i = j
          · subst e
            obtain ⟨j, l, d⟩ := ex_D i
            have uj := p.2 j d.1.symm; have ul := p.2 l d.2.1.symm
            have vj := q.2 j d.1.symm; have vl := q.2 l d.2.1.symm
            rw [d.dot, p.1, zero_mul, zero_add] at h1 h2
            rw [d.dot, q.1, zero_mul, zero_add] at h3
            have r : (y v j ^ 2 + y v l ^ 2) * (y w j) = 0 := by
              apply mul_left_cancel₀ ul
              linear_combination y v j * y u l * h3 + y v l * y w j * h1 - y v j * y v l * h2
            have wj := (mul_eq_zero.1 r).resolve_left (by positivity)
            have wl : y w l = 0 := by rw [wj, mul_zero, zero_add] at h2; exact (mul_eq_zero.1 h2).resolve_left ul
            refine nw i ⟨fun e => h0 w ?_, fun m hm => ?_⟩
            · ext m; rcases d.cov m with e' | e' | e' <;> subst e' <;> assumption
            · rcases d.cov m with e' | e' | e' <;> subst e'; exacts [absurd rfl hm, wj, wl]
          · obtain ⟨l, d⟩ := ex_D2 e
            rw [d.dot, p.1, q.1, zero_mul, mul_zero, zero_add, zero_add] at h1
            exact mul_ne_zero (p.2 l d.2.1.symm) (q.2 l d.2.2.symm) h1
        · exact a
      have iv := key v w nw nv h1 h2 h3
      have iw := key w v nv nw h2 h1 ((dot_comm _ _).trans h3)
      by_cases sv : v ∈ S
      · exact .inr (.inl (.inr (.inl sv)))
      by_cases sw : w ∈ S
      · exact .inr (.inr (.inr (.inl sw)))
      have o : One y S (y u) := ⟨v, w, iv, iw, h3, (dot_comm _ _).trans h1, (dot_comm _ _).trans h2, sv, sw⟩
      have hi : i ≠ k := by rintro rfl; exact kk u p o
      exact .inl (.inr (.inr ⟨i, hi, p, .inl o⟩))
    intro u v w h1 h2 h3
    have h1' := (dot_comm _ _).trans h1; have h2' := (dot_comm _ _).trans h2; have h3' := (dot_comm _ _).trans h3
    by_cases au : ∃ i, Ax i (y u)
    · obtain ⟨i, a⟩ := au; exact A i u v w a h1 h2 h3
    by_cases av : ∃ i, Ax i (y v)
    · obtain ⟨i, a⟩ := av; have := A i v u w a h1' h3 h2; tauto
    by_cases aw : ∃ i, Ax i (y w)
    · obtain ⟨i, a⟩ := aw; have := A i w u v a h2' h3' h1; tauto
    push Not at au av aw
    rcases kinds (h0 u) with ⟨j, a⟩ | ⟨j, q⟩ | iu
    · exact absurd a (au j)
    · exact B j u v w q av aw h1 h2 h3
    rcases kinds (h0 v) with ⟨j, a⟩ | ⟨j, q⟩ | iv
    · exact absurd a (av j)
    · have := B j v u w q au aw h1' h3 h2; tauto
    rcases kinds (h0 w) with ⟨j, a⟩ | ⟨j, q⟩ | iw
    · exact absurd a (aw j)
    · have := B j w u v q au av h2' h3' h1; tauto
    rcases tri u v w iu iv iw h1 h2 h3 with s | s | s
    exacts [.inl (.inr (.inl s)), .inr (.inl (.inr (.inl s))), .inr (.inr (.inr (.inl s)))]
  · intro v iv
    constructor
    · rintro (a | s | ⟨i, -, p, -⟩)
      · obtain ⟨j, hj⟩ := exists_ne k
        exact absurd (a.2 j hj) (iv j)
      · exact s
      · exact absurd p.1 (iv i)
    · exact fun s => .inr (.inl s)
  · intro h p hc
    exact ck h hc p

end SingleOrbit
