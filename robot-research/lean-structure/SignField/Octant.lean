import SignField.Deletion
import SignField.Planes

/-!
# An octant forces the frame to be the missed base (math-model 064i, section 2)

`S` has every ray in exactly one coordinate plane of an orthonormal frame `f`.  The rays of a closed octant that are not on an axis are independent and hit every base with a ray
that lies in exactly one coordinate plane.  No bound on the number of rays, no computer search.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs

namespace SignField

/-! ### Three numbers -/

/-- Not on an axis, and all coordinates of one sign: in the closed positive octant or its opposite. -/
def Pos (c : Fin 3 → ℝ) : Prop := (∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0) ∧ ∀ i j, 0 ≤ c i * c j

theorem others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ m, m = i ∨ m = j ∨ m = k := by decide
theorem common : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → ∃ m, (m = i ∨ m = j) ∧ (m = k ∨ m = l) := by decide

theorem pos_left {a b : ℝ} (h : 0 < a * b) (hb : 0 ≤ b) : 0 < a := by
  by_contra k; exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k) hb))

/-- Two vectors in an octant, none on an axis, are not at a right angle. -/
theorem Pos.oblique {c d : Fin 3 → ℝ} (hc : Pos c) (hd : Pos d) : ∑ i, c i * d i ≠ 0 := by
  obtain ⟨⟨i, j, ij, ci, cj⟩, pc⟩ := hc
  obtain ⟨⟨k, l, kl, dk, dl⟩, pd⟩ := hd
  obtain ⟨m, h1, h2⟩ := common i j k l ij kl
  have cm : c m ≠ 0 := by rcases h1 with rfl | rfl <;> assumption
  have dm : d m ≠ 0 := by rcases h2 with rfl | rfl <;> assumption
  intro e
  have : 0 < ∑ i, (c i * c m) * (d i * d m) := Finset.sum_pos' (fun i _ => mul_nonneg (pc i m) (pd i m)) ⟨m, Finset.mem_univ _, mul_pos (mul_self_pos.2 cm) (mul_self_pos.2 dm)⟩
  rw [show ∑ i, (c i * c m) * (d i * d m) = (∑ i, c i * d i) * (c m * d m) by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, e, zero_mul] at this
  exact lt_irrefl _ this

theorem pos_of {c : Fin 3 → ℝ} {i j k : Fin 3} (hm : ∀ m, m = i ∨ m = j ∨ m = k) (jk : j ≠ k) (h : 0 < c j * c k) (h1 : 0 ≤ c i * c j) (h2 : 0 ≤ c i * c k) : Pos c := by
  refine ⟨⟨j, k, jk, fun e => ?_, fun e => ?_⟩, fun m n => ?_⟩
  · rw [e, zero_mul] at h; exact lt_irrefl _ h
  · rw [e, mul_zero] at h; exact lt_irrefl _ h
  · rcases hm m with rfl | rfl | rfl <;> rcases hm n with rfl | rfl | rfl
    all_goals first | exact mul_self_nonneg _ | assumption | exact h.le | (rw [mul_comm]; first | assumption | exact h.le)

theorem side_pos {c : Fin 3 → ℝ} {i j k : Fin 3} (hm : ∀ m, m = i ∨ m = j ∨ m = k) (jk : j ≠ k) (hi : c i = 0) (h : 0 < c j * c k) : Pos c :=
  pos_of hm jk h (by rw [hi, zero_mul]) (by rw [hi, zero_mul])

/-- **A base with a ray in exactly one coordinate plane is hit by the octant.** -/
theorem hit {h p q : Fin 3 → ℝ} {i : Fin 3} (s : Side h i) (hp : ∑ m, h m * p m = 0) (hq : ∑ m, h m * q m = 0) (pq : ∑ m, p m * q m = 0) (p0 : ∃ m, p m ≠ 0) (q0 : ∃ m, q m ≠ 0) :
    Pos h ∨ Pos p ∨ Pos q := by
  obtain ⟨j, k, ij, ik, jk, hm⟩ := others i
  obtain ⟨hi, hn⟩ := s
  have hj := hn j ij.symm; have hk := hn k ik.symm
  rw [sum_perm ij ik jk] at hp hq pq
  rw [hi, zero_mul, zero_add] at hp hq
  by_cases hjk : 0 < h j * h k
  · exact Or.inl (side_pos hm jk hi hjk)
  have neg : h j * h k < 0 := lt_of_le_of_ne (not_lt.1 hjk) (mul_ne_zero hj hk)
  -- a vector at a right angle to `h`: its `j` and `k` coordinates vanish together, or have one sign
  have key : ∀ {p : Fin 3 → ℝ}, h j * p j + h k * p k = 0 → (p j = 0 ∧ p k = 0) ∨ 0 < p j * p k := fun {p} e => by
    by_cases z : p j = 0
    · left; refine ⟨z, ?_⟩; rw [z, mul_zero, zero_add] at e; exact (mul_eq_zero.1 e).resolve_left hk
    · right
      have : p j * p k * (h k * h k) = -(h j * h k) * (p j * p j) := by linear_combination p j * h k * e
      have r : 0 < p j * p k * (h k * h k) := by rw [this]; exact mul_pos (neg_pos.2 neg) (mul_self_pos.2 z)
      exact pos_left r (mul_self_nonneg _)
  have axis : ∀ {p q : Fin 3 → ℝ}, p j = 0 → p k = 0 → p i * q i + p j * q j + p k * q k = 0 → (∃ m, p m ≠ 0) → 0 < q j * q k → Pos q := fun {p q} z1 z2 e ⟨m, n⟩ r => by
    have pi : p i ≠ 0 := by rcases hm m with rfl | rfl | rfl; exacts [n, absurd z1 n, absurd z2 n]
    rw [z1, z2, zero_mul, zero_mul, add_zero, add_zero] at e
    exact side_pos hm jk ((mul_eq_zero.1 e).resolve_left pi) r
  rcases key hp with ⟨a, b⟩ | a <;> rcases key hq with ⟨c, d⟩ | c
  · exfalso
    obtain ⟨m, n⟩ := p0; obtain ⟨m', n'⟩ := q0
    have pi : p i ≠ 0 := by rcases hm m with rfl | rfl | rfl; exacts [n, absurd a n, absurd b n]
    have qi : q i ≠ 0 := by rcases hm m' with rfl | rfl | rfl; exacts [n', absurd c n', absurd d n']
    rw [a, b, zero_mul, zero_mul, add_zero, add_zero] at pq
    exact mul_ne_zero pi qi pq
  · exact Or.inr (Or.inr (axis a b pq p0 c))
  · exact Or.inr (Or.inl (axis c d (by linear_combination pq) q0 a))
  · right
    -- `(p_i p_j)(q_i q_j) < 0`
    have e : (p i * p j) * (q i * q j) = -((p j * q j) ^ 2 + (p j * p k) * (q j * q k)) := by linear_combination p j * q j * pq
    have l : (p i * p j) * (q i * q j) < 0 := by rw [e]; have := mul_pos a c; nlinarith [sq_nonneg (p j * q j)]
    have fin : ∀ {p : Fin 3 → ℝ}, 0 < p j * p k → 0 < p i * p j → Pos p := fun {p} a r => by
      refine pos_of hm jk a r.le ?_
      have : 0 < (p i * p k) * (p j * p j) := by rw [show (p i * p k) * (p j * p j) = (p i * p j) * (p j * p k) by ring]; exact mul_pos r a
      exact (pos_left this (mul_self_nonneg _)).le
    by_cases r : 0 < p i * p j
    · exact Or.inl (fin a r)
    · right
      refine fin c ?_
      by_contra r'
      exact absurd l (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 r) (not_lt.1 r')))

/-- Two vectors at a right angle, each in exactly one coordinate plane: it is the same plane. -/
theorem Side.same {h p : Fin 3 → ℝ} {i j : Fin 3} (s : Side h i) (s' : Side p j) (e : ∑ m, h m * p m = 0) : i = j := by
  by_contra ij
  obtain ⟨k, ik, jk⟩ := third_other i j
  rw [sum_perm ij ik jk, s.1, s'.1, zero_mul, mul_zero, zero_add, zero_add] at e
  exact mul_ne_zero (s.2 k ik.symm) (s'.2 k jk.symm) e

/-! ### Changes of sign of the frame -/

variable {V : Type} {x : V → E} {S : Set V} {f f' : Fin 3 → E} {F : Fin 3 → V} {v : V}

/-- The same axes, other orientations. -/
def Flip (f f' : Fin 3 → E) : Prop := ∃ e : Fin 3 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ i, f' i = e i • f i

theorem Flip.orthonormal (h : Flip f f') (hf : Orthonormal ℝ f) : Orthonormal ℝ f' := by
  obtain ⟨e, he, hf'⟩ := h
  have o := orthonormal_iff_ite.1 hf
  rw [orthonormal_iff_ite]
  intro i j
  rw [hf', hf', real_inner_smul_left, real_inner_smul_right, o]
  by_cases ij : i = j
  · subst ij; rw [ite_eq_left rfl]; rcases he i with k | k <;> rw [k] <;> norm_num
  · rw [ite_eq_right ij]; ring

theorem Flip.zero (h : Flip f f') (v : V) (i : Fin 3) : coord x f' v i = 0 ↔ coord x f v i = 0 := by
  obtain ⟨e, he, hf'⟩ := h
  unfold coord
  rw [hf', real_inner_smul_left, mul_eq_zero, or_iff_right (by rcases he i with k | k <;> rw [k] <;> norm_num)]

theorem Flip.side (h : Flip f f') (v : V) (i : Fin 3) (s : Side (coord x f v) i) : Side (coord x f' v) i :=
  ⟨(h.zero v i).2 s.1, fun j hj k => s.2 j hj ((h.zero v j).1 k)⟩

/-- An octant that contains a given ray. -/
theorem exists_flip (x : V → E) (f : Fin 3 → E) (v : V) : ∃ f', Flip f f' ∧ ∀ i, 0 ≤ coord x f' v i := by
  refine ⟨fun i => (if 0 ≤ coord x f v i then (1 : ℝ) else -1) • f i, ⟨_, fun i => by split_ifs <;> simp, fun i => rfl⟩, fun i => ?_⟩
  have : coord x (fun i => (if 0 ≤ coord x f v i then (1 : ℝ) else -1) • f i) v i = (if 0 ≤ coord x f v i then (1 : ℝ) else -1) * coord x f v i := real_inner_smul_left _ _ _
  rw [this]
  split_ifs with k
  · rw [one_mul]; exact k
  · linarith

/-- An octant that does not contain a given ray of a coordinate plane. -/
theorem exists_flip_out {i : Fin 3} (s : Side (coord x f v) i) : ∃ f', Flip f f' ∧ ¬Pos (coord x f' v) := by
  obtain ⟨j, k, ij, ik, jk, hm⟩ := others i
  have hj := s.2 j ij.symm; have hk := s.2 k ik.symm
  let r : ℝ := if 0 < coord x f v j * coord x f v k then -1 else 1
  refine ⟨fun m => (if m = j then r else 1) • f m, ⟨_, fun m => by simp only [r]; split_ifs <;> simp, fun m => rfl⟩, fun p => ?_⟩
  have c : ∀ m, coord x (fun m => (if m = j then r else (1 : ℝ)) • f m) v m = (if m = j then r else (1 : ℝ)) * coord x f v m := fun m => real_inner_smul_left _ _ _
  have := p.2 j k
  rw [c, c, ite_eq_left rfl, ite_eq_right jk.symm, one_mul] at this
  have n := mul_ne_zero hj hk
  simp only [r] at this
  split_ifs at this with l
  · linarith
  · exact n (le_antisymm (not_lt.1 l) (by linarith))

/-! ### The octant as a selection -/

section
variable (hx : IsKS x) (hf : Orthonormal ℝ f)
include hf

theorem dot (v w : V) : ⟪x v, x w⟫_ℝ = ∑ i, coord x f v i * coord x f w i := expand hf _ _

include hx
theorem coord_ne (v : V) : ∃ m, coord x f v m ≠ 0 := by
  by_contra k
  push Not at k
  refine hx.ne_zero v ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  rw [dot hf]; exact Finset.sum_eq_zero fun i _ => by rw [k, zero_mul]

/-- A base with a ray in exactly one coordinate plane is hit. -/
theorem base_hit {p q r : V} (hb : Base (orthGraph x) p q r) {i : Fin 3} (s : Side (coord x f p) i) : Pos (coord x f p) ∨ Pos (coord x f q) ∨ Pos (coord x f r) :=
  hit s (by rw [← dot hf]; exact hb.1.2) (by rw [← dot hf]; exact hb.2.1.2) (by rw [← dot hf]; exact hb.2.2.2) (coord_ne hx hf q) (coord_ne hx hf r)

/-- **The octant misses a base, and that base has no ray in exactly one coordinate plane.** -/
theorem octant_misses : ∃ p q r, Base (orthGraph x) p q r ∧ (¬Pos (coord x f p) ∧ ¬Pos (coord x f q) ∧ ¬Pos (coord x f r)) ∧
    ∀ w, (w = p ∨ w = q ∨ w = r) → ∀ i, ¬Side (coord x f w) i := by
  obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hx {v | Pos (coord x f v)} fun a ha b hb k => ha.oblique hb (by rw [← dot hf]; exact k.2)
  refine ⟨p, q, r, hb, ⟨hp, hq, hr⟩, ?_⟩
  rintro w (rfl | rfl | rfl) i s
  · rcases base_hit hx hf hb s with k | k | k
    exacts [hp k, hq k, hr k]
  · rcases base_hit hx hf ⟨hb.1.symm, hb.2.2, hb.2.1⟩ s with k | k | k
    exacts [hq k, hp k, hr k]
  · rcases base_hit hx hf ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ s with k | k | k
    exacts [hr k, hp k, hq k]

end

/-- The ray lies on the axis `m`. -/
def OnAxis (c : Fin 3 → ℝ) (m : Fin 3) : Prop := ∀ n, n ≠ m → c n = 0

/-- Nonnegative coordinates and not in the octant selection: on an axis. -/
theorem onAxis_of {c : Fin 3 → ℝ} (h : ∀ i, 0 ≤ c i) (n : ¬Pos c) : ∃ m, OnAxis c m := by
  by_contra k
  apply n
  refine ⟨?_, fun i j => mul_nonneg (h i) (h j)⟩
  unfold OnAxis at k
  push Not at k
  obtain ⟨a, -, ha⟩ := k 0
  obtain ⟨b, hb, hb'⟩ := k a
  exact ⟨a, b, hb.symm, ha, hb'⟩

theorem OnAxis.ne {c : Fin 3 → ℝ} {m : Fin 3} (h : OnAxis c m) (n : ∃ i, c i ≠ 0) : c m ≠ 0 := by
  obtain ⟨i, hi⟩ := n
  by_cases e : i = m
  · exact e ▸ hi
  · exact absurd (h i e) hi

theorem OnAxis.sum {c d : Fin 3 → ℝ} {m : Fin 3} (h : OnAxis c m) : ∑ i, c i * d i = c m * d m :=
  Finset.sum_eq_single m (fun i _ hi => by rw [h i hi, zero_mul]) (by simp)

/-- A right angle to a ray on the axis `m` means that the coordinate `m` is zero. -/
theorem OnAxis.adj (hx : IsKS x) (hf : Orthonormal ℝ f) {m : Fin 3} (h : OnAxis (coord x f v) m) (w : V) : ⟪x v, x w⟫_ℝ = 0 ↔ coord x f w m = 0 := by
  rw [dot hf, h.sum, mul_eq_zero, or_iff_right (h.ne (coord_ne hx hf v))]

/-- A ray with coordinate `m` zero is in the plane `m` only, or on another axis. -/
theorem side_or_axis {c : Fin 3 → ℝ} {m : Fin 3} (h : c m = 0) : Side c m ∨ ∃ n, n ≠ m ∧ OnAxis c n := by
  obtain ⟨j, k, ij, ik, jk, hm⟩ := others m
  by_cases a : c j = 0
  · exact Or.inr ⟨k, ik.symm, fun n hn => by rcases hm n with rfl | rfl | rfl; exacts [h, a, absurd rfl hn]⟩
  by_cases b : c k = 0
  · exact Or.inr ⟨j, ij.symm, fun n hn => by rcases hm n with rfl | rfl | rfl; exacts [h, absurd rfl hn, b]⟩
  · exact Or.inl ⟨h, fun n hn => by rcases hm n with rfl | rfl | rfl; exacts [absurd rfl hn, a, b]⟩

/-! ### The three planes are impossible -/

/-- **One missed base, one axis with a single blocker**: `S` cannot lie in the three coordinate planes of a frame. -/
theorem no_planes_single (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} {s : V} (hs : ∀ a, a ∈ blockers (orthGraph x) S (F i) ↔ a = s)
    (hf : Orthonormal ℝ f) (hp : ∀ v ∈ S, ∃ i, Side (coord x f v) i) : False := by
  have sq := square_of_ks hx
  -- the missed base of any octant is `F`, so `F i` is on an axis
  have miss : ∀ {f'}, Flip f f' → ¬Pos (coord x f' (F i)) := fun {f'} fl => by
    obtain ⟨p, q, r, hb, ⟨np, nq, nr⟩, ns⟩ := octant_misses hx (fl.orthonormal hf)
    have out : ∀ w, (w = p ∨ w = q ∨ w = r) → w ∉ S := fun w hw hS => by
      obtain ⟨m, hm⟩ := hp w hS; exact ns w hw m (fl.side w m hm)
    rcases h.met p q r hb with k | k | k | k
    · exact absurd k (out p (Or.inl rfl))
    · exact absurd k (out q (Or.inr (Or.inl rfl)))
    · exact absurd k (out r (Or.inr (Or.inr rfl)))
    · rcases k i with e | e | e <;> rw [e] <;> assumption
  obtain ⟨m, ax⟩ : ∃ m, OnAxis (coord x f (F i)) m := by
    obtain ⟨f', fl, nn⟩ := exists_flip x f (F i)
    obtain ⟨m, hm⟩ := onAxis_of nn (miss fl)
    exact ⟨m, fun n hn => (fl.zero _ n).1 (hm n hn)⟩
  obtain ⟨sS, sF⟩ := (hs s).2 rfl
  have s0 : coord x f s m = 0 := (ax.adj hx hf s).1 sF.2
  have ss : Side (coord x f s) m := by
    obtain ⟨n, hn⟩ := hp s sS
    by_cases e : m = n
    · exact e ▸ hn
    · exact absurd s0 (hn.2 m e)
  obtain ⟨f', fl, sout⟩ := exists_flip_out ss
  have hf' := fl.orthonormal hf
  have ax' : OnAxis (coord x f' (F i)) m := fun n hn => (fl.zero _ n).2 (ax n hn)
  -- the octant without the plane `m`, and the axis `F i`
  obtain ⟨p, q, r, hb, np, nq, nr⟩ := noColouring_of_ks hx ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i}) (by
    rintro a (ha | rfl) b (hb | rfl) k
    · exact ha.1.oblique hb.1 (by rw [← dot hf']; exact k.2)
    · exact ha.2 ((ax'.adj hx hf' a).1 k.symm.2)
    · exact hb.2 ((ax'.adj hx hf' b).1 k.2)
    · exact k.1 rfl)
  -- one lemma for the three places of the ray of `S`
  have go : ∀ {h p q : V}, Base (orthGraph x) h p q → h ∈ S → (h ∉ ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i} : Set V)) →
      p ∉ ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i} : Set V) → q ∉ ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i} : Set V) → False := fun {k p q} hb kS nk np nq => by
    obtain ⟨n, hn⟩ := hp k kS
    have hn' := fl.side k n hn
    have inplane : ∀ w, w ∉ ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i} : Set V) → Pos (coord x f' w) → Side (coord x f' w) m := fun w nw pw => by
      have z : coord x f' w m = 0 := by by_contra z; exact nw (Or.inl ⟨pw, z⟩)
      rcases side_or_axis z with k | ⟨l, -, hl⟩
      · exact k
      · obtain ⟨⟨a, b, ab, ha, hb⟩, -⟩ := pw
        have ea : a = l := by by_contra c; exact ha (hl a c)
        have eb : b = l := by by_contra c; exact hb (hl b c)
        exact absurd (ea.trans eb.symm) ab
    have single : ∀ w, w ∈ S → Side (coord x f' w) m → w = s := fun w wS hw => (hs w).1 ⟨wS, fun e => h.out i (e ▸ wS), (ax'.adj hx hf' w).2 hw.1⟩
    -- a member `p` of the octant in the plane `m`
    have fin : ∀ {p q : V}, Base (orthGraph x) k p q → p ∉ ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i} : Set V) → q ∉ ({v | Pos (coord x f' v) ∧ coord x f' v m ≠ 0} ∪ {F i} : Set V) →
        Pos (coord x f' p) → False := fun {p q} hb np nq pp => by
      have sp := inplane p np pp
      have e : n = m := hn'.same sp (by rw [← dot hf']; exact hb.1.2)
      subst e
      have a1 : (orthGraph x).Adj (F i) k := ⟨fun e => h.out i (e ▸ kS), (ax'.adj hx hf' k).2 hn'.1⟩
      have a2 : (orthGraph x).Adj (F i) p := ⟨fun e => np (Or.inr e.symm), (ax'.adj hx hf' p).2 sp.1⟩
      exact sq (F i) k q p (fun e => nq (Or.inr e.symm)) hb.1.ne a1 hb.2.1 hb.2.2.symm a2.symm
    rcases base_hit hx hf' hb hn' with c | c | c
    · exact sout (single k kS (inplane k nk c) ▸ c)
    · exact fin hb np nq c
    · exact fin (Base.swap hb) nq np c
  rcases h.met p q r hb with k | k | k | k
  · exact go hb k np nq nr
  · exact go ⟨hb.1.symm, hb.2.2, hb.2.1⟩ k nq np nr
  · exact go ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ k nr np nq
  · rcases k i with e | e | e
    exacts [np (Or.inr e.symm), nq (Or.inr e.symm), nr (Or.inr e.symm)]

/-- **Every ray in at least two bases**: after a deletion `S` cannot lie in the three coordinate planes of a frame. -/
theorem no_planes_deletion [Fintype V] (hx : IsKS x) (h2 : ∀ w, 2 ≤ mult (orthGraph x) w) (d : DeletionColouring (orthGraph x) S v) (hf : Orthonormal ℝ f)
    (hp : ∀ v ∈ S, ∃ i, Side (coord x f v) i) : False := by
  have sq := square_of_ks hx
  obtain ⟨f', fl, nn⟩ := exists_flip x f v
  have hf' := fl.orthonormal hf
  have hp' : ∀ v ∈ S, ∃ i, Side (coord x f' v) i := fun v hv => by obtain ⟨i, hi⟩ := hp v hv; exact ⟨i, fl.side v i hi⟩
  -- the base missed by an octant that contains `v` if possible: it goes through `v`, and all its rays are on axes
  have base : ∃ p q, Base (orthGraph x) v p q ∧ ¬Pos (coord x f' v) ∧ (∀ i, ¬Side (coord x f' p) i) ∧ ∀ i, ¬Side (coord x f' q) i := by
    obtain ⟨p, q, r, hb, ⟨np, nq, nr⟩, ns⟩ := octant_misses hx hf'
    have out : ∀ w, (w = p ∨ w = q ∨ w = r) → w ∉ S := fun w hw hS => by obtain ⟨m, hm⟩ := hp' w hS; exact ns w hw m hm
    have sp := ns p (Or.inl rfl); have sq := ns q (Or.inr (Or.inl rfl)); have sr := ns r (Or.inr (Or.inr rfl))
    by_cases pv : p = v; · subst pv; exact ⟨q, r, hb, np, sq, sr⟩
    by_cases qv : q = v; · subst qv; exact ⟨p, r, Base.rot hb, nq, sp, sr⟩
    by_cases rv : r = v; · subst rv; exact ⟨p, q, ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩, nr, sp, sq⟩
    rcases d.met p q r hb pv qv rv with k | k | k
    exacts [absurd k (out p (Or.inl rfl)), absurd k (out q (Or.inr (Or.inl rfl))), absurd k (out r (Or.inr (Or.inr rfl)))]
  obtain ⟨p, q, hb, nv, sp, sq'⟩ := base
  obtain ⟨m, ax⟩ := onAxis_of nn nv
  have adj : ∀ w, (orthGraph x).Adj v w → coord x f' w m = 0 := fun w k => (ax.adj hx hf' w).1 k.2
  obtain ⟨n, nm, axp⟩ := (side_or_axis (adj p hb.1)).resolve_left (sp m)
  obtain ⟨n', nm', axq⟩ := (side_or_axis (adj q hb.2.1)).resolve_left (sq' m)
  -- another base through `v`: both further rays in the plane `m` only
  obtain ⟨c, e, hb', ne⟩ := other_base (h2 v) hb
  obtain ⟨n1, n2, n3, n4⟩ := two_bases hx hb hb' ne
  have side : ∀ c, (orthGraph x).Adj v c → p ≠ c → q ≠ c → Side (coord x f' c) m := fun c vc pc qc => by
    refine (side_or_axis (adj c vc)).resolve_right fun ⟨l, lm, hl⟩ => ?_
    have pne := axp.ne (coord_ne hx hf' p); have qne := axq.ne (coord_ne hx hf' q)
    have nn' : n ≠ n' := fun e => mul_ne_zero pne qne (by have := hb.2.2.2; rw [dot hf', axp.sum, e] at this; rw [← e] at this ⊢; exact this)
    by_cases ln : l = n
    · -- `c` and `p` are both at right angles to `v` and `q`
      have a : (orthGraph x).Adj q c := ⟨qc, (axq.adj hx hf' c).2 (hl n' (by rw [ln]; exact nn'.symm))⟩
      exact sq v p q c hb.2.1.ne pc hb.1 hb.2.2 a vc.symm
    · have a : (orthGraph x).Adj p c := ⟨pc, (axp.adj hx hf' c).2 (hl n (Ne.symm ln))⟩
      exact sq v q p c hb.1.ne qc hb.2.1 hb.2.2.symm a vc.symm
  have sc := side c hb'.1 n1 n3
  have se := side e hb'.2.1 n2 n4
  -- one of the two is not in `S`; its second base would miss `S` and avoid `v`
  have go : ∀ {c e : V}, Base (orthGraph x) v c e → Side (coord x f' c) m → c ∉ S → False := fun {c e} hb sc cS => by
    have hc : Base (orthGraph x) c v e := ⟨hb.1.symm, hb.2.2, hb.2.1⟩
    obtain ⟨y, z, h', ne⟩ := other_base (h2 c) hc
    obtain ⟨k1, k2, k3, k4⟩ := two_bases hx hc h' ne
    have no : ∀ y, (orthGraph x).Adj c y → v ≠ y → e ≠ y → y ∉ S := fun y cy vy ey yS => by
      obtain ⟨l, hl⟩ := hp' y yS
      have : m = l := sc.same hl (by rw [← dot hf']; exact cy.2)
      subst this
      have a : (orthGraph x).Adj v y := ⟨vy, (ax.adj hx hf' y).2 hl.1⟩
      exact sq c e v y hb.1.ne.symm ey hb.2.2 hb.2.1.symm a cy.symm
    rcases d.met c y z h' hb.1.ne.symm k1.symm k2.symm with k | k | k
    exacts [cS k, no y h'.1 k1 k3 k, no z h'.2.1 k2 k4 k]
  by_cases cS : c ∈ S
  · exact go (Base.swap hb') se fun eS => d.indep c cS e eS hb'.2.2
  · exact go hb' sc cS

/-! ### `E = L` -/

theorem sign_eq_of {L : Subfield ℝ} (h : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, t x p q r ∈ L) : signField L x S = L := by
  refine le_antisymm (Subfield.closure_le.2 ?_) le_signField
  rintro r (hr | ⟨a, ha, b, hb, c, hc, rfl⟩)
  · exact hr
  · rw [tri_eq]; exact h a ha b hb c hc

/-- **One missed base, one axis with a single blocker: no sign is lost.** -/
theorem sign_eq_single {L : Subfield ℝ} (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hL : partField x S ≤ L) {i : Fin 3} {s : V}
    (hs : ∀ a, a ∈ blockers (orthGraph x) S (F i) ↔ a = s) : signField L x S = L := by
  obtain ⟨a, b, m, -, -⟩ := exact_product hx h hs
  refine sign_eq_of ?_
  by_contra k
  obtain ⟨f, hf, hp⟩ := three_planes (selection_of_indep hx h.indep) hL m k
  exact no_planes_single hx h hs hf hp

/-- **Every ray in at least two bases: no sign is lost** after a deletion. -/
theorem sign_eq_deletion [Fintype V] {L : Subfield ℝ} (hx : IsKS x) (h2 : ∀ w, 2 ≤ mult (orthGraph x) w) (d : DeletionColouring (orthGraph x) S v) (hL : partField x S ≤ L)
    {s a b : V} (m : Middle x S s a b) : signField L x S = L := by
  refine sign_eq_of ?_
  by_contra k
  obtain ⟨f, hf, hp⟩ := three_planes (selection_of_indep hx d.indep) hL m k
  exact no_planes_deletion hx h2 d hf hp

end SignField
