import FrameRings.Links

/-! # The graph lemma of section 3

`exists_consistent`: three slots, connected, no cut point; if no simple cycle acts as a three-cycle, one slot can be
chosen at every point consistently.  The graph need not be finite. -/

open SimpleGraph

namespace FrameRings

variable {W S : Type*} {H : SimpleGraph W} {σ : Links H S} {s : W → S} {a b c : W}
  {M N : Equiv.Perm S → Prop}

theorem not_movesAll {π : Equiv.Perm S} : ¬MovesAll π ↔ ∃ i, π i = i := by simp [MovesAll]

/-! ### Transport along walks -/

@[simp] theorem along_nil : σ.along (Walk.nil : H.Walk a a) = 1 := rfl

@[simp] theorem along_cons (h : H.Adj a b) (p : H.Walk b c) : σ.along (.cons h p) = σ.along p * σ.map a b := rfl

@[simp] theorem along_append (p : H.Walk a b) (q : H.Walk b c) : σ.along (p.append q) = σ.along q * σ.along p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_assoc]

@[simp] theorem along_reverse (p : H.Walk a b) : σ.along p.reverse = (σ.along p)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, σ.inv _ _ h]

/-- The choice `s` is consistent on the links of the walk `p`. -/
def Fits (σ : Links H S) (s : W → S) (p : H.Walk a b) : Prop := ∀ x y, s(x, y) ∈ p.edges → σ.map x y (s x) = s y

theorem Fits.along {p : H.Walk a b} (h : Fits σ s p) : σ.along p (s a) = s b := by
  induction p with
  | nil => rfl
  | cons hh p ih =>
    rw [along_cons, Equiv.Perm.mul_apply, h _ _ (by simp)]
    exact ih fun x y hxy => h x y (by simp [hxy])

theorem Consistent.fits (h : Consistent σ s) (p : H.Walk a b) : Fits σ s p :=
  fun _ _ hxy => h _ _ (p.adj_of_mem_edges hxy)

theorem Fits.append {p : H.Walk a b} {q : H.Walk b c} (hp : Fits σ s p) (hq : Fits σ s q) : Fits σ s (p.append q) := by
  intro x y h
  rw [Walk.edges_append, List.mem_append] at h
  exact h.elim (hp x y) (hq x y)

theorem Fits.left {p : H.Walk a b} {q : H.Walk b c} (h : Fits σ s (p.append q)) : Fits σ s p :=
  fun x y e => h x y (by simp [e])

theorem Fits.right {p : H.Walk a b} {q : H.Walk b c} (h : Fits σ s (p.append q)) : Fits σ s q :=
  fun x y e => h x y (by simp [e])

theorem Fits.reverse {p : H.Walk a b} (h : Fits σ s p) : Fits σ s p.reverse :=
  fun x y e => h x y (by simpa using e)

/-! ### Paths -/

theorem isPath_append {p : H.Walk a b} {q : H.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ z ∈ p.support, z ∈ q.support → z = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun z h1 h2 => ?_⟩
  have := h z h1 (List.mem_of_mem_tail h2)
  subst this
  have h3 := hq.support_nodup
  rw [← Walk.cons_tail_support] at h3
  exact (List.nodup_cons.1 h3).1 h2

/-- Two paths that meet only at their ends differ by the transport of a simple cycle (or not at all). -/
theorem compare_paths {M : Equiv.Perm S → Prop} (M1 : M 1) (hno : ∀ a (c : H.Walk a a), c.IsCycle → M (σ.along c))
    {p q : H.Walk a b} (hp : p.IsPath) (hq : q.IsPath) (hab : a ≠ b)
    (h : ∀ z ∈ p.support, z ∈ q.support → z = a ∨ z = b) : M ((σ.along q)⁻¹ * σ.along p) := by
  by_cases h1 : 1 < p.length ∨ 1 < q.length
  · have hc : (p.append q.reverse).IsCycle := by
      refine hp.isCycle_append hq.reverse (fun z h2 h3 => ?_) (by simpa using h1)
      have na : ∀ {a b : W} {p : H.Walk a b}, p.IsPath → a ∉ p.support.tail := by
        intro a b p hp h'
        have h3 := hp.support_nodup
        rw [← Walk.cons_tail_support] at h3
        exact (List.nodup_cons.1 h3).1 h'
      rcases h z (List.mem_of_mem_tail h2) (by simpa using List.mem_of_mem_tail h3) with rfl | rfl
      exacts [na hp h2, na hq.reverse h3]
    simpa using hno _ _ hc
  · push Not at h1
    have key : ∀ {p : H.Walk a b}, p.length ≤ 1 → ∃ k : H.Adj a b, p = k.toWalk := by
      intro p hp
      cases p with
      | nil => exact absurd rfl hab
      | cons k r =>
        cases r with
        | nil => exact ⟨k, rfl⟩
        | cons k' r => simp at hp
    obtain ⟨k, rfl⟩ := key h1.1
    obtain ⟨k', rfl⟩ := key h1.2
    rwa [inv_mul_cancel]

/-! ### If every simple cycle acts trivially -/

/-- **Splitting at repeated points**: if all simple cycles act as the identity, a walk acts as the path inside it. -/
theorem along_bypass [DecidableEq W] (hid : ∀ a (c : H.Walk a a), c.IsCycle → σ.along c = 1) (p : H.Walk a b) :
    σ.along p.bypass = σ.along p := by
  induction p with
  | nil => rfl
  | @cons u w b h p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · have hq := (p.bypass_isPath).takeUntil hs
      have e1 : σ.along (Walk.cons h (p.bypass.takeUntil u hs)) = 1 := by
        by_cases he : s(u, w) ∈ (p.bypass.takeUntil u hs).edges
        · rw [Sym2.eq_swap] at he
          rw [hq.eq_adj_toWalk_of_mem_edges he]
          simp [σ.inv _ _ h]
        · exact hid _ _ ((Walk.cons_isCycle_iff _ _).2 ⟨hq, he⟩)
      have e2 := congrArg σ.along (p.bypass.take_spec hs)
      rw [along_append, ih] at e2
      rw [along_cons] at e1
      rw [along_cons, ← e2, mul_assoc, e1, mul_one]
    · rw [along_cons, along_cons, ih]

theorem closed_trivial (hid : ∀ a (c : H.Walk a a), c.IsCycle → σ.along c = 1) (p : H.Walk a a) : σ.along p = 1 := by
  classical
  rw [← along_bypass hid p, (Walk.isPath_iff_nil.1 p.bypass_isPath).eq_nil, along_nil]

/-- If all simple cycles act as the identity, any slot at any point extends to a consistent choice. -/
theorem consistent_of_trivial (hc : H.Preconnected) (hid : ∀ a (c : H.Walk a a), c.IsCycle → σ.along c = 1) (a : W)
    (i : S) : ∃ s, Consistent σ s ∧ s a = i := by
  have w : ∀ b, H.Walk a b := fun b => (hc a b).some
  have key : ∀ b (p q : H.Walk a b), σ.along p = σ.along q := fun b p q => by
    have := closed_trivial hid (p.append q.reverse)
    rw [along_append, along_reverse, inv_mul_eq_one] at this
    exact this.symm
  refine ⟨fun b => σ.along (w b) i, fun b c h => ?_, ?_⟩
  · have := key c ((w b).append h.toWalk) (w c)
    rw [along_append] at this
    show _ = σ.along (w c) i
    rw [← this]; simp
  · show σ.along (w a) i = i
    rw [closed_trivial hid]; rfl

/-! ### Choices along a path -/

/-- A slot at the start of a path is carried along it; the other points keep their slots. -/
theorem carry {p : H.Walk a b} (hp : p.IsPath) (i : S) (s₀ : W → S) :
    ∃ s, s a = i ∧ Fits σ s p ∧ ∀ z ∉ p.support, s z = s₀ z := by
  classical
  induction p generalizing i with
  | @nil u => exact ⟨Function.update s₀ u i, by simp, fun x y h => by simp at h, fun z hz => by
      simp at hz; simp [hz]⟩
  | @cons u w b h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨s, h1, h2, h3⟩ := ih hp.1 (σ.map u w i)
    have hw : w ≠ u := h.ne'
    refine ⟨Function.update s u i, by simp, fun x y e => ?_, fun z hz => ?_⟩
    · rw [Walk.edges_cons, List.mem_cons] at e
      rcases e with e | e
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hw, h1]
        · simp [hw, h1, σ.inv _ _ h]
      · have hx : x ≠ u := by rintro rfl; exact hp.2 (p.fst_mem_support_of_mem_edges e)
        have hy : y ≠ u := by rintro rfl; exact hp.2 (p.snd_mem_support_of_mem_edges e)
        simpa [hx, hy] using h2 x y e
    · simp only [Walk.support_cons, List.mem_cons, not_or] at hz
      simp [hz.1, h3 z hz.2]

/-! ### Two ways between any two points -/

/-- What the proof uses about the permutations.  `M` is what is assumed of simple cycles, `N` (not the identity) is kept
for the comparison of two paths.  For three slots: `M` is "some slot is fixed" and `N` is "not the identity" (`rule3`).
For any number of slots: `M` is "the identity or a swap", `N` is "a swap" (`rule_swap`). -/
structure Rule (M N : Equiv.Perm S → Prop) : Prop where
  one : M 1
  start : ∀ π, M π → π ≠ 1 → N π
  conj : ∀ π τ, N π → N (τ⁻¹ * π * τ)
  inv : ∀ π, N π → N π⁻¹
  step : ∀ (P Q R : Equiv.Perm S) (x : S), N (Q⁻¹ * P) → P x = Q x → M (R⁻¹ * P) → M (R⁻¹ * Q) → R x = P x

/-- Inside the set `A` there are two paths from `a` to `b`, both consistent with `s`, whose transports differ by a
permutation with `N`. -/
def TwoWays (N : Equiv.Perm S → Prop) (σ : Links H S) (s : W → S) (A : Set W) (a b : W) : Prop :=
  ∃ p q : H.Walk a b, p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧
    Fits σ s p ∧ Fits σ s q ∧ N ((σ.along q)⁻¹ * σ.along p)

theorem TwoWays.symm (hR : Rule M N) {A : Set W} (h : TwoWays N σ s A a b) : TwoWays N σ s A b a := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨p.reverse, q.reverse, h1.reverse, h2.reverse, by simpa using h3, by simpa using h4, h5.reverse, h6.reverse,
    by simpa [mul_assoc] using hR.conj _ (σ.along p)⁻¹ (hR.inv _ h7)⟩

/-- Any two different points of `A` are joined in two ways. -/
def Good (N : Equiv.Perm S → Prop) (σ : Links H S) (s : W → S) (A : Set W) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → TwoWays N σ s A a b

/-- The parity argument for three slots: `P ≠ Q` agree at `x`, and `R` differs from neither by a three-cycle. -/
theorem parity : ∀ (P Q R : Equiv.Perm (Fin 3)) (x : Fin 3), Q⁻¹ * P ≠ 1 → P x = Q x → (∃ i, (R⁻¹ * P) i = i) →
    (∃ i, (R⁻¹ * Q) i = i) → R x = P x := by decide +kernel

/-- Three slots: every simple cycle fixes a slot. -/
theorem rule3 : Rule (S := Fin 3) (fun π => ¬MovesAll π) (fun π => π ≠ 1) where
  one := fun h => h 0 rfl
  start := fun _ _ h => h
  conj := fun π τ h e => h (by
    have : τ * (τ⁻¹ * π * τ) * τ⁻¹ = π := by group
    rw [← this, e]; group)
  inv := fun _ h => inv_ne_one.2 h
  step := fun P Q R x h1 h2 h3 h4 => parity P Q R x h1 h2 (not_movesAll.1 h3) (not_movesAll.1 h4)

/-- Any number of slots: every simple cycle is the identity or a swap. -/
theorem rule_swap [Fintype S] [DecidableEq S] : Rule (S := S) (fun π => π = 1 ∨ π.IsSwap) fun π => π.IsSwap where
  one := Or.inl rfl
  start := fun _ h h' => h.resolve_left h'
  conj := by
    rintro π τ ⟨a, b, hab, rfl⟩
    exact ⟨τ⁻¹ a, τ⁻¹ b, fun e => hab (τ⁻¹.injective e), by rw [Equiv.swap_apply_apply]; simp⟩
  inv := by rintro π ⟨a, b, hab, rfl⟩; exact ⟨a, b, hab, by simp⟩
  step := by
    intro P Q R x h1 h2 h3 h4
    rcases h3 with h3 | h3
    · rw [inv_mul_eq_one.1 h3]
    rcases h4 with h4 | h4
    · rw [h2, inv_mul_eq_one.1 h4]
    · exfalso
      have s1 := h1.sign_eq
      have e : Q⁻¹ * P = (R⁻¹ * Q)⁻¹ * (R⁻¹ * P) := by group
      rw [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, h3.sign_eq, h4.sign_eq] at s1
      exact absurd s1 (by decide)

/-- **A new path between old points respects the choice.** -/
theorem TwoWays.new_path (hR : Rule M N) {A : Set W} (h : TwoWays N σ s A a b) (hab : a ≠ b)
    (hno : ∀ a (c : H.Walk a a), c.IsCycle → M (σ.along c)) {r : H.Walk a b} (hr : r.IsPath)
    (hA : ∀ z ∈ r.support, z ∈ A → z = a ∨ z = b) : σ.along r (s a) = s b := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [hR.step _ _ (σ.along r) (s a) h7 (h5.along.trans h6.along.symm)
    (compare_paths hR.one hno h1 hr hab fun z hz hz' => hA z hz' (h3 z hz))
    (compare_paths hR.one hno h2 hr hab fun z hz hz' => hA z hz' (h4 z hz)), h5.along]

/-- Two ways between `a` and `b` in `A`, with a leg at either end that meets `A` only there. -/
theorem TwoWays.legs (hR : Rule M N) {A B : Set W} (h : TwoWays N σ s A a b) (hAB : A ⊆ B) {x y : W} {l : H.Walk x a} {r : H.Walk b y}
    (hl : l.IsPath) (hr : r.IsPath) (lB : ∀ z ∈ l.support, z ∈ B) (rB : ∀ z ∈ r.support, z ∈ B)
    (lA : ∀ z ∈ l.support, z ∈ A → z = a) (rA : ∀ z ∈ r.support, z ∈ A → z = b)
    (lr : ∀ z ∈ l.support, z ∉ r.support) (fl : Fits σ s l) (fr : Fits σ s r) : TwoWays N σ s B x y := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have key : ∀ {p : H.Walk a b}, p.IsPath → (∀ z ∈ p.support, z ∈ A) → ((l.append p).append r).IsPath ∧
      ∀ z ∈ ((l.append p).append r).support, z ∈ B := by
    intro p hp hA
    refine ⟨isPath_append (isPath_append hl hp fun z hz hz' => lA z hz (hA z hz')) hr fun z hz hz' => ?_, fun z hz => ?_⟩
    · rcases (Walk.mem_support_append_iff _ _).1 hz with k | k
      exacts [absurd hz' (lr z k), rA z hz' (hA z k)]
    · rcases (Walk.mem_support_append_iff _ _).1 hz with k | k
      · rcases (Walk.mem_support_append_iff _ _).1 k with k | k
        exacts [lB z k, hAB (hA z k)]
      · exact rB z k
  exact ⟨(l.append p).append r, (l.append q).append r, (key h1 h3).1, (key h2 h4).1, (key h1 h3).2, (key h2 h4).2,
    (fl.append h5).append fr, (fl.append h6).append fr, by simpa [mul_assoc] using hR.conj _ (σ.along l) h7⟩

/-- **Adding an ear.** -/
theorem Good.ear (hR : Rule M N) {A : Set W} (hG : Good N σ s A)
    (hno : ∀ a (c : H.Walk a a), c.IsCycle → M (σ.along c)) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    {r : H.Walk a b} (hr : r.IsPath) (hA : ∀ z ∈ r.support, z ∈ A → z = a ∨ z = b) :
    ∃ s', (∀ z ∈ A, s' z = s z) ∧ Good N σ s' (A ∪ {z | z ∈ r.support}) := by
  classical
  obtain ⟨s', h1, h2, h3⟩ := carry (σ := σ) hr (s a) s
  have hs : ∀ z ∈ A, s' z = s z := by
    intro z hz
    by_cases k : z ∈ r.support
    · rcases hA z k hz with rfl | rfl
      · exact h1
      · rw [← h2.along, h1]
        exact (hG a haA _ hbA hab).new_path hR hab hno hr hA
    · exact h3 z k
  have hG' : Good N σ s' A := by
    intro x hx y hy hxy
    obtain ⟨p, q, k1, k2, k3, k4, k5, k6, k7⟩ := hG x hx y hy hxy
    have f : ∀ {p : H.Walk x y}, (∀ z ∈ p.support, z ∈ A) → Fits σ s p → Fits σ s' p := fun {p} hp hf u v e => by
      rw [hs _ (hp _ (p.fst_mem_support_of_mem_edges e)), hs _ (hp _ (p.snd_mem_support_of_mem_edges e))]
      exact hf u v e
    exact ⟨p, q, k1, k2, k3, k4, f k3 k5, f k4 k6, k7⟩
  refine ⟨s', hs, ?_⟩
  set B : Set W := A ∪ {z | z ∈ r.support} with hB
  have hAB : A ⊆ B := Set.subset_union_left
  -- a new point `y` and an old point `x`
  have one : ∀ x ∈ A, ∀ y ∈ r.support, y ∉ A → TwoWays N σ s' B x y := by
    intro x hx y hy hyA
    obtain ⟨q, q', hq, hq', rfl⟩ := hr.mem_support_iff_exists_append.1 hy
    have qb : b ∉ q.support := fun k => by
      have := hr.ne_of_mem_support_of_append (x := b) (y := b) (fun e => hyA (e ▸ hbA)) k (Walk.end_mem_support _)
      exact this rfl
    have qa : a ∉ q'.support := fun k => by
      have := hr.ne_of_mem_support_of_append (x := a) (y := a) (fun e => hyA (e ▸ haA)) (Walk.start_mem_support _) k
      exact this rfl
    by_cases xa : x = a
    · subst xa
      refine (hG' x hx b hbA hab).legs hR hAB (l := .nil) (r := q'.reverse) Walk.IsPath.nil hq'.reverse ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa using hAB hx
      · intro z hz; exact Or.inr (by simp at hz; simp [hz])
      · simp
      · intro z hz hzA
        rcases hA z (by simp at hz; simp [hz]) hzA with rfl | rfl
        · exact absurd (by simpa using hz) qa
        · rfl
      · simpa using qa
      · intro u v e; simp at e
      · exact h2.right.reverse
    · refine (hG' x hx a haA xa).legs hR hAB (l := .nil) (r := q) Walk.IsPath.nil hq ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa using hAB hx
      · intro z hz; exact Or.inr (by simp [hz])
      · simp
      · intro z hz hzA
        rcases hA z (by simp [hz]) hzA with rfl | rfl
        · rfl
        · exact absurd hz qb
      · simp only [Walk.support_nil, List.mem_singleton, forall_eq]
        intro k
        rcases hA x (by simp [k]) hx with e | e
        · exact xa e
        · exact qb (e ▸ k)
      · intro u v e; simp at e
      · exact h2.left
  -- two new points, `x` before `y`
  have two : ∀ (x y : W) (q : H.Walk a x) (m : H.Walk x y) (q' : H.Walk y b), (q.append (m.append q')) = r → x ∉ A →
      y ∉ A → x ≠ y → TwoWays N σ s' B x y := by
    rintro x y q m q' rfl hxA hyA hxy
    have hq := hr.of_append_left
    have hm := hr.of_append_right
    have hq' := hm.of_append_right
    have qb : b ∉ q.support := fun k =>
      hr.ne_of_mem_support_of_append (x := b) (y := b) (fun e => hxA (e ▸ hbA)) k (Walk.end_mem_support _) rfl
    have qa : a ∉ q'.support := fun k =>
      hr.ne_of_mem_support_of_append (x := a) (y := a) (fun e => hxA (e ▸ haA)) (Walk.start_mem_support _)
        (by simp [k]) rfl
    refine (hG' a haA b hbA hab).legs hR hAB (l := q.reverse) (r := q'.reverse) hq.reverse hq'.reverse ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz; exact Or.inr (by simp at hz; simp [hz])
    · intro z hz; exact Or.inr (by simp at hz; simp [hz])
    · intro z hz hzA
      simp only [Walk.support_reverse, List.mem_reverse] at hz
      rcases hA z (by simp [hz]) hzA with rfl | rfl
      · rfl
      · exact absurd hz qb
    · intro z hz hzA
      simp only [Walk.support_reverse, List.mem_reverse] at hz
      rcases hA z (by simp [hz]) hzA with rfl | rfl
      · exact absurd hz qa
      · rfl
    · intro z hz hz'
      simp only [Walk.support_reverse, List.mem_reverse] at hz hz'
      by_cases zx : z = x
      · subst zx
        exact hm.ne_of_mem_support_of_append (x := z) (y := z) hxy (Walk.start_mem_support _) hz' rfl
      · exact hr.ne_of_mem_support_of_append (x := z) (y := z) zx hz (by simp [hz']) rfl
    · exact h2.left.reverse
    · exact h2.right.right.reverse
  intro x hx y hy hxy
  by_cases xA : x ∈ A
  · by_cases yA : y ∈ A
    · obtain ⟨p, q, k1, k2, k3, k4, k⟩ := hG' x xA y yA hxy
      exact ⟨p, q, k1, k2, fun z hz => hAB (k3 z hz), fun z hz => hAB (k4 z hz), k⟩
    · exact one x xA y (hy.resolve_left yA) yA
  · by_cases yA : y ∈ A
    · exact (one y yA x (hx.resolve_left xA) xA).symm hR
    · have hx := hx.resolve_left xA
      have hy := hy.resolve_left yA
      obtain ⟨q, q', -, -, e⟩ := hr.mem_support_iff_exists_append.1 hx
      have hy' : y ∈ q.support ∨ y ∈ q'.support := by
        have : y ∈ r.support := hy
        rwa [e, Walk.mem_support_append_iff] at this
      rcases hy' with k | k
      · obtain ⟨m, m', e'⟩ := Walk.mem_support_iff_exists_append.1 k
        exact (two y x m m' q' (by rw [e, e', Walk.append_assoc]) yA xA hxy.symm).symm hR
      · obtain ⟨m, m', e'⟩ := Walk.mem_support_iff_exists_append.1 k
        exact two x y q m m' (by rw [e, e']) xA yA hxy

/-! ### Finding an ear -/

/-- The first point of `A` on a walk. -/
theorem first_hit {A : Set W} (p : H.Walk a b) (hb : b ∈ A) :
    ∃ (z : W) (q : H.Walk a z), z ∈ A ∧ q.IsPath ∧ (∀ y ∈ q.support, y ∈ p.support) ∧ ∀ y ∈ q.support, y ∈ A → y = z := by
  classical
  induction p with
  | nil => exact ⟨_, .nil, hb, Walk.IsPath.nil, by simp, by simp⟩
  | @cons u w b h p ih =>
    by_cases hu : u ∈ A
    · exact ⟨u, .nil, hu, Walk.IsPath.nil, by simp, by simp⟩
    · obtain ⟨z, q, h1, -, h3, h4⟩ := ih hb
      refine ⟨z, (Walk.cons h q).bypass, h1, Walk.bypass_isPath _, fun y hy => ?_, fun y hy hyA => ?_⟩
      · have := Walk.support_bypass_subset_support _ hy
        simp only [Walk.support_cons, List.mem_cons] at this ⊢
        exact this.imp_right (h3 y)
      · have := Walk.support_bypass_subset_support _ hy
        simp only [Walk.support_cons, List.mem_cons] at this
        rcases this with rfl | this
        exacts [absurd hyA hu, h4 y this hyA]

/-- Without a cut point, two points different from `v` are joined by a walk that avoids `v`. -/
theorem NoCut.avoid (h2 : NoCut H) {v : W} (ha : a ≠ v) (hb : b ≠ v) : ∃ p : H.Walk a b, v ∉ p.support := by
  obtain ⟨p⟩ := h2 v ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨p.map (⟨Subtype.val, fun h => h⟩ : H.comap (Subtype.val : {w // w ≠ v} → W) →g H), fun h => ?_⟩
  rw [Walk.support_map, List.mem_map] at h
  obtain ⟨z, -, hz⟩ := h
  exact z.2 hz

/-- A walk that leaves a set has a link that leaves it. -/
theorem exists_leaving {A : Set W} (p : H.Walk a b) (ha : a ∈ A) (hb : b ∉ A) : ∃ u ∈ A, ∃ w ∉ A, H.Adj u w := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u w b h p ih =>
    by_cases hw : w ∈ A
    exacts [ih hw hb, ⟨u, ha, w, hw, h⟩]

theorem exists_ear (hc : H.Preconnected) (h2 : NoCut H) {A : Set W} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hc' : c ∉ A) : ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ ∃ r : H.Walk u w, r.IsPath ∧ (∀ z ∈ r.support, z ∈ A → z = u ∨ z = w) ∧
      ∃ z ∈ r.support, z ∉ A := by
  obtain ⟨u, hu, w, hw, huw⟩ := exists_leaving (hc a c).some ha hc'
  obtain ⟨d, hd, hdu⟩ : ∃ d ∈ A, d ≠ u := by
    by_cases k : a = u
    exacts [⟨b, hb, fun e => hab (k.trans e.symm)⟩, ⟨a, ha, k⟩]
  obtain ⟨p, hp⟩ := h2.avoid (v := u) (a := w) (b := d) huw.ne' hdu
  obtain ⟨z, q, h1, h2, h3, h4⟩ := first_hit p hd
  have hq : u ∉ q.support := fun k => hp (h3 u k)
  refine ⟨u, hu, z, h1, fun e => hq (by rw [e]; exact Walk.end_mem_support _), .cons huw q,
    (Walk.cons_isPath_iff _ _).2 ⟨h2, hq⟩, fun y hy hyA => ?_, w, by simp, hw⟩
  simp only [Walk.support_cons, List.mem_cons] at hy
  exact hy.imp_right fun k => h4 y k hyA

/-! ### The first cycle -/

/-- A simple cycle that does not act as the identity: any slot fixed by it gives a choice on its points, and these are
joined in two ways. -/
theorem good_of_cycle (hR : Rule M N) {p : H.Walk a a} (hp : p.IsCycle) (h1 : N (σ.along p)) {i : S}
    (hi : σ.along p i = i) : ∃ s, s a = i ∧ Good N σ s {z | z ∈ p.support} := by
  classical
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ w _ h p =>
    rw [Walk.cons_isCycle_iff] at hp
    obtain ⟨s, k1, k2, -⟩ := carry (σ := σ) hp.1 (σ.map a w i) fun _ => i
    have sa : s a = i := by rw [← k2.along, k1]; exact hi
    have fe : Fits σ s h.symm.toWalk := by
      intro x y e
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at e
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [k1, sa, σ.inv _ _ h]; simp
      · rw [k1, sa]
    refine ⟨s, sa, ?_⟩
    -- `x` before `y` on the path `p`
    have key : ∀ (x y : W) (q : H.Walk w x) (m : H.Walk x y) (q' : H.Walk y a), q.append (m.append q') = p → x ≠ y →
        TwoWays N σ s {z | z ∈ (Walk.cons h p).support} x y := by
      rintro x y q m q' rfl hxy
      have hr := hp.1
      have hm := hr.of_append_right
      refine ⟨m, (q.reverse.append h.symm.toWalk).append q'.reverse, hm.of_append_left, ?_, ?_, ?_, k2.right.left,
        (k2.left.reverse.append fe).append k2.right.right.reverse, ?_⟩
      · have dis : ∀ z ∈ q.support, z ∉ q'.support := by
          intro z hz hz'
          by_cases zx : z = x
          · subst zx
            exact hm.ne_of_mem_support_of_append (x := z) (y := z) hxy (Walk.start_mem_support _) hz' rfl
          · exact hr.ne_of_mem_support_of_append (x := z) (y := z) zx hz (by simp [hz']) rfl
        refine isPath_append (isPath_append hr.of_append_left.reverse (Walk.IsPath.of_adj h.symm) ?_)
          hm.of_append_right.reverse ?_
        · intro z hz hz'
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
            Walk.support_reverse, List.mem_reverse] at hz hz'
          rcases hz' with rfl | rfl
          · rfl
          · exact absurd (Walk.end_mem_support _) (dis _ hz)
        · intro z hz hz'
          simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, Walk.support_reverse, List.mem_reverse] at hz hz'
          rcases hz with hz | rfl | rfl
          · exact absurd hz' (dis z hz)
          · exact absurd hz' (dis _ (Walk.start_mem_support _))
          · rfl
      · intro z hz; simp [hz]
      · intro z hz
        simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, Walk.support_reverse, List.mem_reverse] at hz
        simp only [Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
        rcases hz with (hz | rfl | rfl) | hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inl (Walk.start_mem_support _))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hz))
      · have := hR.conj _ (σ.along q * σ.map a w)⁻¹ h1
        simpa [mul_assoc, σ.inv _ _ h] using this
    have mem : ∀ x, x ∈ (Walk.cons h p).support → x ∈ p.support := by
      intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      exacts [Walk.end_mem_support _, hx]
    intro x hx y hy hxy
    obtain ⟨q, q', e⟩ := Walk.mem_support_iff_exists_append.1 (mem x hx)
    have hy' : y ∈ q.support ∨ y ∈ q'.support := by
      have := mem y hy
      rwa [e, Walk.mem_support_append_iff] at this
    rcases hy' with k | k
    · obtain ⟨m, m', e'⟩ := Walk.mem_support_iff_exists_append.1 k
      exact (key y x m m' q' (by rw [e, e', Walk.append_assoc]) hxy.symm).symm hR
    · obtain ⟨m, m', e'⟩ := Walk.mem_support_iff_exists_append.1 k
      exact key x y q m m' (by rw [e, e']) hxy

/-! ### The lemma -/

/-- A largest set of points with a good choice (Zorn's lemma, so that infinite graphs are allowed). -/
theorem exists_maximal_good [Nonempty S] {A₀ : Set W} {s₀ : W → S} (h₀ : Good N σ s₀ A₀) :
    ∃ (A : Set W) (s : W → S), A₀ ⊆ A ∧ (∀ z ∈ A₀, s z = s₀ z) ∧ Good N σ s A ∧
      ∀ (B : Set W) (t : W → S), Good N σ t B → A ⊆ B → (∀ z ∈ A, t z = s z) → B ⊆ A := by
  classical
  let r : Set W × (W → S) → Set W × (W → S) → Prop := fun p q => p.1 ⊆ q.1 ∧ ∀ z ∈ p.1, q.2 z = p.2 z
  let P : Set (Set W × (W → S)) := {p | A₀ ⊆ p.1 ∧ (∀ z ∈ A₀, p.2 z = s₀ z) ∧ Good N σ p.2 p.1}
  have rt : ∀ {a b c}, r a b → r b c → r a c := fun h k => ⟨h.1.trans k.1, fun z hz => (k.2 z (h.1 hz)).trans (h.2 z hz)⟩
  suffices hch : ∀ c : Set P, IsChain (fun p q : P => r p.1 q.1) c → ∃ u : P, ∀ p ∈ c, r p.1 u.1 by
    obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := fun p q : P => r p.1 q.1) hch rt
    exact ⟨m.1.1, m.1.2, m.2.1, m.2.2.1, m.2.2.2, fun B t hB hAB ht => (hm ⟨(B, t), m.2.1.trans hAB,
      fun z hz => (ht z (m.2.1 hz)).trans (m.2.2.1 z hz), hB⟩ ⟨hAB, ht⟩).1⟩
  intro c hc
  rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨⟨(A₀, s₀), subset_rfl, fun _ _ => rfl, h₀⟩, by simp⟩
  -- the union of a chain
  let A : Set W := {z | ∃ p ∈ c, z ∈ p.1.1}
  let s : W → S := fun z => if h : ∃ p ∈ c, z ∈ p.1.1 then h.choose.1.2 z else Classical.arbitrary S
  have comp : ∀ p ∈ c, ∀ q ∈ c, r p.1 q.1 ∨ r q.1 p.1 := fun p hp q hq => by
    by_cases e : p = q
    · subst e; exact Or.inl ⟨subset_rfl, fun _ _ => rfl⟩
    · exact hc hp hq e
  have hs : ∀ p ∈ c, ∀ z ∈ p.1.1, s z = p.1.2 z := by
    intro p hp z hz
    have h : ∃ p ∈ c, z ∈ p.1.1 := ⟨p, hp, hz⟩
    have e : s z = h.choose.1.2 z := dite_eq_left h
    rw [e]
    rcases comp _ h.choose_spec.1 p hp with k | k
    exacts [(k.2 z h.choose_spec.2).symm, k.2 z hz]
  refine ⟨⟨(A, s), fun z hz => ⟨p₀, hp₀, p₀.2.1 hz⟩,
    fun z hz => (hs p₀ hp₀ z (p₀.2.1 hz)).trans (p₀.2.2.1 z hz), ?_⟩, fun p hp => ⟨fun z hz => ⟨p, hp, hz⟩, hs p hp⟩⟩
  rintro x ⟨p, hp, hx⟩ y ⟨q, hq, hy⟩ hxy
  obtain ⟨t, ht, hx, hy⟩ : ∃ t ∈ c, x ∈ t.1.1 ∧ y ∈ t.1.1 := by
    rcases comp p hp q hq with k | k
    exacts [⟨q, hq, k.1 hx, hy⟩, ⟨p, hp, hx, k.1 hy⟩]
  obtain ⟨u, v, k1, k2, k3, k4, k5, k6, k7⟩ := t.2.2.2 x hx y hy hxy
  have f : ∀ {p : H.Walk x y}, (∀ z ∈ p.support, z ∈ t.1.1) → Fits σ t.1.2 p → Fits σ s p := fun {p} hp hf u v e => by
    rw [hs t ht _ (hp _ (p.fst_mem_support_of_mem_edges e)), hs t ht _ (hp _ (p.snd_mem_support_of_mem_edges e))]
    exact hf u v e
  exact ⟨u, v, k1, k2, fun z hz => ⟨t, ht, k3 z hz⟩, fun z hz => ⟨t, ht, k4 z hz⟩, f k3 k5, f k4 k6, k7⟩

/-- **The general form.**  One simple cycle `p` at `a` that is not the identity, and a slot `i` that it fixes: there is a
consistent choice on the whole graph with slot `i` at `a`. -/
theorem extend_fixed (hR : Rule M N) (hc : H.Preconnected) (h2 : NoCut H)
    (hno : ∀ a (c : H.Walk a a), c.IsCycle → M (σ.along c)) {p : H.Walk a a} (hp : p.IsCycle) (h1 : σ.along p ≠ 1) {i : S}
    (hi : σ.along p i = i) : ∃ s, Consistent σ s ∧ s a = i := by
  have : Nonempty S := ⟨i⟩
  obtain ⟨s₀, hs₀, h₀⟩ := good_of_cycle hR hp (hR.start _ (hno a p hp) h1) hi
  obtain ⟨A, s, hA, hs, hG, hmax⟩ := exists_maximal_good h₀
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ A, a ≠ b := by
    cases p with
    | nil => exact absurd rfl h1
    | cons h p => exact ⟨_, hA (by simp), h.ne⟩
  have ha : a ∈ A := hA (by simp)
  have all : ∀ z, z ∈ A := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc'⟩ := hn
    obtain ⟨u, hu, w, hw, huw, r, hr, hrA, z, hz, hzA⟩ := exists_ear hc h2 ha hb hab hc'
    obtain ⟨t, ht, hG'⟩ := hG.ear hR hno hu hw huw hr hrA
    exact hzA (hmax _ t hG' Set.subset_union_left ht (Or.inr hz))
  refine ⟨s, fun u w h => ?_, (hs a (by simp)).trans hs₀⟩
  have := (hG u (all u) w (all w) h.ne).new_path hR h.ne hno (Walk.IsPath.of_adj h) (by simp)
  simpa using this

/-- **The graph lemma (060, section 3).**  `H` is a connected graph without a cut point (finite or not, any number of
points), with three slots at every point and a bijection on every link.  If no simple cycle acts as a three-cycle, then
one slot can be chosen at every point so that every link takes chosen slots to chosen slots. -/
theorem exists_consistent {σ : Links H (Fin 3)} (hc : H.Preconnected) (h2 : NoCut H)
    (hno : ∀ a (c : H.Walk a a), c.IsCycle → ¬MovesAll (σ.along c)) : ∃ s, Consistent σ s := by
  by_cases hid : ∀ a (c : H.Walk a a), c.IsCycle → σ.along c = 1
  · rcases isEmpty_or_nonempty W with h | ⟨⟨a⟩⟩
    · exact ⟨fun _ => 0, fun a => h.elim a⟩
    · obtain ⟨s, hs, -⟩ := consistent_of_trivial hc hid a 0
      exact ⟨s, hs⟩
  push Not at hid
  obtain ⟨a, p, hp, h1⟩ := hid
  obtain ⟨i, hi⟩ := not_movesAll.1 (hno a p hp)
  obtain ⟨s, hs, -⟩ := extend_fixed rule3 hc h2 hno hp h1 hi
  exact ⟨s, hs⟩

/-- **Any finite number of slots.**  If every simple cycle acts as the identity or as a swap of two slots, then at some
point `a` all slots but two (`b`, `c`) belong to consistent choices on the whole graph.  (For four or more slots "every
simple cycle fixes a slot" is not enough: `Examples.four_slots`.) -/
theorem all_but_two [Fintype S] [DecidableEq S] (hc : H.Preconnected) (h2 : NoCut H)
    (hno : ∀ a (c : H.Walk a a), c.IsCycle → σ.along c = 1 ∨ (σ.along c).IsSwap) (a₀ : W) :
    (∀ i, ∃ s, Consistent σ s ∧ s a₀ = i) ∨
      ∃ (a : W) (b c : S), b ≠ c ∧ ∀ i, i ≠ b → i ≠ c → ∃ s, Consistent σ s ∧ s a = i := by
  by_cases hid : ∀ a (c : H.Walk a a), c.IsCycle → σ.along c = 1
  · exact Or.inl fun i => consistent_of_trivial hc hid a₀ i
  push Not at hid
  obtain ⟨a, p, hp, h1⟩ := hid
  obtain ⟨b, c, hbc, e⟩ := (hno a p hp).resolve_left h1
  exact Or.inr ⟨a, b, c, hbc, fun i hb hc' => extend_fixed rule_swap hc h2 hno hp h1
    (by rw [e, Equiv.swap_apply_of_ne_of_ne hb hc'])⟩

/-- A consistent choice is fixed by every closed walk. -/
theorem Consistent.closed (h : Consistent σ s) (p : H.Walk a a) : ¬MovesAll (σ.along p) :=
  fun k => k _ (h.fits p).along

/-- **The graph lemma as an equivalence.** -/
theorem exists_consistent_iff {σ : Links H (Fin 3)} (hc : H.Preconnected) (h2 : NoCut H) :
    (∃ s, Consistent σ s) ↔ ∀ a (c : H.Walk a a), c.IsCycle → ¬MovesAll (σ.along c) :=
  ⟨fun ⟨_, h⟩ _ c _ => h.closed c, exists_consistent hc h2⟩

/-- For three slots, moving every slot means being a three-cycle. -/
theorem movesAll_iff (π : Equiv.Perm (Fin 3)) : MovesAll π ↔ π.IsThreeCycle := by
  rw [← card_support_eq_three_iff]
  constructor
  · intro h
    have : π.support = Finset.univ := by ext i; simp [h i]
    rw [this]; rfl
  · intro h i
    have : π.support = Finset.univ := Finset.eq_univ_of_card _ (by rw [h]; rfl)
    exact Equiv.Perm.mem_support.1 (this ▸ Finset.mem_univ i)

/-! ### Closed walks: section 2 -/

/-- Three slots: permutations without a common fixed slot give one that moves all three (a product of two at most). -/
theorem two_generate : ∀ (P Q : Equiv.Perm (Fin 3)) (i : Fin 3), P i = i → Q i ≠ i → P ≠ 1 →
    (∀ j, Q j ≠ j) ∨ ∀ j, (Q * P) j ≠ j := by decide +kernel

/-- **Section 2.**  If no choice is consistent, the closed walks at any point `a` have no common fixed slot, and one of
them acts as a three-cycle.  No condition on cut points. -/
theorem closed_walks {σ : Links H (Fin 3)} (hc : H.Preconnected) (hn : ¬∃ s, Consistent σ s) (a : W) :
    (∀ i, ∃ p : H.Walk a a, σ.along p i ≠ i) ∧ ∃ p : H.Walk a a, MovesAll (σ.along p) := by
  have h1 : ∀ i, ∃ p : H.Walk a a, σ.along p i ≠ i := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have w : ∀ b, H.Walk a b := fun b => (hc a b).some
    refine hn ⟨fun b => σ.along (w b) i, fun b c h => ?_⟩
    have := hi (((w b).append h.toWalk).append (w c).reverse)
    simp only [along_append, along_reverse, along_cons, along_nil, one_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] at this
    exact this
  refine ⟨h1, ?_⟩
  obtain ⟨p, hp⟩ := h1 0
  by_cases k : MovesAll (σ.along p)
  · exact ⟨p, k⟩
  · obtain ⟨i, hi⟩ := not_movesAll.1 k
    obtain ⟨q, hq⟩ := h1 i
    rcases two_generate _ _ i hi hq (fun e => hp (by rw [e]; rfl)) with h | h
    · exact ⟨q, h⟩
    · exact ⟨p.append q, by rw [along_append]; exact h⟩

end FrameRings
