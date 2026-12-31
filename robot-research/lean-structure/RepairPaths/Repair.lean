import RepairPaths.Basic

/-! # A repair fails if and only if there is a path (075, section 1) -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V}

/-- A path certifies failure. -/
theorem Path.not_repairable (p : Path x T S a) (hT : Realizes x T) : ¬Repairable x T S a := by
  rintro ⟨c, ⟨hc, hcT⟩, hac, hk⟩
  have ne : ∀ {u v : V}, x u ≠ 0 → ⟪x u, x v⟫_ℝ = 0 → u ≠ v := by
    rintro u v h0 h rfl; exact (ip_pos h0).ne' h
  have force : ∀ i < p.len, p.Q i ∉ c → p.P i ∈ c := by
    intro i hi hQ
    have s := p.step i hi
    obtain ⟨v, hv, hvc⟩ := hcT _ s.listed
    rcases mem_three (hT _ s.listed).1 s.mem_y s.mem_P s.mem_Q s.yP s.yQ s.PQ hv with rfl | rfl | rfl
    · refine absurd (ip_zero_comm s.blocker.2) (hc _ hvc _ hac (ne (s.tri hT).u0 (ip_zero_comm s.blocker.2)))
    · exact hvc
    · exact absurd hvc hQ
  have nQ : ∀ i < p.len, ∀ u ∈ c, ⟪x u, x (p.Q i)⟫_ℝ = 0 → p.Q i ∉ c := fun i hi u hu h h' =>
    hc _ h' _ hu (ne ((p.step i hi).tri hT).w0 (ip_zero_comm h)) (ip_zero_comm h)
  have all : ∀ i < p.len, p.P i ∈ c := by
    intro i
    induction i with
    | zero => exact fun h => force 0 h (nQ 0 h _ (hk p.start) p.first)
    | succ i ih => exact fun h => force _ h (nQ _ h _ (ih (by omega)) (p.link i h))
  have hl : p.len - 1 < p.len := Nat.sub_lt p.pos one_pos
  exact hc _ (all _ hl) _ (hk p.finish) (ne ((p.step _ hl).tri hT).v0 p.last) p.last

/-- `P` is reached: forced by the kept rays. -/
inductive Reached (x : V → E) (T : Finset (Finset V)) (S : Set V) (a : V) : V → Prop
  | start {s b y P Q} : s ∈ kept x S a → IsStep x T S a b y P Q → ⟪x s, x Q⟫_ℝ = 0 → Reached x T S a P
  | next {P₀ b y P Q} : Reached x T S a P₀ → IsStep x T S a b y P Q → ⟪x P₀, x Q⟫_ℝ = 0 → Reached x T S a P

/-- To take `w` leads by forced steps to a contradiction with a kept ray. -/
inductive Leads (x : V → E) (T : Finset (Finset V)) (S : Set V) (a : V) : V → Prop
  | stop {w t} : t ∈ kept x S a → ⟪x w, x t⟫_ℝ = 0 → Leads x T S a w
  | next {w b y P Q} : IsStep x T S a b y P Q → ⟪x w, x Q⟫_ℝ = 0 → Leads x T S a P → Leads x T S a w

/-- Running a reaching path backwards: the partner leads to a contradiction. -/
lemma Reached.mate (hx : IsRays x) (hT : Realizes x T) (hS : Indep x S) {P : V} (h : Reached x T S a P) :
    ∀ {b y Q}, IsStep x T S a b y P Q → Leads x T S a Q := by
  induction h with
  | start hs h0 h1 =>
    intro b y Q h
    obtain ⟨rfl, -⟩ := h0.same hx hT h (Or.inl rfl)
    obtain ⟨-, ⟨-, rfl⟩ | ⟨e, -⟩⟩ := h0.other hT h hS
    · exact .stop hs (ip_zero_comm h1)
    · exact absurd e h0.PQ
  | @next P₀ b₁ y₁ P₁ Q₁ hr h0 h1 ih =>
    intro b y Q h
    obtain ⟨rfl, -⟩ := h0.same hx hT h (Or.inl rfl)
    obtain ⟨-, ⟨-, rfl⟩ | ⟨e, -⟩⟩ := h0.other hT h hS
    · cases hr with
      | start _ k _ => exact .next k.symm (ip_zero_comm h1) (ih k)
      | next _ k _ => exact .next k.symm (ip_zero_comm h1) (ih k)
    · exact absurd e h0.PQ

/-- A path from a first step and what follows it. -/
lemma Leads.path {P : V} (h : Leads x T S a P) :
    ∀ {s b y Q}, s ∈ kept x S a → IsStep x T S a b y P Q → ⟪x s, x Q⟫_ℝ = 0 → Nonempty (Path x T S a) := by
  -- the tail as functions, with the first step put in front
  suffices H : ∀ {b y Q}, IsStep x T S a b y P Q → ∃ (n : ℕ) (t : V) (b' : ℕ → Finset V) (y' P' Q' : ℕ → V), 0 < n ∧ t ∈ kept x S a ∧
      (∀ i < n, IsStep x T S a (b' i) (y' i) (P' i) (Q' i)) ∧ Q' 0 = Q ∧
      (∀ i, i + 1 < n → ⟪x (P' i), x (Q' (i + 1))⟫_ℝ = 0) ∧ ⟪x (P' (n - 1)), x t⟫_ℝ = 0 by
    intro s b y Q hs h1 h2
    obtain ⟨n, t, b', y', P', Q', h0, ht, st, e, li, la⟩ := H h1
    exact ⟨⟨n, s, t, b', y', P', Q', h0, hs, ht, st, by rw [e]; exact h2, li, la⟩⟩
  suffices H : ∀ {b y Q}, IsStep x T S a b y P Q → ∃ (n : ℕ) (t : V) (b' : ℕ → Finset V) (y' P' Q' : ℕ → V), 0 < n ∧ t ∈ kept x S a ∧
      (∀ i < n, IsStep x T S a (b' i) (y' i) (P' i) (Q' i)) ∧ Q' 0 = Q ∧ P' 0 = P ∧
      (∀ i, i + 1 < n → ⟪x (P' i), x (Q' (i + 1))⟫_ℝ = 0) ∧ ⟪x (P' (n - 1)), x t⟫_ℝ = 0 by
    intro b y Q h
    obtain ⟨n, t, b', y', P', Q', h0, ht, st, e, -, r⟩ := H h
    exact ⟨n, t, b', y', P', Q', h0, ht, st, e, r⟩
  induction h with
  | @stop w t ht h0 =>
    intro b y Q h
    exact ⟨1, t, fun _ => b, fun _ => y, fun _ => w, fun _ => Q, one_pos, ht, fun _ _ => h, rfl, rfl, fun i hi => by omega, h0⟩
  | @next w b₁ y₁ P₁ Q₁ h1 h2 _ ih =>
    intro b y Q h
    obtain ⟨n, t, b', y', P', Q', h0, ht, st, e, e', li, la⟩ := ih h1
    refine ⟨n + 1, t, fun i => i.casesOn b b', fun i => i.casesOn y y', fun i => i.casesOn w P', fun i => i.casesOn Q Q', by omega, ht,
      fun i hi => ?_, rfl, rfl, fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact h
      | succ i => exact st i (by omega)
    · cases i with
      | zero => change ⟪x w, x (Q' 0)⟫_ℝ = 0; rw [e]; exact h2
      | succ i => exact li i (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact la

/-- A reached ray that leads to a contradiction gives a path. -/
lemma Reached.path {P : V} (h : Reached x T S a P) : Leads x T S a P → Nonempty (Path x T S a) := by
  induction h with
  | start hs h0 h1 => exact fun h => h.path hs h0 h1
  | next _ h0 h1 ih => exact fun h => ih (.next h0 h1 h)

lemma Reached.step {P : V} (h : Reached x T S a P) : ∃ b y Q, IsStep x T S a b y P Q := by
  cases h with
  | start _ k _ => exact ⟨_, _, _, k⟩
  | next _ k _ => exact ⟨_, _, _, k⟩

/-- `cos²` of the angle with `a`, times `|a|²`. -/
noncomputable def tilt (a u : E) : ℝ := ⟪a, u⟫_ℝ ^ 2 / ⟪u, u⟫_ℝ

lemma IsStep.tilt_add {b : Finset V} {y P Q : V} (h : IsStep x T S a b y P Q) (hT : Realizes x T) :
    tilt (x a) (x P) + tilt (x a) (x Q) = ⟪x a, x a⟫_ℝ := by
  have := (h.tri hT).parseval (x a) (x a)
  rw [this, ip_zero_comm h.blocker.2, tilt, tilt, ip_comm (x a) (x P), ip_comm (x a) (x Q)]
  ring

/-- The slope argument: `v` is perpendicular to `P`, and at least as steep as the partner `Q`; then `v = Q`. -/
lemma IsStep.steep {b : Finset V} {y P Q : V} (h : IsStep x T S a b y P Q) (hx : IsRays x) (hT : Realizes x T) {v : V}
    (h1 : ⟪x P, x v⟫_ℝ = 0) (h2 : tilt (x a) (x Q) ≤ tilt (x a) (x v)) : v = Q := by
  have t := h.tri hT
  have e1 := t.parseval (x a) (x v)
  have e2 := t.parseval (x v) (x v)
  rw [ip_zero_comm h.blocker.2, h1] at e1
  rw [h1] at e2
  simp only [zero_mul, mul_zero, zero_div, zero_add, add_zero] at e1 e2
  have qq := ip_pos t.w0; have yy := ip_pos t.u0; have vv := ip_pos (hx.ne_zero v)
  have aq : ⟪x Q, x a⟫_ℝ ≠ 0 := fun e => h.ne_Q hx hT (ip_zero_comm e)
  refine t.third hx ?_ h1
  by_contra hy
  have aq2 : 0 < ⟪x Q, x a⟫_ℝ ^ 2 := by positivity
  have y2 : 0 < ⟪x y, x v⟫_ℝ ^ 2 := by positivity
  rw [tilt, tilt, ip_comm (x a) (x Q), div_le_div_iff₀ qq vv, e1, e2] at h2
  field_simp at h2
  have : 0 < ⟪x Q, x a⟫_ℝ ^ 2 * ⟪x y, x y⟫_ℝ * (⟪x y, x v⟫_ℝ ^ 2 * ⟪x Q, x Q⟫_ℝ) := by positivity
  nlinarith

open Classical in
/-- The steepest ray of a base. -/
noncomputable def pick (x : V → E) (a : V) (b : Finset V) : V :=
  if h : ∃ v ∈ b, ∀ w ∈ b, tilt (x a) (x w) ≤ tilt (x a) (x v) then h.choose else a

lemma pick_spec {b : Finset V} (h : b.Nonempty) :
    pick x a b ∈ b ∧ ∀ w ∈ b, tilt (x a) (x w) ≤ tilt (x a) (x (pick x a b)) := by
  have := b.exists_max_image (fun v => tilt (x a) (x v)) h
  rw [pick, dite_eq_left this]
  exact this.choose_spec

/-- If no path exists, the repair succeeds. -/
theorem exists_path (hx : IsRays x) (hT : Realizes x T) (hS : Indep x S) (ha : ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → a ∈ t)
    (hf : ¬Repairable x T S a) : Nonempty (Path x T S a) := by
  by_contra hn
  have noL : ∀ {P}, Reached x T S a P → ¬Leads x T S a P := fun h h' => hn (h.path h')
  -- the options taken where nothing is forced
  let free : V → Prop := fun v => ∃ b y Q, IsStep x T S a b y v Q ∧ ¬Reached x T S a v ∧ ¬Reached x T S a Q ∧ v = pick x a b
  have opt : ∀ v, Reached x T S a v ∨ free v → ∃ b y Q, IsStep x T S a b y v Q := by
    rintro v (h | ⟨b, y, Q, h, -⟩)
    exacts [h.step, ⟨b, y, Q, h⟩]
  -- kept or reached against an option
  have kr : ∀ u v, u ∈ kept x S a → Reached x T S a v → ⟪x u, x v⟫_ℝ ≠ 0 := fun u v hu hv h0 =>
    noL hv (.stop hu (ip_zero_comm h0))
  have rr : ∀ u v, Reached x T S a u → Reached x T S a v → ⟪x u, x v⟫_ℝ ≠ 0 := by
    intro u v hu hv h0
    obtain ⟨b, y, Q, h⟩ := hv.step
    exact noL hu (.next h.symm h0 (hv.mate hx hT hS h))
  have kf : ∀ u v, u ∈ kept x S a → free v → ⟪x u, x v⟫_ℝ ≠ 0 := by
    rintro u v hu ⟨b, y, Q, h, -, h2, -⟩ h0
    exact h2 (.start hu h.symm h0)
  have rf : ∀ u v, Reached x T S a u → free v → ⟪x u, x v⟫_ℝ ≠ 0 := by
    rintro u v hu ⟨b, y, Q, h, -, h2, -⟩ h0
    exact h2 (.next hu h.symm h0)
  have ff : ∀ u v, free u → free v → ⟪x u, x v⟫_ℝ ≠ 0 := by
    rintro u v ⟨b, y, Q, h, -, -, e⟩ ⟨b', y', Q', h', -, -, e'⟩ h0
    have p := (pick_spec (x := x) (a := a) ⟨y, h.mem_y⟩).2
    have p' := (pick_spec (x := x) (a := a) ⟨y', h'.mem_y⟩).2
    rw [← e] at p; rw [← e'] at p'
    have s := h.tilt_add hT
    have s' := h'.tilt_add hT
    have := p Q h.mem_Q; have := p' Q' h'.mem_Q
    have eQ : v = Q := h.steep hx hT h0 (by linarith)
    obtain ⟨rfl, -⟩ := h.symm.same hx hT h' (Or.inl eQ.symm)
    exact h.PQ (e.trans (e'.symm.trans eQ))
  have av : ∀ v, Reached x T S a v ∨ free v → ⟪x a, x v⟫_ℝ ≠ 0 := by
    intro v hv
    obtain ⟨b, y, Q, h⟩ := opt v hv
    exact h.ne_P hx hT
  have sy : ∀ {u v : V}, ⟪x u, x v⟫_ℝ ≠ 0 → ⟪x v, x u⟫_ℝ ≠ 0 := fun h h' => h (ip_zero_comm h')
  refine hf ⟨{v | v = a ∨ v ∈ kept x S a ∨ Reached x T S a v ∨ free v}, ⟨?_, ?_⟩, Or.inl rfl, fun v hv => Or.inr (Or.inl hv)⟩
  · rintro u (rfl | hu | hu | hu) v (rfl | hv | hv | hv) huv
    · exact absurd rfl huv
    · exact hv.2
    · exact av v (Or.inl hv)
    · exact av v (Or.inr hv)
    · exact sy hu.2
    · exact hS u hu.1 v hv.1 huv
    · exact kr u v hu hv
    · exact kf u v hu hv
    · exact sy (av u (Or.inl hu))
    · exact sy (kr v u hv hu)
    · exact rr u v hu hv
    · exact rf u v hu hv
    · exact sy (av u (Or.inr hu))
    · exact sy (kf v u hv hu)
    · exact sy (rf v u hv hu)
    · exact ff u v hu hv
  · intro b hb
    by_contra hmiss
    push Not at hmiss
    simp only [Set.mem_ofPred_eq, not_or] at hmiss
    obtain ⟨y, P, Q, h⟩ := exists_step hT ha hb fun v hv => ⟨(hmiss v hv).1, (hmiss v hv).2.1⟩
    obtain ⟨m, p⟩ := pick_spec (x := x) (a := a) ⟨y, h.mem_y⟩
    have nP := (hmiss P h.mem_P).2.2.1; have nQ := (hmiss Q h.mem_Q).2.2.1
    rcases mem_three (hT b hb).1 h.mem_y h.mem_P h.mem_Q h.yP h.yQ h.PQ m with e | e | e
    · have h1 := p P h.mem_P
      rw [e] at h1
      have h2 : tilt (x a) (x y) = 0 := by rw [tilt, h.blocker.2]; simp
      have h3 : 0 < tilt (x a) (x P) := by
        have := h.ne_P hx hT; have := ip_pos (h.tri hT).v0
        unfold tilt; positivity
      linarith
    · exact (hmiss P h.mem_P).2.2.2 ⟨b, y, Q, h, nP, nQ, e.symm⟩
    · exact (hmiss Q h.mem_Q).2.2.2 ⟨b, y, P, h.symm, nQ, nP, e.symm⟩

end RepairPaths
