import TwoCycles.Choice
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Unbalanced = there is a simple cycle with nonzero gain

For multigraphs (`not_balanced_iff`) and for graphs (`exists_shortest`, `not_balanced_graph_iff`).  A shortest closed walk with nonzero gain is
a simple cycle: a closed walk with a repetition splits into two shorter ones, and the gains add.
-/

open SimpleGraph

namespace TwoCycles

/-- If all closed connections have value 0, there are potentials. -/
theorem exists_potential {V K : Type*} [AddCommGroup K] {P : V → V → K → Prop} (h0 : ∀ v, P v v 0) (hs : ∀ u v c, P u v c → P v u (-c))
    (ht : ∀ u v w c d, P u v c → P v w d → P u w (c + d)) (hc : ∀ v c, P v v c → c = 0) : ∃ h : V → K, ∀ u v c, P u v c → h v - h u = c := by
  classical
  let r : Setoid V := ⟨fun u v => ∃ c, P u v c, fun v => ⟨0, h0 v⟩, fun ⟨c, h⟩ => ⟨-c, hs _ _ _ h⟩, fun ⟨c, h⟩ ⟨d, h'⟩ => ⟨c + d, ht _ _ _ _ _ h h'⟩⟩
  have hr : ∀ v, ∃ c, P (Quotient.out (Quotient.mk r v)) v c := fun v => Quotient.exact (s := r) (Quotient.out_eq _)
  choose h hh using hr
  refine ⟨h, fun u v c huv => ?_⟩
  have e : Quotient.mk r u = Quotient.mk r v := Quotient.sound (s := r) ⟨c, huv⟩
  have h1 := hh v
  rw [← e] at h1
  have h2 := hc _ _ (ht _ _ _ _ _ (ht _ _ _ _ _ (hh u) huv) (hs _ _ _ h1))
  rw [add_neg_eq_zero] at h2
  rw [← h2]; abel

/-- A list with a repeated value, cut at the two places. -/
theorem exists_repeat {A B : Type*} (f : A → B) : ∀ {l : List A}, ¬(l.map f).Nodup → ∃ l₁ x l₂ y l₃, l = l₁ ++ (x :: l₂ ++ y :: l₃) ∧ f x = f y
  | [], h => absurd List.nodup_nil h
  | z :: l, h => by
    by_cases hz : f z ∈ l.map f
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 hz
      obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hy
      exact ⟨[], z, l₂, y, l₃, rfl, e.symm⟩
    · obtain ⟨l₁, x, l₂, y, l₃, rfl, e⟩ := exists_repeat f (l := l) fun hl => h (List.nodup_cons.2 ⟨hz, hl⟩)
      exact ⟨z :: l₁, x, l₂, y, l₃, rfl, e⟩

/-! ### Multigraphs -/

section multigraph
variable {V E K : Type*} [AddCommGroup K] {s t : E → V} {g : E → K} {u v w : V} {l l' : List (V × E)} {c d : K}

theorem Route.append (h : Route s t g u v l c) (h' : Route s t g v w l' d) : Route s t g u w (l ++ l') (c + d) := by
  induction h with
  | nil => simpa using h'
  | forward e _ ih => rw [add_assoc]; exact .forward e (ih h')
  | backward e _ ih => rw [add_assoc]; exact .backward e (ih h')

theorem Route.split : ∀ {l : List (V × E)} {u w c}, Route s t g u w (l ++ l') c → ∃ v c₁ c₂, Route s t g u v l c₁ ∧ Route s t g v w l' c₂ ∧ c₁ + c₂ = c
  | [], u, _, c, h => ⟨u, 0, c, .nil u, h, zero_add c⟩
  | _ :: l, _, _, _, h => by
    cases h with
    | forward e h => obtain ⟨v, a, b, h1, h2, rfl⟩ := h.split; exact ⟨v, _, b, .forward e h1, h2, add_assoc _ _ _⟩
    | backward e h => obtain ⟨v, a, b, h1, h2, rfl⟩ := h.split; exact ⟨v, _, b, .backward e h1, h2, add_assoc _ _ _⟩

theorem Route.start {x : V × E} (h : Route s t g u v (x :: l) c) : u = x.1 := by cases h <;> rfl

theorem Route.reverse (h : Route s t g u v l c) : ∃ l', Route s t g v u l' (-c) ∧ ∀ x ∈ l', x.2 ∈ l.map Prod.snd := by
  induction h with
  | nil v => exact ⟨[], by simpa using Route.nil v, by simp⟩
  | forward e _ ih =>
    obtain ⟨l', h1, h2⟩ := ih
    refine ⟨l' ++ [(t e, e)], ?_, fun x hx => ?_⟩
    · have := h1.append (.backward e (.nil _)); simpa [add_comm] using this
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_cons_of_mem _ (h2 x hx)
      · simp at hx; simp [hx]
  | backward e _ ih =>
    obtain ⟨l', h1, h2⟩ := ih
    refine ⟨l' ++ [(s e, e)], ?_, fun x hx => ?_⟩
    · have := h1.append (.forward e (.nil _)); simpa [add_comm] using this
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_cons_of_mem _ (h2 x hx)
      · simp at hx; simp [hx]

/-- Potentials give the gain of a route. -/
theorem Route.sat {h : V → K} (hr : Route s t g u v l c) (hh : ∀ x ∈ l, h (t x.2) - h (s x.2) = g x.2) : h v - h u = c := by
  induction hr with
  | nil => simp
  | forward e _ ih =>
    rw [← ih fun x hx => hh x (List.mem_cons_of_mem _ hx), ← hh _ List.mem_cons_self]; abel
  | backward e _ ih =>
    rw [← ih fun x hx => hh x (List.mem_cons_of_mem _ hx), ← hh _ List.mem_cons_self]; abel

/-- **Unbalanced means: there is an unbalanced simple cycle.** -/
theorem not_balanced_iff {S : Set E} : ¬Balanced (eqs s t g S) ↔ ∃ l, IsUnbalancedCycle s t g l ∧ ∀ e ∈ l.map Prod.snd, e ∈ S := by
  classical
  constructor
  swap
  · rintro ⟨l, ⟨-, -, v, c, h1, h2⟩, hl⟩ ⟨h, hh⟩
    refine h2 ?_
    rw [← h1.sat (h := h) fun x hx => ?_, sub_self]
    exact hh _ _ _ ⟨x.2, hl _ (List.mem_map_of_mem hx), rfl⟩
  intro hn
  have hex : ∃ n l v c, Route s t g v v l c ∧ c ≠ 0 ∧ (∀ x ∈ l, x.2 ∈ S) ∧ l.length = n := by
    by_contra hc
    push Not at hc
    obtain ⟨h, hh⟩ := exists_potential (P := fun u v c => ∃ l, Route s t g u v l c ∧ ∀ x ∈ l, x.2 ∈ S) (fun v => ⟨[], .nil v, by simp⟩)
      (fun u v c ⟨l, h1, h2⟩ => by
        obtain ⟨l', h3, h4⟩ := h1.reverse
        refine ⟨l', h3, fun x hx => ?_⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.1 (h4 x hx)
        rw [← e]; exact h2 y hy)
      (fun u v w c d ⟨l, h1, h2⟩ ⟨l', h3, h4⟩ => ⟨l ++ l', h1.append h3, fun x hx => (List.mem_append.1 hx).elim (h2 x) (h4 x)⟩)
      (fun v c ⟨l, h1, h2⟩ => by
        by_contra h0
        exact hc _ l v c h1 h0 h2 rfl)
    refine hn ⟨h, ?_⟩
    rintro u v c ⟨e, he, h1⟩
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    refine hh _ _ _ ⟨[(s e, e)], by simpa using Route.forward (g := g) e (.nil _), by simpa using he⟩
  obtain ⟨l, v, c, h1, h2, h3, h4⟩ := Nat.find_spec hex
  have hmin : ∀ l' v' c', Route s t g v' v' l' c' → (∀ x ∈ l', x ∈ l) → l'.length < l.length → c' = 0 := fun l' v' c' k1 k2 k3 => by
    by_contra k4
    exact Nat.find_min hex (h4 ▸ k3) ⟨l', v', c', k1, k4, fun x hx => h3 x (k2 x hx), rfl⟩
  have hp : (l.map Prod.fst).Nodup := by
    by_contra hd
    obtain ⟨l₁, x, l₂, y, l₃, rfl, e⟩ := exists_repeat _ hd
    obtain ⟨p, c₁, c₂, r1, r2, e1⟩ := h1.split
    obtain ⟨q, c₃, c₄, r3, r4, e2⟩ := r2.split
    obtain rfl : p = q := r3.start.trans (e.trans r4.start.symm)
    have k1 := hmin _ _ _ r3 (fun z hz => by simp at hz ⊢; tauto) (by simp; omega)
    have k2 := hmin _ _ _ (r1.append r4) (fun z hz => by simp at hz ⊢; tauto) (by simp)
    apply h2; rw [← e1, ← e2, k1, zero_add]; exact k2
  refine ⟨l, ⟨hp, ?_, v, c, h1, h2⟩, fun e he => ?_⟩
  swap
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact h3 x hx
  by_contra hd
  obtain ⟨l₁, x, l₂, y, l₃, rfl, e⟩ := exists_repeat _ hd
  have hne : x.1 ≠ y.1 := fun e' => by
    rw [List.map_append, List.nodup_append] at hp
    have := hp.2.1
    simp [e'] at this
  obtain ⟨p, c₁, c₂, r1, r2, e1⟩ := h1.split
  obtain ⟨q, c₃, c₄, r3, r4, e2⟩ := r2.split
  have key : ∀ {q' d₁ d₂ γ}, Route s t g q' q' l₂ d₁ → Route s t g p v l₃ d₂ → c₃ = γ + d₁ → c₄ = -γ + d₂ → False := fun {q' d₁ d₂ γ} r5 r6 e5 e6 => by
    have k1 := hmin _ _ _ r5 (fun z hz => by simp; tauto) (by simp; omega)
    have k2 := hmin _ _ _ (r1.append r6) (fun z hz => by simp at hz ⊢; tauto) (by simp; omega)
    apply h2; rw [← e1, ← e2, e5, e6, k1, show c₁ + (γ + 0 + (-γ + d₂)) = c₁ + d₂ by abel, k2]
  cases r3 with
  | forward e₁ r5 =>
    cases r4 with
    | forward e₂ r6 => simp at e; subst e; exact hne rfl
    | backward e₂ r6 => simp at e; subst e; exact key r5 r6 rfl rfl
  | backward e₁ r5 =>
    cases r4 with
    | forward e₂ r6 => simp at e; subst e; exact key r5 r6 rfl (by simp)
    | backward e₂ r6 => simp at e; subst e; exact hne rfl

end multigraph

/-! ### Graphs -/

section graph
variable {W K : Type*} [AddCommGroup K] {H H' : SimpleGraph W} {γ : W → W → K} {a b c : W}

theorem gain_append (p : H.Walk a b) (q : H.Walk b c) : gain γ (p.append q) = gain γ p + gain γ q := by
  induction p with
  | nil => simp [gain]
  | cons h p ih => simp [gain, ih, add_assoc]

theorem gain_reverse (hγ : Anti H γ) (p : H.Walk a b) : gain γ p.reverse = -gain γ p := by
  induction p with
  | nil => simp [gain]
  | cons h p ih => rw [Walk.reverse_cons, gain_append, ih]; simp [gain, hγ _ _ h, add_comm]

theorem gain_mapLe (h : H ≤ H') (p : H.Walk a b) : gain γ (p.mapLe h) = gain γ p := by
  induction p with
  | nil => rfl
  | cons _ p ih => simp only [Walk.mapLe, Walk.map_cons, gain] at *; rw [ih]; rfl

/-- Potentials give the gain of a walk. -/
theorem gain_sat {h : W → K} (p : H.Walk a b) (hh : ∀ u v, s(u, v) ∈ p.edges → h v - h u = γ u v) : h b - h a = gain γ p := by
  induction p with
  | nil => simp [gain]
  | cons _ p ih =>
    rw [gain, ← ih fun u v huv => hh u v (by simp [huv]), ← hh _ _ (by simp)]; abel

/-- A walk that is no path contains a closed part. -/
theorem exists_closed_part : ∀ {a b : W} {p : H.Walk a b}, ¬p.IsPath → ∃ x, ∃ (p₁ : H.Walk a x) (q : H.Walk x x) (p₂ : H.Walk x b),
    p = p₁.append (q.append p₂) ∧ 0 < q.length
  | _, _, .nil, h => absurd .nil h
  | a, _, .cons h p, hp => by
    classical
    by_cases h1 : p.IsPath
    · have ha : a ∈ p.support := by
        by_contra hc; exact hp ((Walk.cons_isPath_iff _ _).2 ⟨h1, hc⟩)
      exact ⟨a, .nil, .cons h (p.takeUntil a ha), p.dropUntil a ha, by simp, by simp⟩
    · obtain ⟨x, p₁, q, p₂, e, hq⟩ := exists_closed_part h1
      exact ⟨x, .cons h p₁, q, p₂, by rw [e]; rfl, hq⟩

/-- A shortest closed walk with nonzero gain. -/
def Shortest (γ : W → W → K) (p : H.Walk a a) : Prop :=
  gain γ p ≠ 0 ∧ ∀ (b : W) (q : H.Walk b b), gain γ q ≠ 0 → p.length ≤ q.length

theorem Shortest.zero {p : H.Walk a a} (h : Shortest γ p) {q : H.Walk b b} (hq : q.length < p.length) : gain γ q = 0 := by
  by_contra hc; exact absurd (h.2 _ q hc) (by omega)

/-- A shortest closed walk with nonzero gain is a simple cycle. -/
theorem Shortest.isCycle (hγ : Anti H γ) {p : H.Walk a a} (h : Shortest γ p) : p.IsCycle := by
  cases p with
  | nil => exact absurd rfl h.1
  | @cons _ w _ hw p =>
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · by_contra hc
      have hc : ¬p.IsPath := by simpa using hc
      obtain ⟨x, p₁, q, p₂, rfl, hq⟩ := exists_closed_part hc
      have k1 : gain γ q = 0 := h.zero (by simp; omega)
      have k2 : gain γ (Walk.cons hw (p₁.append p₂)) = 0 := h.zero (by simp; omega)
      refine h.1 ?_
      rw [← k2]; simp [gain, gain_append, k1]
    · by_contra hc
      cases p with
      | nil => exact hw.ne rfl
      | @cons _ w' _ hw' p =>
        cases p with
        | nil => exact h.1 (by simp [gain, hγ _ _ hw])
        | cons _ _ => simp at hc

/-- **Without potentials there is a shortest closed walk with nonzero gain**, and it is a simple cycle. -/
theorem exists_shortest (hγ : Anti H γ) (hn : ¬∃ h : W → K, ∀ u v, H.Adj u v → h v - h u = γ u v) :
    ∃ (a : W) (p : H.Walk a a), p.IsCycle ∧ Shortest γ p := by
  classical
  have hex : ∃ n a, ∃ p : H.Walk a a, gain γ p ≠ 0 ∧ p.length = n := by
    by_contra hc
    push Not at hc
    obtain ⟨h, hh⟩ := exists_potential (P := fun u v c => ∃ p : H.Walk u v, gain γ p = c) (fun v => ⟨.nil, rfl⟩)
      (fun u v c ⟨p, hp⟩ => ⟨p.reverse, by rw [gain_reverse hγ, hp]⟩) (fun u v w c d ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p.append q, by rw [gain_append, hp, hq]⟩)
      (fun v c ⟨p, hp⟩ => by
        by_contra h0
        exact hc _ v p (by rwa [hp]) rfl)
    exact hn ⟨h, fun u v huv => hh _ _ _ ⟨.cons huv .nil, by simp [gain]⟩⟩
  obtain ⟨a, p, h1, h2⟩ := Nat.find_spec hex
  have h3 : Shortest γ p := ⟨h1, fun b q hq => by rw [h2]; exact Nat.find_min' hex ⟨b, q, hq, rfl⟩⟩
  exact ⟨a, p, h3.isCycle hγ, h3⟩

/-- **Unbalanced means: there is a simple cycle with nonzero gain.** -/
theorem not_balanced_graph_iff (hγ : Anti H γ) : (¬∃ h : W → K, ∀ u v, H.Adj u v → h v - h u = γ u v) ↔
    ∃ (a : W) (p : H.Walk a a), p.IsCycle ∧ gain γ p ≠ 0 := by
  constructor
  · intro h; obtain ⟨a, p, h1, h2⟩ := exists_shortest hγ h; exact ⟨a, p, h1, h2.1⟩
  · rintro ⟨a, p, -, h1⟩ ⟨h, hh⟩
    exact h1 (by rw [← gain_sat p fun u v huv => hh u v (p.adj_of_mem_edges huv), sub_self])

theorem gain_rotate [DecidableEq W] {p : H.Walk a a} (hb : b ∈ p.support) : gain γ (p.rotate b hb) = gain γ p := by
  conv_rhs => rw [← p.take_spec hb]
  rw [Walk.rotate, gain_append, gain_append, add_comm]

/-- **A shortest cycle has no shortcut**: if it uses the edges from `b` to `a` and to `c`, and `a`, `c` are joined, then the triangle has nonzero gain. -/
theorem Shortest.no_shortcut (hγ : Anti H γ) {p : H.Walk a a} (h : Shortest γ p) {b x z : W} (hx : s(b, x) ∈ p.edges) (hz : s(b, z) ∈ p.edges)
    (hxz : H.Adj x z) : γ b x + γ x z ≠ γ b z := by
  classical
  intro e
  have hb : b ∈ p.support := p.fst_mem_support_of_mem_edges hx
  have hc : (p.rotate b hb).IsCycle := (h.isCycle hγ).rotate hb
  have hl : (p.rotate b hb).length = p.length := Walk.length_rotate _ _ _
  have hg := gain_rotate (γ := γ) hb
  have hE : ∀ y, s(b, y) ∈ p.edges → s(b, y) ∈ (p.rotate b hb).edges := fun y hy => (p.rotate_edges b hb).mem_iff.2 hy
  have hx := hE _ hx
  have hz := hE _ hz
  revert hc hl hg hx hz
  generalize p.rotate b hb = p'
  intro hc hl hg hx hz
  cases p' with
  | nil => exact hc.ne_nil rfl
  | @cons _ y _ h1 q =>
    rw [Walk.cons_isCycle_iff] at hc
    obtain ⟨r, hr⟩ : ∃ r, r = q.reverse := ⟨_, rfl⟩
    have hq : q = r.reverse := by rw [hr, Walk.reverse_reverse]
    subst hq
    cases r with
    | nil => exact h1.ne rfl
    | @cons _ y' _ h2 r =>
      have hrp := (Walk.isPath_reverse_iff _).1 hc.1
      rw [Walk.cons_isPath_iff] at hrp
      have key : ∀ v, s(b, v) ∈ (Walk.cons h1 (Walk.cons h2 r).reverse).edges → v = y ∨ v = y' := fun v hv => by
        rw [Walk.edges_cons, Walk.edges_reverse, Walk.edges_cons, List.mem_cons, List.mem_reverse, List.mem_cons] at hv
        rcases hv with hv | hv | hv
        · left; exact Sym2.congr_right.1 hv
        · right; exact Sym2.congr_right.1 hv
        · exact absurd (r.fst_mem_support_of_mem_edges hv) hrp.2
      have hγ' : gain γ p = γ b y - γ b y' - gain γ r := by
        rw [← hg, gain, gain_reverse hγ, gain]; abel
      have hs : ∀ (hyy : H.Adj y y'), γ b y + γ y y' = γ b y' → False := fun hyy e' => by
        have := h.zero (q := Walk.cons hyy r) (by rw [← hl]; simp)
        rw [gain] at this
        apply h.1
        rw [hγ', ← e', ← neg_zero, ← this]; abel
      rcases key _ hx with rfl | rfl <;> rcases key _ hz with rfl | rfl
      · exact hxz.ne rfl
      · exact hs hxz e
      · exact hs hxz.symm (by rw [hγ _ _ hxz, ← e]; abel)
      · exact hxz.ne rfl

end graph

end TwoCycles
