import TwoSidedRepairs.Price

/-!
# Repairing gaps: which clashes can arise (056ae section 3)

`Net` describes contacts in a way that covers both texts: in 056ae a contact is a pair of rays and every occurrence uses it; in 056al it is a
pair of slots.  `G` is a set of gaps `(t, up)`, and `u (t, up)` is the ray that is added to the choice on that gap.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares ActivePairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace TwoSidedRepairs

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {κ : Type}

/-- **Contacts in general.**  The contact `k` joins the rays `a k` and `b k`; it is used if a base `t` with `A k t` chose `a k` and a base `s`
with `B k s` chose `b k`.  `hit`: every choice of active rays uses a contact.  `Bl t u y`: `y` blocks `u` at `t`. -/
structure Net (x : V → E) (v : V) (F : Finset (Finset V)) (Bl : Finset V → V → V → Prop) (K : Finset κ) (a b : κ → V)
    (A B : κ → Finset V → Prop) : Prop where
  acta : ∀ k ∈ K, ⟪x v, x (a k)⟫_ℝ ≠ 0
  actb : ∀ k ∈ K, ⟪x v, x (b k)⟫_ℝ ≠ 0
  orth : ∀ k ∈ K, ⟪x (a k), x (b k)⟫_ℝ = 0
  hit : ∀ f : Finset V → V, (∀ t ∈ F, f t ∈ t ∧ ⟪x v, x (f t)⟫_ℝ ≠ 0) →
    ∃ k ∈ K, (∃ t ∈ F, A k t ∧ f t = a k) ∧ ∃ s ∈ F, B k s ∧ f s = b k
  blockA : ∀ k ∈ K, ∀ t ∈ F, A k t → a k ∈ t → b k ∉ t → Bl t (a k) (b k)
  blockB : ∀ k ∈ K, ∀ t ∈ F, B k t → b k ∈ t → a k ∉ t → Bl t (b k) (a k)
  once : ∀ k ∈ K, ∀ l ∈ K, ∀ t ∈ F, ∀ s ∈ F, A k t → a k ∈ t → B k s → b k ∈ s →
    (A l t ∧ a l = a k ∧ B l s ∧ b l = b k) ∨ (B l t ∧ b l = a k ∧ A l s ∧ a l = b k) → k = l

/-- The gaps to repair, and the rays that repair them: `u g` has no blocker on the side of the gap. -/
structure Gapped (x : V → E) (v : V) (F : Finset (Finset V)) (Bl : Finset V → V → V → Prop) (G : Finset (Finset V × Bool))
    (u : Finset V × Bool → V) (h : Finset V → V) : Prop where
  mem : ∀ g ∈ G, g.1 ∈ F
  memu : ∀ g ∈ G, u g ∈ g.1
  actu : ∀ g ∈ G, ⟪x v, x (u g)⟫_ℝ ≠ 0
  memh : ∀ g ∈ G, h g.1 ∈ g.1
  h0 : ∀ g ∈ G, ⟪x v, x (h g.1)⟫_ℝ = 0
  lacks : ∀ g ∈ G, ∀ y, Bl g.1 (u g) y → ¬Side x v (h g.1) g.2 y

/-- One active ray lies in at most one pair context. -/
theorem only_pair (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) {t s : Finset V} (ht : t ∈ F) (hs : s ∈ F) (Tt : Touched x v t)
    (Ts : Touched x v s) {a : V} (ha : ⟪x v, x a⟫_ℝ ≠ 0) (h1 : a ∈ t) (h2 : a ∈ s) : t = s := by
  by_contra e
  exact ha (touched_share hx (hF t ht).1 (hF s hs).1 (hF t ht).2 (hF s hs).2 Tt Ts e h1 h2)

/-- A ray outside a pair context that is orthogonal to one of its active rays lies on one of the two sides. -/
theorem side_or (hx : IsRays x) {t : Finset V} (tb : IsBase x t) {u h y : V} (hu : u ∈ t) (hh : h ∈ t) (uh : u ≠ h) (hy : y ∉ t)
    (ay : ⟪x v, x y⟫_ℝ ≠ 0) (uy : ⟪x u, x y⟫_ℝ = 0) (up : Bool) : Side x v h up y ∨ Side x v h (!up) y := by
  have : ⟪x h, x y⟫_ℝ ≠ 0 := fun e =>
    uh (separate hx tb hy hu hh (by rw [real_inner_comm]; exact uy) (by rw [real_inner_comm]; exact e))
  have := mul_ne_zero this ay
  unfold Side
  cases up <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
  · exact lt_or_gt_of_ne this
  · exact (lt_or_gt_of_ne this).symm

theorem side_uniq {h y : V} {up up' : Bool} (h1 : Side x v h up y) (h2 : Side x v h up' y) : up = up' := by
  unfold Side at h1 h2
  cases up <;> cases up' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢ <;> linarith

section
variable {Bl : Finset V → V → V → Prop} {G : Finset (Finset V × Bool)} {u : Finset V × Bool → V} {h : Finset V → V}
variable {dir pole : E → UnitAddCircle} {p θ Γ : ℝ} {w : ℝ → ℝ}

theorem Gapped.touched (HG : Gapped x v F Bl G u h) {g : Finset V × Bool} (hg : g ∈ G) : Touched x v g.1 := ⟨h g.1, HG.memh g hg, HG.h0 g hg⟩

theorem Gapped.trio (HG : Gapped x v F Bl G u h) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) {g : Finset V × Bool} (hg : g ∈ G) :
    ∃ w, Trio x v g.1 (u g) w (h g.1) :=
  exists_trio hx (hF _ (HG.mem g hg)).1 (hF _ (HG.mem g hg)).2 (HG.memu g hg) (HG.memh g hg) (HG.actu g hg) (HG.h0 g hg)

/-- The points at which the ray `a` is added, through a base in `A`. -/
def plus (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (G : Finset (Finset V × Bool)) (u : Finset V × Bool → V)
    (h : Finset V → V) (A : Finset V → Prop) (a : V) : Set UnitAddCircle :=
  {y | ∃ g ∈ G, A g.1 ∧ u g = a ∧ y ∈ gap x dir pole p (rw' x v p θ w) g.1 (h g.1) g.2}

/-- What is missed after the repairs. -/
def rest (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (G : Finset (Finset V × Bool)) (h : Finset V → V)
    (t : Finset V) : Set UnitAddCircle :=
  {y | y ∈ miss x dir p (rw' x v p θ w) t ∧ ∀ up, (t, up) ∈ G → y ∉ gap x dir pole p (rw' x v p θ w) t (h t) up}

theorem width_active (R : Row p θ w Γ) (hx : IsRays x) {a : V} {y : UnitAddCircle}
    (hy : y ∈ ActivePairs.arc x dir p (rw' x v p θ w a) a) : ⟪x v, x a⟫_ℝ ≠ 0 := by
  intro h0
  have c0 : cosSq (x v) (x a) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx a).1 h' h0) (CapCircles.cosSq_nonneg' (x v) _)
  have : rw' x v p θ w a = 0 := by unfold rw' wd; rw [c0, nw_low R.nonneg]
  unfold ActivePairs.arc at hy
  rw [this, ite_eq_right (lt_irrefl _)] at hy
  exact hy

/-- **At every point** some base is still missed, or some contact is used by the enlarged choice. -/
theorem cover (R : Row p θ w Γ) (hx : IsRays x) {K : Finset κ} {a b : κ → V} {A B : κ → Finset V → Prop} (N : Net x v F Bl K a b A B)
    (HG : Gapped x v F Bl G u h) (y : UnitAddCircle) : (∃ t ∈ F, y ∈ rest x v dir pole p θ w G h t) ∨
      ∃ k ∈ K, y ∈ (ActivePairs.arc x dir p (rw' x v p θ w (a k)) (a k) ∪ plus x v dir pole p θ w G u h (A k) (a k)) ∩
        (ActivePairs.arc x dir p (rw' x v p θ w (b k)) (b k) ∪ plus x v dir pole p θ w G u h (B k) (b k)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have key : ∀ t, ∃ c, t ∈ F → c ∈ t ∧ ⟪x v, x c⟫_ℝ ≠ 0 ∧ (y ∈ ActivePairs.arc x dir p (rw' x v p θ w c) c ∨
      ∃ g ∈ G, g.1 = t ∧ u g = c ∧ y ∈ gap x dir pole p (rw' x v p θ w) g.1 (h g.1) g.2) := by
    intro t
    by_cases ht : t ∈ F
    swap
    · exact ⟨v, fun h => absurd h ht⟩
    by_cases hm : y ∈ miss x dir p (rw' x v p θ w) t
    · have := h1 t ht
      unfold rest at this
      rw [mem_ofPred_eq] at this
      push Not at this
      obtain ⟨up, hg, hy⟩ := this hm
      exact ⟨u (t, up), fun _ => ⟨HG.memu _ hg, HG.actu _ hg, Or.inr ⟨(t, up), hg, rfl, rfl, hy⟩⟩⟩
    · simp only [miss, mem_compl_iff, not_not, mem_iUnion, exists_prop] at hm
      obtain ⟨c, hc, hy⟩ := hm
      exact ⟨c, fun _ => ⟨hc, width_active R hx hy, Or.inl hy⟩⟩
  choose f hf using key
  obtain ⟨k, hk, ⟨t, ht, At, et⟩, s, hs, Bs, es⟩ := N.hit f fun t ht => ⟨(hf t ht).1, (hf t ht).2.1⟩
  refine h2 k hk ⟨?_, ?_⟩
  · rcases (hf t ht).2.2 with h | ⟨g, hg, rfl, e, hy⟩
    · left; rw [← et]; exact h
    · right; exact ⟨g, hg, At, e.trans et, hy⟩
  · rcases (hf s hs).2.2 with h | ⟨g, hg, rfl, e, hy⟩
    · left; rw [← es]; exact h
    · right; exact ⟨g, hg, Bs, e.trans es, hy⟩

/-- The end `a` is not added, or on exactly one gap `g`, and then `b` lies on the other side. -/
def One (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (G : Finset (Finset V × Bool)) (u : Finset V × Bool → V)
    (h : Finset V → V) (A : Finset V → Prop) (a b : V) (X : Set UnitAddCircle) : Prop :=
  X = ∅ ∨ ∃ g ∈ G, A g.1 ∧ u g = a ∧ b ∉ g.1 ∧ Side x v (h g.1) (!g.2) b ∧ X = gap x dir pole p (rw' x v p θ w) g.1 (h g.1) g.2

theorem One.added (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (HG : Gapped x v F Bl G u h) {A : Finset V → Prop} {a b : V}
    {X : Set UnitAddCircle} (hX : One x v dir pole p θ w G u h A a b X) : Added x v dir pole p θ w a b X := by
  rcases hX with rfl | ⟨g, hg, -, rfl, -, S, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨a', T⟩ := HG.trio hx hF hg
    exact Or.inr ⟨g.1, a', h g.1, g.2, T, S, rfl⟩

/-- One end: either some gap where it is added belongs to a base that also contains the other end, or `One`. -/
theorem one_end (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (HG : Gapped x v F Bl G u h) {A : Finset V → Prop} {a b : V}
    (ab : ⟪x a, x b⟫_ℝ = 0) (hb : ⟪x v, x b⟫_ℝ ≠ 0) (bl : ∀ t ∈ F, A t → a ∈ t → b ∉ t → Bl t a b) :
    (∃ g ∈ G, u g = a ∧ b ∈ g.1) ∨ One x v dir pole p θ w G u h A a b (plus x v dir pole p θ w G u h A a) := by
  by_cases h1 : ∃ g ∈ G, u g = a ∧ b ∈ g.1
  · exact Or.inl h1
  right
  push Not at h1
  by_cases h2 : ∃ g ∈ G, A g.1 ∧ u g = a
  swap
  · left
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨g, hg, k1, k2, -⟩
    exact h2 ⟨g, hg, k1, k2⟩
  obtain ⟨g, hg, k1, rfl⟩ := h2
  have sd : ∀ g' ∈ G, A g'.1 → u g' = u g → Side x v (h g'.1) (!g'.2) b := fun g' hg' k k' => by
    have bg := h1 g' hg' k'
    have uh : u g' ≠ h g'.1 := fun e => HG.actu g' hg' (by rw [e]; exact HG.h0 g' hg')
    refine (side_or hx (hF _ (HG.mem g' hg')).1 (HG.memu g' hg') (HG.memh g' hg') uh bg hb (by rw [k']; exact ab) g'.2).resolve_left ?_
    exact HG.lacks g' hg' b (by rw [k']; exact bl g'.1 (HG.mem g' hg') k (k' ▸ HG.memu g' hg') bg)
  refine Or.inr ⟨g, hg, k1, rfl, h1 g hg rfl, sd g hg k1 rfl, ?_⟩
  ext y
  refine ⟨?_, fun hy => ⟨g, hg, k1, rfl, hy⟩⟩
  rintro ⟨g', hg', k3, k4, hy⟩
  have e1 : g'.1 = g.1 := only_pair hx hF (HG.mem g' hg') (HG.mem g hg) (HG.touched hg') (HG.touched hg) (HG.actu g hg)
    (k4 ▸ HG.memu g' hg') (HG.memu g hg)
  have s1 := sd g' hg' k3 k4
  have s2 := sd g hg k1 rfl
  have e2 : g'.2 = g.2 := by
    rw [e1] at s1
    simpa using side_uniq s1 s2
  rw [e1, e2] at hy
  exact hy

/-- **The clash of a contact**: both ends are in the enlarged choice.  Each end is added on at most one gap, with the other end on the other side;
or no added end matters. -/
theorem clash_cases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (HG : Gapped x v F Bl G u h) {A B : Finset V → Prop} {a b : V}
    (ab : ⟪x a, x b⟫_ℝ = 0) (ha : ⟪x v, x a⟫_ℝ ≠ 0) (hb : ⟪x v, x b⟫_ℝ ≠ 0) (blA : ∀ t ∈ F, A t → a ∈ t → b ∉ t → Bl t a b)
    (blB : ∀ t ∈ F, B t → b ∈ t → a ∉ t → Bl t b a) :
    ∃ X Y, One x v dir pole p θ w G u h A a b X ∧ One x v dir pole p θ w G u h B b a Y ∧
      (ActivePairs.arc x dir p (rw' x v p θ w a) a ∪ plus x v dir pole p θ w G u h A a) ∩
        (ActivePairs.arc x dir p (rw' x v p θ w b) b ∪ plus x v dir pole p θ w G u h B b) ⊆
      (ActivePairs.arc x dir p (rw' x v p θ w a) a ∪ X) ∩ (ActivePairs.arc x dir p (rw' x v p θ w b) b ∪ Y) := by
  have ba : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  -- the case of two active rays of one pair context
  have same : ∀ t ∈ F, Touched x v t → a ∈ t → b ∈ t →
      (ActivePairs.arc x dir p (rw' x v p θ w a) a ∪ plus x v dir pole p θ w G u h A a) ∩
        (ActivePairs.arc x dir p (rw' x v p θ w b) b ∪ plus x v dir pole p θ w G u h B b) ⊆
      (ActivePairs.arc x dir p (rw' x v p θ w a) a ∪ ∅) ∩ (ActivePairs.arc x dir p (rw' x v p θ w b) b ∪ ∅) := by
    intro t ht tt at' bt
    have ms : ∀ {c d : V} {C : Finset V → Prop} {y}, c ∈ t → d ∈ t → ⟪x v, x c⟫_ℝ ≠ 0 → y ∈ plus x v dir pole p θ w G u h C c →
        y ∉ ActivePairs.arc x dir p (rw' x v p θ w d) d := by
      rintro c d C y ct dt ac ⟨g, hg, -, rfl, hy⟩ h'
      have e : g.1 = t := only_pair hx hF (HG.mem g hg) ht (HG.touched hg) tt ac (HG.memu g hg) ct
      rw [e] at hy
      have := hy.1
      simp only [miss, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and] at this
      exact this d dt h'
    rintro y ⟨h1 | h1, h2 | h2⟩
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact absurd h1 (ms bt at' hb h2)
    · exact absurd h2 (ms at' bt ha h1)
    · exfalso
      obtain ⟨g, hg, -, e1, hy⟩ := h1
      obtain ⟨g', hg', -, e2, hy'⟩ := h2
      have q1 : g.1 = t := only_pair hx hF (HG.mem g hg) ht (HG.touched hg) tt ha (e1 ▸ HG.memu g hg) at'
      have q2 : g'.1 = t := only_pair hx hF (HG.mem g' hg') ht (HG.touched hg') tt hb (e2 ▸ HG.memu g' hg') bt
      have q3 : g = g' := Prod.ext (q1.trans q2.symm) (half_disj hy.2 (by rw [q1, ← q2]; exact hy'.2))
      have : a = b := by rw [← e1, ← e2, q3]
      rw [this] at ab
      exact hx.ne_zero b (inner_self_eq_zero.1 ab)
  rcases one_end (dir := dir) (pole := pole) (p := p) (θ := θ) (w := w) hx hF HG ab hb blA with ⟨g, hg, e, bg⟩ | h1
  · exact ⟨∅, ∅, Or.inl rfl, Or.inl rfl, same g.1 (HG.mem g hg) (HG.touched hg) (e ▸ HG.memu g hg) bg⟩
  rcases one_end (dir := dir) (pole := pole) (p := p) (θ := θ) (w := w) hx hF HG ba ha blB with ⟨g, hg, e, ag⟩ | h2
  · exact ⟨∅, ∅, Or.inl rfl, Or.inl rfl, same g.1 (HG.mem g hg) (HG.touched hg) ag (e ▸ HG.memu g hg)⟩
  exact ⟨_, _, h1, h2, le_rfl⟩

/-- The measure of a clash: the old price, and the meeting of the two free gaps. -/
theorem clash_le (R : Row p θ w Γ) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hd : Dirs x v dir pole) (HG : Gapped x v F Bl G u h)
    {A B : Finset V → Prop} {a b : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ha : ⟪x v, x a⟫_ℝ ≠ 0) (hb : ⟪x v, x b⟫_ℝ ≠ 0) {X Y Z : Set UnitAddCircle}
    (hX : One x v dir pole p θ w G u h A a b X) (hY : One x v dir pole p θ w G u h B b a Y)
    (hZ : Z ⊆ (ActivePairs.arc x dir p (rw' x v p θ w a) a ∪ X) ∩ (ActivePairs.arc x dir p (rw' x v p θ w b) b ∪ Y)) :
    p * volume.real Z ≤ ovt p w (cosSq (x v) (x a)) (cosSq (x v) (x b)) + p * volume.real (X ∩ Y) := by
  have c := clash R hx hd ab ha hb (hX.added hx hF HG) (hY.added hx hF HG)
  set P := ActivePairs.arc x dir p (rw' x v p θ w a) a
  set Q := ActivePairs.arc x dir p (rw' x v p θ w b) b
  have : Z ⊆ ((P ∩ Q ∪ X ∩ Q) ∪ P ∩ Y) ∪ X ∩ Y := by
    intro y hy
    obtain ⟨h1 | h1, h2 | h2⟩ := hZ hy
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inr ⟨h1, h2⟩
  have := (vol_mono this).trans ((vol_union _ _).trans (add_le_add ((vol_union _ _).trans (add_le_add (vol_union _ _) le_rfl)) le_rfl))
  have := mul_le_mul_of_nonneg_left this R.p_pos.le
  linarith
end

/-! ### Counting blocked gaps -/

/-- **Points in blocked gaps.**  If any nonempty set of `n` of the sets `B t`, `t ∈ M`, has at most `n - 1` of the listed pairs inside it, then
the measures of the `B t` pay for their union and for all listed intersections. -/
theorem union_add_inter {τ : Type} [DecidableEq τ] {M : Finset τ} {S : τ → Set UnitAddCircle} (hS : ∀ t ∈ M, MeasurableSet (S t))
    {K : Finset κ} {f g : κ → τ} (hf : ∀ k ∈ K, f k ∈ M) (hg : ∀ k ∈ K, g k ∈ M)
    (thin : ∀ T ⊆ M, T.Nonempty → (K.filter fun k => f k ∈ T ∧ g k ∈ T).card + 1 ≤ T.card) :
    volume.real (⋃ t ∈ M, S t) + ∑ k ∈ K, volume.real (S (f k) ∩ S (g k)) ≤ ∑ t ∈ M, volume.real (S t) := by
  classical
  have ind : ∀ X : Set UnitAddCircle, MeasurableSet X → Integrable (X.indicator (1 : UnitAddCircle → ℝ)) volume := fun X hX =>
    (integrable_const (1 : ℝ)).indicator hX
  have mU : MeasurableSet (⋃ t ∈ M, S t) := Finset.measurableSet_biUnion _ hS
  have mI : ∀ k ∈ K, MeasurableSet (S (f k) ∩ S (g k)) := fun k hk => (hS _ (hf k hk)).inter (hS _ (hg k hk))
  rw [← integral_indicator_one mU, Finset.sum_congr rfl fun k hk => (integral_indicator_one (mI k hk)).symm,
    Finset.sum_congr rfl fun t ht => (integral_indicator_one (hS t ht)).symm, ← integral_finsetSum _ fun k hk => ind _ (mI k hk),
    ← integral_finsetSum _ fun t ht => ind _ (hS t ht), ← integral_add (ind _ mU) (integrable_finsetSum _ fun k hk => ind _ (mI k hk))]
  refine integral_mono ((ind _ mU).add (integrable_finsetSum _ fun k hk => ind _ (mI k hk)))
    (integrable_finsetSum _ fun t ht => ind _ (hS t ht)) fun y => ?_
  let T := M.filter fun t => y ∈ S t
  have e1 : ∑ t ∈ M, (S t).indicator (1 : UnitAddCircle → ℝ) y = T.card := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun t _ => by simp [indicator_apply]
  have e2 : ∑ k ∈ K, (S (f k) ∩ S (g k)).indicator (1 : UnitAddCircle → ℝ) y = (K.filter fun k => f k ∈ T ∧ g k ∈ T).card := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [indicator_apply, mem_inter_iff, T, Finset.mem_filter, hf k hk, hg k hk, true_and, Pi.one_apply]
  change _ + _ ≤ _
  simp only [e1, e2]
  by_cases h : y ∈ ⋃ t ∈ M, S t
  · rw [indicator_of_mem h, Pi.one_apply]
    simp only [mem_iUnion, exists_prop] at h
    obtain ⟨t, ht, hy⟩ := h
    have := thin T (Finset.filter_subset _ _) ⟨t, Finset.mem_filter.2 ⟨ht, hy⟩⟩
    have : (((K.filter fun k => f k ∈ T ∧ g k ∈ T).card + 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast this
    push_cast at this; linarith
  · rw [indicator_of_notMem h, zero_add]
    have : (K.filter fun k => f k ∈ T ∧ g k ∈ T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k hk ⟨h1, -⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h1
      exact h (mem_iUnion₂.2 ⟨_, h1, h2⟩)
    rw [this]; simp

end TwoSidedRepairs
