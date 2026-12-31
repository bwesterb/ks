import TwoConflicts.Main

/-!
# Controls: eighteen rays in whole numbers

The rays of `agents/mathmodel/FORTY/P14/ex-three.txt`: six disjoint bases `{i, i+6, i+12}`, and no other three
rays are orthogonal two by two.  All checks are done by the kernel on whole numbers (`decide +kernel`).

* `three_conflicts_fail`: with the strength `18 - i` there are exactly three conflicts, each of the six bases
  has a private alternative that passes (S1) (the rays 6 to 11), and after **every** one of the eight switches
  of one end per conflict a conflict is left.  So the theorem for two conflicts does not extend to three with
  given alternatives.
* `hypotheses_met`, `control_colourable`: with ray 4 made the weakest there are exactly two conflicts on four
  bases with four private alternatives that pass (S1): the hypotheses of `private_space_theorem` hold.
-/

open scoped InnerProductSpace
open TriangleRules
open TwoWinners (Winner Separate)

namespace TwoConflicts.Examples

/-! ### Whole-number rays -/

def dot (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- The vector `(a, b, c)`. -/
noncomputable def vec (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

theorem inner_vec (p q : ℤ × ℤ × ℤ) : ⟪vec p, vec q⟫_ℝ = (dot p q : ℝ) := by
  simp only [vec, dot, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The eighteen vectors. -/
def z (i : Fin 18) : ℤ × ℤ × ℤ :=
  [((1 : ℤ), (2 : ℤ), (2 : ℤ)), (2, 2, -3), (1, -1, 2), (3, 1, -1), (0, 1, -2), (1, -2, -1),
   (0, 1, -1), (1, -1, 0), (1, -1, -1), (0, 1, 1), (2, 2, 1), (1, 1, -1),
   (4, -1, -1), (3, 3, 4), (1, 1, 0), (2, -3, 3), (5, -4, -2), (1, 0, 1)].getD i.val (0, 0, 0)

/-- The eighteen rays in space. -/
noncomputable def ray (i : Fin 18) : E := vec (z i)

/-- The right angles, by whole numbers. -/
def G18 : SimpleGraph (Fin 18) where
  Adj i j := i ≠ j ∧ dot (z i) (z j) = 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [← h.2]; simp only [dot]; ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G18.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ dot (z i) (z j) = 0))

/-- The right angles of the rays in space are those of the whole numbers. -/
theorem orth_eq : orthGraph ray = G18 := by
  ext i j
  rw [orthGraph_adj]
  show _ ↔ i ≠ j ∧ dot (z i) (z j) = 0
  rw [ray, ray, inner_vec]
  exact and_congr Iff.rfl Int.cast_eq_zero

/-- The six bases. -/
def base (i : Fin 6) : Finset (Fin 18) :=
  {⟨i.val, by omega⟩, ⟨i.val + 6, by omega⟩, ⟨i.val + 12, by omega⟩}

/-- The list of the six bases. -/
def T18 : Finset (Finset (Fin 18)) := Finset.univ.image base

/-- The strength of ex-three.txt: ray 0 is the strongest. -/
def f18 (i : Fin 18) : ℕ := 18 - i.val

/-- The same with ray 4 made the weakest. -/
def f18' (i : Fin 18) : ℕ := if i.val = 4 then 0 else 18 - i.val

/-- The alternative of base `i`: the ray `i + 6`. -/
def alt (i : Fin 6) : Fin 18 := ⟨i.val + 6, by omega⟩

/-- One alternative for each of the three conflicts `(base 0, base 1)`, `(base 2, base 3)`, `(base 4, base 5)`:
`false` chooses the first base, `true` the second. -/
def picks (e₀ e₁ e₂ : Bool) : Finset (Fin 18) :=
  {alt (if e₀ then 1 else 0), alt (if e₁ then 3 else 2), alt (if e₂ then 5 else 4)}

/-! ### The same notions with the bases numbered, for the kernel -/

/-- `Conflict` for `base i`, `base j`. -/
def ConflictI (f : Fin 18 → ℕ) (i j : Fin 6) : Prop :=
  (∀ w ∈ base i, w ∉ base j) ∧ ∃ a b, Winner f (base i) a ∧ Winner f (base j) b ∧ G18.Adj a b

def WinsI (f : Fin 18 → ℕ) (g : Fin 18) : Prop := ∃ i : Fin 6, Winner f (base i) g

def ExtraI (a g : Fin 18) : Prop := G18.Adj a g ∧ ∀ i : Fin 6, ¬(a ∈ base i ∧ g ∈ base i)

def S1I (f : Fin 18 → ℕ) (a : Fin 18) : Prop := ∀ g, ExtraI a g → ¬WinsI f g

/-- After the choice `e₀ e₁ e₂`, two chosen rays at a right angle win their bases `base i`, `base j`. -/
def Fails (e₀ e₁ e₂ : Bool) (i j : Fin 6) (p q : Fin 18) : Prop :=
  (∀ w ∈ base i, w ∉ base j) ∧ p ∈ picks e₀ e₁ e₂ ∧ q ∈ picks e₀ e₁ e₂ ∧ p ∈ base i ∧ q ∈ base j ∧
    (∀ w ∈ base i, w ≠ p → w ∉ picks e₀ e₁ e₂) ∧ (∀ w ∈ base j, w ≠ q → w ∉ picks e₀ e₁ e₂) ∧ G18.Adj p q

instance (f : Fin 18 → ℕ) (t : Finset (Fin 18)) (v : Fin 18) : Decidable (Winner f t v) := by
  unfold Winner; infer_instance

instance (f : Fin 18 → ℕ) (i j : Fin 6) : Decidable (ConflictI f i j) := by
  unfold ConflictI; infer_instance

instance (f : Fin 18 → ℕ) (g : Fin 18) : Decidable (WinsI f g) := by
  unfold WinsI; infer_instance

instance (a g : Fin 18) : Decidable (ExtraI a g) := by
  unfold ExtraI; infer_instance

instance (f : Fin 18 → ℕ) (a : Fin 18) : Decidable (S1I f a) := by
  unfold S1I; infer_instance

instance (e₀ e₁ e₂ : Bool) (i j : Fin 6) (p q : Fin 18) : Decidable (Fails e₀ e₁ e₂ i j p q) := by
  unfold Fails; infer_instance

theorem base_mem (i : Fin 6) : base i ∈ T18 := Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem conflict_iff (f : Fin 18 → ℕ) (i j : Fin 6) : Conflict G18 T18 f (base i) (base j) ↔ ConflictI f i j := by
  unfold Conflict ConflictI
  rw [Finset.disjoint_left]
  simp [base_mem]

theorem s1_iff (f : Fin 18 → ℕ) (a : Fin 18) : S1 G18 T18 f a ↔ S1I f a := by
  simp only [S1, S1I, Extra, ExtraI, Wins, WinsI, T18, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and]

theorem private_of {a : Fin 18} {k : Fin 6} (ha : a ∈ base k) (h : ∀ i : Fin 6, a ∈ base i → i = k) :
    PrivateIn T18 (base k) a := by
  refine ⟨ha, fun F hF aF => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
  rw [h i aF]

/-! ### The rays -/

theorem isRays : BowTies.IsRays ray := by
  have h : ∀ i j : Fin 18, dot (z i) (z i) ≠ 0 ∧
      (i ≠ j → dot (z i) (z i) * dot (z j) (z j) ≠ dot (z i) (z j) ^ 2) := by decide +kernel
  refine ⟨fun i e => (h i i).1 ?_, fun i j hij r e => (h i j).2 hij ?_⟩
  · have := inner_vec (z i) (z i)
    rw [show vec (z i) = 0 from e, inner_zero_left] at this
    exact_mod_cast this.symm
  · have e : vec (z j) = r • vec (z i) := e
    have h1 := inner_vec (z i) (z j)
    have h2 := inner_vec (z j) (z j)
    have h3 := inner_vec (z i) (z i)
    rw [e, real_inner_smul_right, h3] at h1
    rw [e, real_inner_smul_right, real_inner_smul_left, h3] at h2
    have : (dot (z i) (z i) : ℝ) * dot (z j) (z j) = (dot (z i) (z j) : ℝ) ^ 2 := by rw [← h1, ← h2]; ring
    exact_mod_cast this

theorem bases : Turns.Bases ray T18 := by
  have h : ∀ i : Fin 6, (base i).card = 3 ∧ ∀ a ∈ base i, ∀ b ∈ base i, a ≠ b → G18.Adj a b := by decide +kernel
  intro B hB
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
  rw [orth_eq, SimpleGraph.isNClique_iff]
  exact ⟨fun a ha b hb ne => (h i).2 a ha b hb ne, (h i).1⟩

/-- No other three rays are orthogonal two by two. -/
theorem all_bases : ∀ t, (orthGraph ray).IsNClique 3 t → t ∈ T18 := by
  have h : ∀ a b c : Fin 18, G18.Adj a b → G18.Adj a c → G18.Adj b c →
      ∃ i : Fin 6, a ∈ base i ∧ b ∈ base i ∧ c ∈ base i := by decide +kernel
  have hcard : ∀ i : Fin 6, (base i).card = 3 := by decide +kernel
  intro t ht
  have hc := ht.card_eq
  rw [orth_eq, SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := ht
  obtain ⟨i, ha, hb, hc'⟩ := h a b c ab ac bc
  have hsub : ({a, b, c} : Finset (Fin 18)) ⊆ base i := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hi : (base i).card = 3 := hcard i
  rw [Finset.eq_of_subset_of_card_le hsub (by rw [hi, hc])]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-! ### Three conflicts: every switch fails -/

/-- A promoted ray wins its base if no other ray of the base is promoted; two such rays at a right angle in
disjoint bases are a conflict. -/
theorem conflict_of_promoted {V α β : Type} [LT α] [LT β] {G : SimpleGraph V} {T : Finset (Finset V)}
    {f : V → α} {g : V → β} {P : Set V} (hg : Promoted P f g) {F D : Finset V} {p q : V} (hF : F ∈ T)
    (hD : D ∈ T) (hd : Disjoint F D) (hp : p ∈ P) (hq : q ∈ P) (hpF : p ∈ F) (hqD : q ∈ D)
    (oF : ∀ w ∈ F, w ≠ p → w ∉ P) (oD : ∀ w ∈ D, w ≠ q → w ∉ P) (hpq : G.Adj p q) : Conflict G T g F D :=
  ⟨hF, hD, hd, p, q, ⟨hpF, fun w hw hne => hg.1 p hp w (oF w hw hne)⟩,
    ⟨hqD, fun w hw hne => hg.1 q hq w (oD w hw hne)⟩, hpq⟩

/-- **Three conflicts with given alternatives: every switch fails** (ex-three.txt).  Eighteen different rays
in whole numbers; the six bases are all the orthogonal triples; the strength has no ties; the conflicts are
exactly `(base 0, base 1)`, `(base 2, base 3)`, `(base 4, base 5)`; the ray `alt i` lies in `base i` and in
no other base and passes (S1); and whichever alternative is chosen for each conflict, every strength with the
three chosen rays moved to the top has a conflict. -/
theorem three_conflicts_fail :
    BowTies.IsRays ray ∧ Turns.Bases ray T18 ∧ (∀ t, (orthGraph ray).IsNClique 3 t → t ∈ T18) ∧
    Function.Injective f18 ∧
    (∀ i j : Fin 6, Conflict (orthGraph ray) T18 f18 (base i) (base j) ↔ i ≠ j ∧ i.val / 2 = j.val / 2) ∧
    (∀ i : Fin 6, PrivateIn T18 (base i) (alt i) ∧ S1 (orthGraph ray) T18 f18 (alt i)) ∧
    ∀ (e₀ e₁ e₂ : Bool) (g : Fin 18 → ℕ), Promoted (↑(picks e₀ e₁ e₂) : Set (Fin 18)) f18 g →
      ∃ A B, Conflict (orthGraph ray) T18 g A B := by
  refine ⟨isRays, bases, all_bases, by decide +kernel, ?_, ?_, ?_⟩
  · have h : ∀ i j : Fin 6, ConflictI f18 i j ↔ i ≠ j ∧ i.val / 2 = j.val / 2 := by decide +kernel
    intro i j
    rw [orth_eq, conflict_iff, h]
  · have h : ∀ i : Fin 6, alt i ∈ base i ∧ (∀ k : Fin 6, alt i ∈ base k → k = i) ∧ S1I f18 (alt i) := by
      decide +kernel
    intro i
    rw [orth_eq, s1_iff]
    exact ⟨private_of (h i).1 (h i).2.1, (h i).2.2⟩
  · rw [orth_eq]
    have h : ∀ e₀ e₁ e₂ : Bool, ∃ i j : Fin 6, ∃ p q : Fin 18, Fails e₀ e₁ e₂ i j p q := by decide +kernel
    intro e₀ e₁ e₂ g hg
    obtain ⟨i, j, p, q, hd, hp, hq, hpi, hqj, oi, oj, hpq⟩ := h e₀ e₁ e₂
    exact ⟨base i, base j, conflict_of_promoted hg (base_mem i) (base_mem j) (Finset.disjoint_left.2 hd)
      (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpi hqj
      (fun w hw ne => fun h => oi w hw ne (Finset.mem_coe.1 h))
      (fun w hw ne => fun h => oj w hw ne (Finset.mem_coe.1 h)) hpq⟩

/-! ### Two conflicts: the hypotheses can be met -/

/-- **The hypotheses of `private_space_theorem` can be met**: the same eighteen rays with ray 4 made the
weakest.  Exactly two conflicts, `(base 0, base 1)` and `(base 2, base 3)`; the rays 6, 13, 8, 9 are private in
these four bases and pass (S1). -/
theorem hypotheses_met :
    BowTies.IsRays ray ∧ Turns.Bases ray T18 ∧ Function.Injective f18' ∧
    Conflict (orthGraph ray) T18 f18' (base 0) (base 1) ∧ Conflict (orthGraph ray) T18 f18' (base 2) (base 3) ∧
    OnlyConflicts (orthGraph ray) T18 f18' (base 0) (base 1) (base 2) (base 3) ∧
    PrivateIn T18 (base 0) 6 ∧ PrivateIn T18 (base 1) 13 ∧ PrivateIn T18 (base 2) 8 ∧ PrivateIn T18 (base 3) 9 ∧
    ∀ p ∈ ({6, 13, 8, 9} : Set (Fin 18)), S1 (orthGraph ray) T18 f18' p := by
  have hc : ∀ i j : Fin 6, ConflictI f18' i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by decide +kernel
  have hp : (6 : Fin 18) ∈ base 0 ∧ (∀ i : Fin 6, (6 : Fin 18) ∈ base i → i = 0) ∧
      (13 : Fin 18) ∈ base 1 ∧ (∀ i : Fin 6, (13 : Fin 18) ∈ base i → i = 1) ∧
      (8 : Fin 18) ∈ base 2 ∧ (∀ i : Fin 6, (8 : Fin 18) ∈ base i → i = 2) ∧
      (9 : Fin 18) ∈ base 3 ∧ (∀ i : Fin 6, (9 : Fin 18) ∈ base i → i = 3) := by decide +kernel
  have hs : S1I f18' 6 ∧ S1I f18' 13 ∧ S1I f18' 8 ∧ S1I f18' 9 := by decide +kernel
  obtain ⟨p1, p1', p2, p2', p3, p3', p4, p4'⟩ := hp
  rw [orth_eq]
  refine ⟨isRays, bases, by decide +kernel, (conflict_iff _ _ _).2 ((hc 0 1).2 (Or.inl ⟨rfl, rfl⟩)),
    (conflict_iff _ _ _).2 ((hc 2 3).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_, private_of p1 p1',
    private_of p2 p2', private_of p3 p3', private_of p4 p4', ?_⟩
  · intro A B c
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 c.1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 c.2.1
    rcases (hc i j).1 ((conflict_iff _ _ _).1 c) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro p (rfl | rfl | rfl | rfl)
    exacts [(s1_iff _ _).2 hs.1, (s1_iff _ _).2 hs.2.1, (s1_iff _ _).2 hs.2.2.1, (s1_iff _ _).2 hs.2.2.2]

/-- The conclusion for this case: the eighteen rays have a colouring. -/
theorem control_colourable : ¬GraphUncolourable (orthGraph ray) T18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hypotheses_met
  exact private_space_theorem ray T18 f18' (base 0) (base 1) (base 2) (base 3) 6 13 8 9 h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11

/-- **Two conflicts are needed**: in the system with three conflicts no switch of one end per conflict gives a
strength without conflict (the form of `RepairTheorem` with three conflicts is false for given alternatives). -/
theorem no_switch_for_three : ¬∃ (e₀ e₁ e₂ : Bool) (g : Fin 18 → ℕ),
    Promoted (↑(picks e₀ e₁ e₂) : Set (Fin 18)) f18 g ∧ ∀ A B, ¬Conflict (orthGraph ray) T18 g A B := by
  rintro ⟨e₀, e₁, e₂, g, hg, hn⟩
  obtain ⟨A, B, c⟩ := three_conflicts_fail.2.2.2.2.2.2 e₀ e₁ e₂ g hg
  exact hn A B c

end TwoConflicts.Examples
