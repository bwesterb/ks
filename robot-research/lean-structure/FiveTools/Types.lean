import FiveTools.Lift

/-! # Five selections that miss one base: the two patterns of blockers (064p) and the nineteen types of witnesses (064q) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling

namespace FiveTools

attribute [local irreducible] R

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V}

/-- **Five rays `z 0, …, z 4` that hit every base except `t₀`**, whose rays are the axes `ax 0, ax 1, ax 2`; `pat n` is the axis that `z n` blocks, `none` for an interior. -/
structure Five (x : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (pat : Fin 5 → Option (Fin 3)) (z : Fin 5 → V) (ax : Fin 3 → V) : Prop where
  sys : System x F
  base : IsBase x t₀
  mem : ∀ j, ax j ∈ t₀
  perp : ∀ i j, i ≠ j → ⟪x (ax i), x (ax j)⟫_ℝ = 0
  inj : ∀ m n, m ≠ n → z m ≠ z n
  non : ∀ m n, m ≠ n → ⟪x (z m), x (z n)⟫_ℝ ≠ 0
  block : ∀ n j, ⟪x (z n), x (ax j)⟫_ℝ = 0 ↔ pat n = some j
  hit : ∀ t ∈ F, t ≠ t₀ → ∃ n, z n ∈ t

/-- One blocker at every axis and two interiors. -/
def single : Fin 5 → Option (Fin 3) := ![some 0, some 1, some 2, none, none]

/-- Two blockers at the last axis and one interior. -/
def double : Fin 5 → Option (Fin 3) := ![some 0, some 1, some 2, some 2, none]

/-- Renaming. -/
theorem Five.perm {pat pat' : Fin 5 → Option (Fin 3)} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ pat z ax) {σ : Fin 5 → Fin 5} {τ : Fin 3 → Fin 3} (hσ : ∀ m n, m ≠ n → σ m ≠ σ n) (hs : ∀ n, ∃ m, σ m = n)
    (hτ : ∀ m n, m ≠ n → τ m ≠ τ n) (h : ∀ n j, pat (σ n) = some (τ j) ↔ pat' n = some j) : Five x F t₀ pat' (fun n => z (σ n)) fun j => ax (τ j) where
  sys := k.sys
  base := k.base
  mem j := k.mem _
  perp i j n := k.perp _ _ (hτ i j n)
  inj m n h := k.inj _ _ (hσ m n h)
  non m n h := k.non _ _ (hσ m n h)
  block n j := (k.block _ _).trans (h n j)
  hit t ht n := by obtain ⟨m, hm⟩ := k.hit t ht n; obtain ⟨l, rfl⟩ := hs m; exact ⟨l, hm⟩

/-- **The two patterns** (064p, without the counts of bases). -/
theorem patterns (hs : System x F) {S : Finset V} (hS : Sel x S) (c5 : S.card = 5) (hm : missed F S = {t₀}) :
    ∃ z ax, (Five x F t₀ single z ax ∨ Five x F t₀ double z ax) ∧ ∀ n, z n ∈ S := by
  classical
  have hx := hs.rays
  obtain ⟨tF, off⟩ := mem_missed.1 (show t₀ ∈ missed F S by rw [hm]; simp)
  have h0 := hs.base t₀ tF
  have hit : ∀ t ∈ F, t ≠ t₀ → ∃ s ∈ S, s ∈ t := fun t ht n => by
    by_contra c
    push Not at c
    have : t ∈ missed F S := mem_missed.2 ⟨ht, fun s h h' => c s h' h⟩
    rw [hm] at this; exact n (Finset.mem_singleton.1 this)
  have offs : ∀ s ∈ S, s ∉ t₀ := fun s h h' => by
    first | exact off s h h' | exact off s h' h | exact Finset.disjoint_left.1 off h h' | exact Finset.disjoint_right.1 off h h'
  obtain ⟨e, he⟩ : t₀.Nonempty := Finset.card_pos.1 (by rw [h0.card_eq]; norm_num)
  obtain ⟨f, hf, g, hg, ef, eg, fg, all⟩ := StarFilling.base_split h0 he
  let ax : Fin 3 → V := ![e, f, g]
  have am : ∀ j, ax j ∈ t₀ := by intro j; fin_cases j; exacts [he, hf, hg]
  have ao : ∀ i j, i ≠ j → ⟪x (ax i), x (ax j)⟫_ℝ = 0 := by
    intro i j n; fin_cases i <;> fin_cases j
    exacts [(n rfl).elim, ef, eg, isy ef, (n rfl).elim, fg, isy eg, isy fg, (n rfl).elim]
  have ai : ∀ i j, i ≠ j → ax i ≠ ax j := fun i j n e => by have := ao i j n; rw [e] at this; exact (self_pos hx _).ne' this
  have nb : ∀ s ∈ S, ∀ i j, ⟪x s, x (ax i)⟫_ℝ = 0 → ⟪x s, x (ax j)⟫_ℝ = 0 → i = j := fun s h i j h1 h2 => by
    by_contra n; exact offs s h (third_mem hx h0 (am i) (am j) (ai i j n) h1 h2)
  have sel : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha b hb n => hS a ha b hb n
  -- every axis is blocked
  have bl : ∀ j, ∃ s ∈ S, ⟪x s, x (ax j)⟫_ℝ = 0 := fun j => by
    by_contra c
    push Not at c
    obtain ⟨t, ht, hm⟩ := hs.uncol ({s | s ∈ S} ∪ {ax j}) (by
      rintro a (ha | ha) b (hb | hb) n
      · exact sel a ha b hb n
      · rw [Set.mem_singleton_iff.1 hb]; exact c a ha
      · rw [Set.mem_singleton_iff.1 ha]; exact fun e => c b hb (isy e)
      · exact (n ((Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm)).elim)
    by_cases tt : t = t₀
    · exact hm (ax j) (tt ▸ am j) (Or.inr rfl)
    · obtain ⟨s, h1, h2⟩ := hit t ht tt; exact hm s h2 (Or.inl h1)
  -- there is an interior
  have int : ∃ s ∈ S, ∀ j, ⟪x s, x (ax j)⟫_ℝ ≠ 0 := by
    by_contra c
    push Not at c
    have := no_interior hs hS hm (e := e) (f := f) (g := g) ⟨⟨hx, ef, eg, fg⟩, he, hf, hg⟩ fun s h => by
      obtain ⟨j, hj⟩ := c s h; fin_cases j
      exacts [Or.inl hj, Or.inr (Or.inl hj), Or.inr (Or.inr hj)]
    omega
  choose b bS b0 using bl
  obtain ⟨d, dS, d0⟩ := int
  have b01 : ∀ i j, i ≠ j → b i ≠ b j := fun i j n e => n (nb _ (bS i) i j (b0 i) (by rw [e]; exact b0 j))
  have bd : ∀ i, b i ≠ d := fun i e => d0 i (by rw [← e]; exact b0 i)
  have c4 : ({b 0, b 1, b 2, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (bd 2)]
    · simp [b01 1 2 (by decide), bd 1]
    · simp [b01 0 1 (by decide), b01 0 2 (by decide), bd 0]
  have sub : ({b 0, b 1, b 2, d} : Finset V) ⊆ S := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [bS 0, bS 1, bS 2, dS]
  obtain ⟨y, hy⟩ : (S \ {b 0, b 1, b 2, d}).Nonempty := by rw [← Finset.card_pos, Finset.card_sdiff_of_subset sub]; omega
  obtain ⟨yS, yn⟩ := Finset.mem_sdiff.1 hy
  have Seq : insert y ({b 0, b 1, b 2, d} : Finset V) = S := Finset.eq_of_subset_of_card_le (Finset.insert_subset yS sub) (by rw [Finset.card_insert_of_notMem yn, c4, c5])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at yn
  have cover : ∀ s ∈ S, s = y ∨ s = b 0 ∨ s = b 1 ∨ s = b 2 ∨ s = d := fun s hs' => by rw [← Seq] at hs'; simpa using hs'
  by_cases yi : ∀ j, ⟪x y, x (ax j)⟫_ℝ ≠ 0
  · refine ⟨![b 0, b 1, b 2, d, y], ax, Or.inl ?_, ?_⟩
    · have hz : ∀ n, (![b 0, b 1, b 2, d, y] : Fin 5 → V) n ∈ S := by intro n; fin_cases n; exacts [bS 0, bS 1, bS 2, dS, yS]
      have inj : ∀ m n, m ≠ n → (![b 0, b 1, b 2, d, y] : Fin 5 → V) m ≠ (![b 0, b 1, b 2, d, y] : Fin 5 → V) n := by
        intro m n h; fin_cases m <;> fin_cases n
        exacts [(h rfl).elim, b01 0 1 (by decide), b01 0 2 (by decide), bd 0, Ne.symm yn.1, b01 1 0 (by decide), (h rfl).elim, b01 1 2 (by decide), bd 1, Ne.symm yn.2.1, b01 2 0 (by decide), b01 2 1 (by decide), (h rfl).elim, bd 2, Ne.symm yn.2.2.1,
          (bd 0).symm, (bd 1).symm, (bd 2).symm, (h rfl).elim, Ne.symm yn.2.2.2, yn.1, yn.2.1, yn.2.2.1, yn.2.2.2, (h rfl).elim]
      refine ⟨hs, h0, am, ao, inj, fun m n h => sel _ (hz m) _ (hz n) (inj m n h), ?_, fun t ht n => ?_⟩
      · have bb : ∀ i j, ⟪x (b i), x (ax j)⟫_ℝ = 0 ↔ (some i : Option (Fin 3)) = some j := fun i j => ⟨fun h => congrArg some (nb _ (bS i) i j (b0 i) h), fun h => by rw [← Option.some.inj h]; exact b0 i⟩
        intro n j; fin_cases n
        exacts [bb 0 j, bb 1 j, bb 2 j, ⟨fun h => (d0 j h).elim, fun h => by cases h⟩, ⟨fun h => (yi j h).elim, fun h => by cases h⟩]
      · obtain ⟨s, h1, h2⟩ := hit t ht n
        rcases cover s h1 with rfl | rfl | rfl | rfl | rfl
        exacts [⟨4, h2⟩, ⟨0, h2⟩, ⟨1, h2⟩, ⟨2, h2⟩, ⟨3, h2⟩]
    · intro n; fin_cases n; exacts [bS 0, bS 1, bS 2, dS, yS]
  · push Not at yi
    obtain ⟨j, hj⟩ := yi
    obtain ⟨i, i', i1, i2, i3⟩ := (by decide : ∀ j : Fin 3, ∃ i i', i ≠ i' ∧ i ≠ j ∧ i' ≠ j) j
    have al : ∀ l, l = i ∨ l = i' ∨ l = j := (by decide : ∀ i i' j : Fin 3, (i ≠ i' ∧ i ≠ j ∧ i' ≠ j) → ∀ l, l = i ∨ l = i' ∨ l = j) i i' j ⟨i1, i2, i3⟩
    have yb : ∀ l, y ≠ b l := (by intro l; fin_cases l; exacts [yn.1, yn.2.1, yn.2.2.1])
    have hz : ∀ n, (![b i, b i', b j, y, d] : Fin 5 → V) n ∈ S := by intro n; fin_cases n; exacts [bS _, bS _, bS _, yS, dS]
    have inj : ∀ m n, m ≠ n → (![b i, b i', b j, y, d] : Fin 5 → V) m ≠ (![b i, b i', b j, y, d] : Fin 5 → V) n := by
      intro m n h; fin_cases m <;> fin_cases n
      exacts [(h rfl).elim, b01 _ _ i1, b01 _ _ i2, (yb _).symm, bd _, b01 _ _ i1.symm, (h rfl).elim, b01 _ _ i3, (yb _).symm, bd _, b01 _ _ i2.symm, b01 _ _ i3.symm, (h rfl).elim, (yb _).symm, bd _,
        yb _, yb _, yb _, (h rfl).elim, yn.2.2.2, (bd _).symm, (bd _).symm, (bd _).symm, Ne.symm yn.2.2.2, (h rfl).elim]
    refine ⟨![b i, b i', b j, y, d], ![ax i, ax i', ax j], Or.inr ⟨hs, h0, ?_, ?_, inj, fun m n h => sel _ (hz m) _ (hz n) (inj m n h), ?_, fun t ht n => ?_⟩, hz⟩
    · intro l; fin_cases l; exacts [am _, am _, am _]
    · intro l m n; fin_cases l <;> fin_cases m
      exacts [(n rfl).elim, ao _ _ i1, ao _ _ i2, ao _ _ i1.symm, (n rfl).elim, ao _ _ i3, ao _ _ i2.symm, ao _ _ i3.symm, (n rfl).elim]
    · have yes : ∀ l, ⟪x (b l), x (ax l)⟫_ℝ = 0 := b0
      have no : ∀ l m, l ≠ m → ⟪x (b l), x (ax m)⟫_ℝ ≠ 0 := fun l m n h => n (nb _ (bS l) l m (b0 l) h)
      have yn' : ∀ m, m ≠ j → ⟪x y, x (ax m)⟫_ℝ ≠ 0 := fun m n h => n (nb _ yS m j h hj)
      intro n l; fin_cases n <;> fin_cases l
      exacts [iff_of_true (yes _) rfl, iff_of_false (no _ _ i1) (by decide), iff_of_false (no _ _ i2) (by decide), iff_of_false (no _ _ i1.symm) (by decide), iff_of_true (yes _) rfl, iff_of_false (no _ _ i3) (by decide),
        iff_of_false (no _ _ i2.symm) (by decide), iff_of_false (no _ _ i3.symm) (by decide), iff_of_true (yes _) rfl, iff_of_false (yn' _ i2) (by decide), iff_of_false (yn' _ i3) (by decide), iff_of_true hj rfl,
        iff_of_false (d0 _) (by decide), iff_of_false (d0 _) (by decide), iff_of_false (d0 _) (by decide)]
    · obtain ⟨s, h1, h2⟩ := hit t ht n
      have : ∀ l, b l ∈ t → ∃ n, (![b i, b i', b j, y, d] : Fin 5 → V) n ∈ t := fun l h => by
        rcases al l with rfl | rfl | rfl
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
      rcases cover s h1 with rfl | rfl | rfl | rfl | rfl
      exacts [⟨3, h2⟩, this _ h2, this _ h2, this _ h2, ⟨4, h2⟩]

/-- **A witness at a blocker that is alone at its axis** (064m, section 1). -/
theorem Five.witness {pat : Fin 5 → Option (Fin 3)} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ pat z ax) {n : Fin 5} {j : Fin 3} (h : pat n = some j) (only : ∀ m, m ≠ n → pat m ≠ some j) :
    ∃ p q, p ≠ n ∧ q ≠ n ∧ p ≠ q ∧ R x (z n) (z p) (z q) := by
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h1, h2, h3, r⟩ := single_witness k.sys (S := Set.range z) (by rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ n; exact k.non m m' fun e => n (by rw [e])) (k.mem j)
    (fun t ht n => by obtain ⟨m, hm⟩ := k.hit t ht n; exact ⟨_, hm, m, rfl⟩) ((k.block n j).2 h) (by rintro _ ⟨m, rfl⟩ n' e; exact only m (fun e => n' (by rw [e])) ((k.block m j).1 e))
  exact ⟨p, q, fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e]), r⟩

/-- **The table of 064q**: the two partners at `A, B, C = 0, 1, 2`; `D, E = 3, 4`. -/
def table : Fin 19 → Fin 3 → Fin 5 × Fin 5 := ![![(1, 2), (0, 3), (0, 3)], ![(1, 2), (0, 3), (0, 4)], ![(1, 2), (0, 3), (1, 3)], ![(1, 2), (0, 3), (1, 4)], ![(1, 2), (0, 3), (3, 4)], ![(1, 2), (2, 3), (1, 4)], ![(1, 2), (2, 3), (3, 4)], ![(1, 2), (3, 4), (3, 4)],
  ![(1, 3), (0, 4), (0, 3)], ![(1, 3), (0, 4), (0, 4)], ![(1, 3), (0, 4), (3, 4)], ![(1, 3), (2, 3), (0, 3)], ![(1, 3), (2, 3), (0, 4)], ![(1, 3), (2, 3), (3, 4)], ![(1, 3), (2, 4), (3, 4)], ![(1, 3), (3, 4), (1, 3)], ![(1, 3), (3, 4), (1, 4)], ![(1, 3), (3, 4), (3, 4)],
  ![(3, 4), (3, 4), (3, 4)]]

/-- The renamings of `A, B, C` and of `D, E`. -/
def ren5 : Fin 12 → Fin 5 → Fin 5 := ![![0, 1, 2, 3, 4], ![0, 2, 1, 3, 4], ![1, 0, 2, 3, 4], ![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], ![2, 1, 0, 3, 4], ![0, 1, 2, 4, 3], ![0, 2, 1, 4, 3], ![1, 0, 2, 4, 3], ![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], ![2, 1, 0, 4, 3]]
def ren3 : Fin 12 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0], ![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- The index of a blocker. -/
def up (i : Fin 3) : Fin 5 := i.castLE (by norm_num)

theorem ren_ok : ∀ r, (∀ m n, m ≠ n → ren5 r m ≠ ren5 r n) ∧ (∀ n, ∃ m, ren5 r m = n) ∧ (∀ m n, m ≠ n → ren3 r m ≠ ren3 r n) ∧ (∀ n j, single (ren5 r n) = some (ren3 r j) ↔ single n = some j) ∧ ∀ i, ren5 r (up i) = up (ren3 r i) := by decide +kernel

/-- The pairs of partners possible at `i`, in increasing order. -/
def pairs (i : Fin 3) : Fin 6 → Fin 5 × Fin 5 := ![![(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], ![(0, 2), (0, 3), (0, 4), (2, 3), (2, 4), (3, 4)], ![(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (3, 4)]] i

theorem pairs_ok : ∀ i : Fin 3, ∀ p q : Fin 5, (p ≠ up i ∧ q ≠ up i ∧ p ≠ q) → ∃ m, pairs i m = (p, q) ∨ pairs i m = (q, p) := by decide +kernel

/-- Two witnesses on the same three rays. -/
def Clash (i j : Fin 3) (p q : Fin 5 × Fin 5) : Prop := i ≠ j ∧ ∃ c : Fin 5, c ≠ up i ∧ c ≠ up j ∧ (p = (up j, c) ∨ p = (c, up j)) ∧ (q = (up i, c) ∨ q = (c, up i))

instance (i j : Fin 3) (p q : Fin 5 × Fin 5) : Decidable (Clash i j p q) := by unfold Clash; infer_instance

/-- The word of `i` in the new names. -/
def Fits (w : Fin 3 → Fin 6) (r : Fin 12) (n : Fin 19) : Prop :=
  ∀ i, pairs (ren3 r i) (w (ren3 r i)) = (ren5 r (table n i).1, ren5 r (table n i).2) ∨ pairs (ren3 r i) (w (ren3 r i)) = (ren5 r (table n i).2, ren5 r (table n i).1)

instance (w : Fin 3 → Fin 6) (r : Fin 12) (n : Fin 19) : Decidable (Fits w r n) := by unfold Fits; infer_instance

/-- **The list is complete**: all 216 choices of three words. -/
theorem list_complete : ∀ a b c : Fin 6, (∃ i j, Clash i j (pairs i ((![a, b, c] : Fin 3 → Fin 6) i)) (pairs j ((![a, b, c] : Fin 3 → Fin 6) j))) ∨ ∃ n r, Fits ![a, b, c] r n := by decide +kernel

/-- **The reduction of 064q**: after renaming, the witnesses have one of the nineteen types, and not type 11. -/
theorem types {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax) :
    ∃ z' ax' n, Five x F t₀ single z' ax' ∧ n ≠ 11 ∧ ∀ i, R x (z' (up i)) (z' (table n i).1) (z' (table n i).2) := by
  have hx := k.sys.rays
  have w : ∀ i : Fin 3, ∃ m, R x (z (up i)) (z (pairs i m).1) (z (pairs i m).2) := fun i => by
    obtain ⟨p, q, h1, h2, h3, r⟩ := k.witness (n := up i) (j := i) ((by decide : ∀ i, single (up i) = some i) i) ((by decide : ∀ i m, m ≠ up i → single m ≠ some i) i)
    obtain ⟨m, e | e⟩ := pairs_ok i p q ⟨h1, h2, h3⟩
    · exact ⟨m, by rw [e]; exact r⟩
    · exact ⟨m, by rw [e]; exact r.symm⟩
  choose m hm using w
  have e : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
  rcases list_complete (m 0) (m 1) (m 2) with ⟨i, j, h⟩ | ⟨n, r, h⟩
  · rw [← e] at h
    obtain ⟨ij, c, ci, cj, h1, h2⟩ := h
    have r1 := hm i; have r2 := hm j
    have a1 : R x (z (up i)) (z (up j)) (z c) := by rcases h1 with h | h <;> rw [h] at r1; exacts [r1, r1.symm]
    have a2 : R x (z (up j)) (z (up i)) (z c) := by rcases h2 with h | h <;> rw [h] at r2; exacts [r2, r2.symm]
    exact (R.unique hx (k.inj _ _ ((by decide : ∀ i j : Fin 3, i ≠ j → up i ≠ up j) i j ij)) (k.non _ _ ci.symm) (k.non _ _ cj.symm) a1 a2).elim
  · rw [← e] at h
    obtain ⟨g1, g2, g3, g4, g5⟩ := ren_ok r
    have k' := k.perm g1 g2 g3 g4
    have R' : ∀ i, R x (z (ren5 r (up i))) (z (ren5 r (table n i).1)) (z (ren5 r (table n i).2)) := fun i => by
      have := hm (ren3 r i)
      rw [g5]
      rcases h i with h | h <;> rw [h] at this
      exacts [this, this.symm]
    refine ⟨_, _, n, k', ?_, R'⟩
    rintro rfl
    -- type 11: the overlaps with `D` decrease round the circle
    have a := (R' 0).smaller hx (k'.inj 0 3 (by decide)) (k'.non 0 1 (by decide))
    have b := (R' 1).smaller hx (k'.inj 1 3 (by decide)) (k'.non 1 2 (by decide))
    have c := (R' 2).smaller hx (k'.inj 2 3 (by decide)) (k'.non 2 0 (by decide))
    have a := (R' 0).symm.smaller hx (k'.inj 0 1 (by decide)) (k'.non 0 3 (by decide))
    have b := (R' 1).symm.smaller hx (k'.inj 1 2 (by decide)) (k'.non 1 3 (by decide))
    have c := (R' 2).symm.smaller hx (k'.inj 2 0 (by decide)) (k'.non 2 3 (by decide))
    change ⟪x (z (ren5 r 3)), x (z (ren5 r 1))⟫_ℝ ^ 2 * ⟪x (z (ren5 r 0)), x (z (ren5 r 0))⟫_ℝ < ⟪x (z (ren5 r 0)), x (z (ren5 r 3))⟫_ℝ ^ 2 * ⟪x (z (ren5 r 1)), x (z (ren5 r 1))⟫_ℝ at a
    change ⟪x (z (ren5 r 3)), x (z (ren5 r 2))⟫_ℝ ^ 2 * ⟪x (z (ren5 r 1)), x (z (ren5 r 1))⟫_ℝ < ⟪x (z (ren5 r 1)), x (z (ren5 r 3))⟫_ℝ ^ 2 * ⟪x (z (ren5 r 2)), x (z (ren5 r 2))⟫_ℝ at b
    change ⟪x (z (ren5 r 3)), x (z (ren5 r 0))⟫_ℝ ^ 2 * ⟪x (z (ren5 r 2)), x (z (ren5 r 2))⟫_ℝ < ⟪x (z (ren5 r 2)), x (z (ren5 r 3))⟫_ℝ ^ 2 * ⟪x (z (ren5 r 0)), x (z (ren5 r 0))⟫_ℝ at c
    rw [real_inner_comm (x (z (ren5 r 1))) (x (z (ren5 r 3)))] at a
    rw [real_inner_comm (x (z (ren5 r 2))) (x (z (ren5 r 3)))] at b
    rw [real_inner_comm (x (z (ren5 r 0))) (x (z (ren5 r 3)))] at c
    have p0 := self_pos hx (z (ren5 r 0)); have p1 := self_pos hx (z (ren5 r 1)); have p2 := self_pos hx (z (ren5 r 2))
    generalize ⟪x (z (ren5 r 1)), x (z (ren5 r 3))⟫_ℝ ^ 2 = B at *; generalize ⟪x (z (ren5 r 0)), x (z (ren5 r 3))⟫_ℝ ^ 2 = A at *; generalize ⟪x (z (ren5 r 2)), x (z (ren5 r 3))⟫_ℝ ^ 2 = C at *
    generalize ⟪x (z (ren5 r 0)), x (z (ren5 r 0))⟫_ℝ = p at *; generalize ⟪x (z (ren5 r 1)), x (z (ren5 r 1))⟫_ℝ = q at *; generalize ⟪x (z (ren5 r 2)), x (z (ren5 r 2))⟫_ℝ = s at *
    have a := mul_lt_mul_of_pos_right a p2; have b := mul_lt_mul_of_pos_right b p0; have c := mul_lt_mul_of_pos_right c p1
    linarith

/-- **What is left to exclude**: the double blocker and the eighteen types; then five selections miss at least two bases (`FiveMissTwo` of SharedRays). -/
theorem five_from_types (hd : ∀ (V : Type) (x : V → E) F t₀ z ax, Five x F t₀ double z ax → False)
    (ht : ∀ (V : Type) (x : V → E) F t₀ z ax (n : Fin 19), n ≠ 11 → Five x F t₀ single z ax → ¬∀ i, R x (z (up i)) (z (table n i).1) (z (table n i).2)) :
    ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), System x F → ∀ S : Finset V, Sel x S → S.card = 5 → ∀ t₀, missed F S ≠ {t₀} := by
  intro V x F hs S hS c5 t₀ hm
  obtain ⟨z, ax, h | h, -⟩ := patterns hs hS c5 hm
  · obtain ⟨z', ax', n, k, n11, r⟩ := types h
    exact ht V x F t₀ z' ax' n n11 k r
  · exact hd V x F t₀ z ax h

end FiveTools
