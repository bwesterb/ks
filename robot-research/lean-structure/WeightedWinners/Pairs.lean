import WeightedWinners.PairGeo
import WeightedWinners.Count

/-!
# Two bow-ties: right angles between them  (math-model 026d)

`X ≠ Y` shared rays.  `RR X Y`: extra pairs of a mate of `X` and a mate of `Y`; `Arr X Y`: the mates of `X` at a
right angle to `Y`.  Each end `(v, u)` at a mate `v` of `X` has the gain `Fd u X` unless it is *omitted*.
-/

open Classical TriangleRules
open scoped InnerProductSpace

namespace WeightedWinners

open EndPrices
open TakeOver (Position)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- The two bases of `X`: `X, w i 0, w i 1`. -/
structure Bow {V : Type} [Fintype V] (G : SimpleGraph V) (X : V) (w : Fin 2 → Fin 2 → V) : Prop where
  adj : ∀ i j, G.Adj X (w i j)
  tri : ∀ i j j', j ≠ j' → G.Adj (w i j) (w i j')
  inj : ∀ i j i' j', w i j = w i' j' → i = i' ∧ j = j'
  mem : ∀ v, v ∈ mates G X ↔ ∃ i j, v = w i j

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

lemma mem_mates {X v : V} : v ∈ mates G X ↔ G.Adj X v ∧ ∃ t ∈ bases G, X ∈ t ∧ v ∈ t := by
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and, partner_iff]
  constructor
  · rintro ⟨h1, h2⟩; push Not at h2; exact ⟨h1, h2 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.2 h2⟩

lemma mates_symm {X v : V} (h : v ∈ mates G X) : X ∈ mates G v := by
  obtain ⟨h1, t, ht, a, b⟩ := mem_mates.1 h
  exact mem_mates.2 ⟨h1.symm, t, ht, b, a⟩

/-- Extra pairs of a mate of `X` and a mate of `Y`. -/
noncomputable def RR (G : SimpleGraph V) (X Y : V) : Finset (V × V) :=
  (mates G X ×ˢ mates G Y).filter fun p => Partner G p.1 p.2

/-- Mates of `X` at a right angle to `Y`. -/
noncomputable def Arr (G : SimpleGraph V) (X Y : V) : Finset V := (mates G X).filter fun v => Partner G v Y

/-- The gain at the end `(v, u)`, `v` a mate of `X`. -/
noncomputable def gain (x : V → E) (Om : V → V → Prop) (X v u : V) : ℝ := if Om v u then 0 else Fd (x u) (x X)

/-- The gains at the ends at mates of `X` that go to the bow-tie of `Y`. -/
noncomputable def TT (G : SimpleGraph V) (x : V → E) (Om : V → V → Prop) (X Y : V) : ℝ :=
  ∑ p ∈ RR G X Y, gain x Om X p.1 p.2 + ∑ v ∈ Arr G X Y, gain x Om X v Y

/-- The omitted ones of these ends. -/
noncomputable def om (G : SimpleGraph V) (Om : V → V → Prop) (X Y : V) : ℕ := ((RR G X Y).filter fun p => Om p.1 p.2).card

lemma gain_nonneg (Om : V → V → Prop) (X v u : V) : 0 ≤ gain x Om X v u := by
  unfold gain; split_ifs
  · exact le_rfl
  · exact Fd_nonneg _ _

lemma mem_RR {X Y v u : V} : (v, u) ∈ RR G X Y ↔ v ∈ mates G X ∧ u ∈ mates G Y ∧ Partner G v u := by
  simp [RR, and_assoc]

lemma RR_swap (X Y : V) : (RR G X Y).card = (RR G Y X).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (p.1, p.2) ∈ RR G X Y from hp)
    exact mem_RR.2 ⟨h2, h1, partner_symm h3⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h2 h1
  · obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (p.1, p.2) ∈ RR G Y X from hp)
    exact ⟨(p.2, p.1), mem_RR.2 ⟨h2, h1, partner_symm h3⟩, rfl⟩

/-! ### Four numbers of which some are omitted -/

lemma four_omitted {F0 F1 F2 F3 : ℝ} {o0 o1 o2 o3 : Prop} (a0 : 0 ≤ F0) (a1 : 0 ≤ F1) (a2 : 0 ≤ F2)
    (a3 : 0 ≤ F3) (h : 1 / 3 ≤ F0 + F1 + F2 + F3)
    (h1 : 157 / 1000 ≤ F1 + F2 + F3) (h2 : 157 / 1000 ≤ F0 + F2 + F3) (h3 : 157 / 1000 ≤ F0 + F1 + F3)
    (h4 : 157 / 1000 ≤ F0 + F1 + F2) {n : ℕ}
    (hn : (if o0 then 1 else 0) + (if o1 then 1 else 0) + (if o2 then 1 else 0) + (if o3 then 1 else 0) ≤ n) :
    333 - 176 * (n : ℝ) ≤ 1000 * ((if o0 then 0 else F0) + (if o1 then 0 else F1) + (if o2 then 0 else F2) +
      (if o3 then 0 else F3)) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have c0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    by_cases q0 : o0 <;> by_cases q1 : o1 <;> by_cases q2 : o2 <;> by_cases q3 : o3 <;>
      simp only [q0, q1, q2, q3, if_true, if_false] at hn ⊢ <;>
      first
        | omega
        | (have : (1:ℝ) ≤ n := by exact_mod_cast hn
           linarith)
        | linarith
  · have : (2:ℝ) ≤ n := by exact_mod_cast hn2
    have : 0 ≤ (if o0 then 0 else F0) + (if o1 then 0 else F1) + (if o2 then 0 else F2) + (if o3 then 0 else F3) := by
      split_ifs <;> linarith
    linarith

namespace Sys
variable (S : Sys G x)
include S

/-- The two bases of a shared ray. -/
lemma bow {X : V} (h : IsShared G X) : ∃ w, Bow G X w := by
  obtain ⟨s, t, hne, hst⟩ := Finset.card_eq_two.1 (S.num_shared h)
  have hs : s ∈ bases G ∧ X ∈ s := EndPrices.mem_basesAt.1 (by rw [hst]; simp)
  have ht : t ∈ bases G ∧ X ∈ t := EndPrices.mem_basesAt.1 (by rw [hst]; simp)
  obtain ⟨a, b, a1, a2, a3, ea⟩ := TakeOver.others (Bows.tri s hs.1) hs.2
  obtain ⟨c, d, c1, c2, c3, ec⟩ := TakeOver.others (Bows.tri t ht.1) ht.2
  have dis : ∀ y, y ∈ s → y ∈ t → y = X := fun y h1 h2 => by
    by_contra hy
    exact hne (base_unique S.sq hs.1 ht.1 hy h1 hs.2 h2 ht.2)
  have ac : a ≠ c := fun e => a1.ne' (dis a (by rw [ea]; simp) (by rw [ec, e]; simp))
  have ad : a ≠ d := fun e => a1.ne' (dis a (by rw [ea]; simp) (by rw [ec, e]; simp))
  have bc : b ≠ c := fun e => a2.ne' (dis b (by rw [ea]; simp) (by rw [ec, e]; simp))
  have bd : b ≠ d := fun e => a2.ne' (dis b (by rw [ea]; simp) (by rw [ec, e]; simp))
  refine ⟨![![a, b], ![c, d]], ?_, ?_, ?_, fun v => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> assumption
  · intro i j j' hj
    fin_cases i <;> fin_cases j <;> fin_cases j' <;>
      first | exact absurd rfl hj | exact a3 | exact a3.symm | exact c3 | exact c3.symm
  · intro i j i' j' e
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd e a3.ne | exact absurd e a3.ne' | exact absurd e c3.ne | exact absurd e c3.ne'
        | exact absurd e ac | exact absurd e ac.symm | exact absurd e ad | exact absurd e ad.symm
        | exact absurd e bc | exact absurd e bc.symm | exact absurd e bd | exact absurd e bd.symm
  · rw [mem_mates]
    constructor
    · rintro ⟨h1, r, hr, hX, hv⟩
      have : r ∈ SharedWinner.basesAt (bases G) X := EndPrices.mem_basesAt.2 ⟨hr, hX⟩
      rw [hst] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · rw [ea] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with e | e | e
        · exact absurd e.symm h1.ne
        · exact ⟨0, 0, e⟩
        · exact ⟨0, 1, e⟩
      · rw [ec] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with e | e | e
        · exact absurd e.symm h1.ne
        · exact ⟨1, 0, e⟩
        · exact ⟨1, 1, e⟩
    · rintro ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j
      · exact ⟨a1, s, hs.1, hs.2, by rw [ea]; simp⟩
      · exact ⟨a2, s, hs.1, hs.2, by rw [ea]; simp⟩
      · exact ⟨c1, t, ht.1, ht.2, by rw [ec]; simp⟩
      · exact ⟨c2, t, ht.1, ht.2, by rw [ec]; simp⟩

/-- A mate of a shared ray is private. -/
lemma mate_private {X v : V} (hX : IsShared G X) (h : v ∈ mates G X) : ¬IsShared G v := fun hv => by
  obtain ⟨h1, t, ht, a, b⟩ := mem_mates.1 h
  exact h1.ne (S.shared_eq ht a b hX hv)

/-- A private ray has only one shared mate. -/
lemma mate_unique {X Y v : V} (hX : IsShared G X) (hY : IsShared G Y) (h : v ∈ mates G X) (h' : v ∈ mates G Y) :
    X = Y := by
  have hv := S.mate_private hX h
  obtain ⟨h1, t, ht, a, b⟩ := mem_mates.1 h
  obtain ⟨h2, r, hr, c, d⟩ := mem_mates.1 h'
  obtain rfl := SharedWinner.eq_of_not_shared hv ht hr b d
  exact S.shared_eq ht a c hX hY

end Sys

/-- Two bow-ties without common rays in a graph without a ring of four. -/
structure Two (G : SimpleGraph V) (X Y : V) (w u : Fin 2 → Fin 2 → V) : Prop where
  sq : NoSquare G
  bX : Bow G X w
  bY : Bow G Y u
  ne : X ≠ Y
  wu : ∀ i j k l, w i j ≠ u k l
  wY : ∀ i j, w i j ≠ Y
  Xu : ∀ k l, X ≠ u k l

namespace Two
variable {X Y : V} {w u : Fin 2 → Fin 2 → V} (H : Two G X Y w u)
include H

lemma swap : Two G Y X u w :=
  ⟨H.sq, H.bY, H.bX, H.ne.symm, fun i j k l => (H.wu k l i j).symm, fun i j => (H.Xu i j).symm, fun k l => (H.wY k l).symm⟩

/-- A mate of `X` is at a right angle to at most one mate of `Y`. -/
lemma right {i j k l k' l'} (h : G.Adj (w i j) (u k l)) (h' : G.Adj (w i j) (u k' l')) : k = k' ∧ l = l' := by
  by_contra hn
  exact H.sq (w i j) Y (u k l) (u k' l') (H.wY i j) (fun e => hn (H.bY.inj _ _ _ _ e)) h h' (H.bY.adj _ _) (H.bY.adj _ _)

/-- Between a base of `X` and a base of `Y` there is at most one right angle. -/
lemma cell {i j j' k l l'} (h : G.Adj (w i j) (u k l)) (h' : G.Adj (w i j') (u k l')) : j = j' ∧ l = l' := by
  by_cases hj : j = j'
  · subst hj; exact ⟨rfl, (H.right h h').2⟩
  by_cases hl : l = l'
  · subst hl; exact ⟨(H.swap.right h.symm h'.symm).2, rfl⟩
  exact (H.sq (w i j) (u k l') (w i j') (u k l) (H.wu _ _ _ _) (H.wu _ _ _ _) (H.bX.tri i j j' hj) h h'.symm
    (H.bY.tri k l' l (Ne.symm hl))).elim

/-- If `X` is at a right angle to a ray of a base of `Y`, no mate of `X` is. -/
lemma arrow {i j k l l'} (h : G.Adj X (u k l)) (h' : G.Adj (w i j) (u k l')) : False := by
  by_cases hl : l = l'
  · subst hl
    obtain ⟨j', hj⟩ : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩
    exact H.sq (u k l) (w i j') X (w i j) (H.wu _ _ _ _).symm (H.bX.adj i j).ne h.symm h'.symm
      (H.bX.adj i j').symm (H.bX.tri i j' j hj.symm)
  · exact H.sq X (u k l') (w i j) (u k l) (H.Xu _ _) (H.wu _ _ _ _) (H.bX.adj i j) h h'.symm
      (H.bY.tri k l' l (Ne.symm hl))

lemma arrow_one {k l k' l'} (h : G.Adj X (u k l)) (h' : G.Adj X (u k' l')) : k = k' ∧ l = l' := by
  by_contra hn
  exact H.sq X Y (u k l) (u k' l') H.ne (fun e => hn (H.bY.inj _ _ _ _ e)) h h' (H.bY.adj _ _) (H.bY.adj _ _)

lemma arrow_two {i j k l} (h : G.Adj X (u k l)) (h' : G.Adj Y (w i j)) : False :=
  H.sq X Y (w i j) (u k l) H.ne (H.wu _ _ _ _) (H.bX.adj i j) h h' (H.bY.adj k l)

lemma joined {k l} (h : G.Adj X Y) (h' : G.Adj X (u k l)) : False := by
  obtain ⟨l', hl⟩ : ∃ l', l ≠ l' := ⟨l + 1, by fin_cases l <;> decide⟩
  exact H.sq X (u k l') Y (u k l) (H.Xu _ _) (H.bY.adj k l).ne h h' (H.bY.adj k l').symm (H.bY.tri k l' l hl.symm)

lemma joined' {i j k l} (h : G.Adj X Y) (h' : G.Adj (w i j) (u k l)) : False :=
  H.sq X (u k l) Y (w i j) (H.Xu _ _) (H.wY _ _).symm h (H.bX.adj _ _) (H.bY.adj _ _).symm h'.symm

/-- In both bases of `X` one ray each, in both bases of `Y`: four right angles between two bow-ties are
impossible in space (also in library `BowTies`). -/
lemma not_four (hx : IsEmbedding G x) {j₁ j₂ j₃ j₄ l₁ l₂ l₃ l₄} (h1 : G.Adj (w 0 j₁) (u 0 l₁))
    (h2 : G.Adj (w 0 j₂) (u 1 l₂)) (h3 : G.Adj (w 1 j₃) (u 0 l₃)) (h4 : G.Adj (w 1 j₄) (u 1 l₄)) : False := by
  have pos : Position G x := ⟨hx.ne_zero, hx.orth⟩
  have n1 : j₁ ≠ j₂ := fun e => by subst e; exact absurd (H.right h1 h2).1 (by decide)
  have n2 : j₃ ≠ j₄ := fun e => by subst e; exact absurd (H.right h3 h4).1 (by decide)
  have n3 : l₁ ≠ l₃ := fun e => by subst e; exact absurd (H.swap.right h1.symm h3.symm).1 (by decide)
  have n4 : l₂ ≠ l₄ := fun e => by subst e; exact absurd (H.swap.right h2.symm h4.symm).1 (by decide)
  have fX := fun (i : Fin 2) (j j' : Fin 2) (hj : j ≠ j') =>
    frame_sum pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i j j' hj) Y
  have fY := fun (i : Fin 2) (j j' : Fin 2) (hj : j ≠ j') =>
    frame_sum pos (H.bY.adj i j) (H.bY.adj i j') (H.bY.tri i j j' hj) X
  have s1 := fX 0 _ _ n1; have s2 := fX 1 _ _ n2; have s3 := fY 0 _ _ n3; have s4 := fY 1 _ _ n4
  have er : ∀ {i j k l}, G.Adj (w i j) (u k l) →
      (1 - cosq (x Y) (x (w i j))) * (1 - cosq (x X) (x (u k l))) = cosq (x Y) (x X) := by
    intro i j k l h
    obtain ⟨j', hj⟩ : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩
    have := edge_rel pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i j j' hj) (H.bY.adj k l) h
    rwa [cosq_comm (x (w i j)), cosq_comm (x (u k l)), cosq_comm (x X) (x Y)] at this
  -- squared cosines that are not 0
  have nz : ∀ {i j k l}, G.Adj (w i j) (u k l) → 0 < cosq (x Y) (x (w i j)) := by
    intro i j k l h
    refine (cosq_nonneg _ _).lt_of_ne fun e => ?_
    obtain ⟨l', hl⟩ : ∃ l', l ≠ l' := ⟨l + 1, by fin_cases l <;> decide⟩
    have o : ⟪x Y, x (w i j)⟫_ℝ = 0 := by
      have p1 := norm_pos_iff.2 (hx.ne_zero Y)
      have p2 := norm_pos_iff.2 (hx.ne_zero (w i j))
      unfold cosq at e
      rcases div_eq_zero_iff.1 e.symm with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · exact absurd h (by positivity)
    rcases no_square (hx.ne_zero (w i j)) (hx.ne_zero (u k l)) (hx.orth _ _ h)
      (hx.orth _ _ (H.bY.tri k l l' hl)) (hx.orth _ _ (H.bY.adj k l').symm) o with ⟨r, h⟩ | ⟨r, h⟩
    · exact hx.not_parallel _ _ (H.wu _ _ _ _) r h
    · exact hx.not_parallel _ _ (H.bY.adj k l).ne' r h
  have nz' : ∀ {i j k l}, G.Adj (w i j) (u k l) → 0 < cosq (x X) (x (u k l)) := by
    intro i j k l h
    refine (cosq_nonneg _ _).lt_of_ne fun e => ?_
    obtain ⟨l', hl⟩ : ∃ l', j ≠ l' := ⟨j + 1, by fin_cases j <;> decide⟩
    have o : ⟪x X, x (u k l)⟫_ℝ = 0 := by
      have p1 := norm_pos_iff.2 (hx.ne_zero X)
      have p2 := norm_pos_iff.2 (hx.ne_zero (u k l))
      unfold cosq at e
      rcases div_eq_zero_iff.1 e.symm with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · exact absurd h (by positivity)
    rcases no_square (hx.ne_zero (u k l)) (hx.ne_zero (w i j)) (hx.orth _ _ h.symm)
      (hx.orth _ _ (H.bX.tri i j l' hl)) (hx.orth _ _ (H.bX.adj i l').symm) o with ⟨r, h⟩ | ⟨r, h⟩
    · exact hx.not_parallel _ _ (H.wu _ _ _ _).symm r h
    · exact hx.not_parallel _ _ (H.bX.adj i j).ne' r h
  have e1 := er h1; have e2 := er h2; have e3 := er h3; have e4 := er h4
  have a1 := mul_pos (nz h1) (nz' h1); have a2 := mul_pos (nz h2) (nz' h2)
  have a3 := mul_pos (nz h3) (nz' h3); have a4 := mul_pos (nz h4) (nz' h4)
  rw [cosq_comm (x X) (x Y)] at s3 s4
  nlinarith

end Two

/-! ### The gain of a pair -/

section Gain
variable {X Y : V} {w u : Fin 2 → Fin 2 → V} {Om : V → V → Prop}

lemma mateX (H : Two G X Y w u) (i j) : w i j ∈ mates G X := (H.bX.mem _).2 ⟨i, j, rfl⟩
lemma mateY (H : Two G X Y w u) (i j) : u i j ∈ mates G Y := (H.bY.mem _).2 ⟨i, j, rfl⟩

lemma TT_nonneg (X Y : V) : 0 ≤ TT G x Om X Y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _) (Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _)

lemma RR_two {f : V × V → ℝ} (h0 : ∀ p, 0 ≤ f p) {p q : V × V} (hp : p ∈ RR G X Y) (hq : q ∈ RR G X Y) (h : p ≠ q) :
    f p + f q ≤ ∑ p ∈ RR G X Y, f p := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro z; simp; rintro (rfl | rfl) <;> assumption) fun p _ _ => h0 p

lemma om_eq (X Y : V) : ((om G Om X Y : ℕ) : ℝ) = ∑ p ∈ RR G X Y, if Om p.1 p.2 then (1:ℝ) else 0 := by
  rw [Finset.sum_boole]; rfl

lemma om_two {p q : V × V} (hp : p ∈ RR G X Y) (hq : q ∈ RR G X Y) (h : p ≠ q) :
    (if Om p.1 p.2 then 1 else 0) + (if Om q.1 q.2 then 1 else 0) ≤ om G Om X Y := by
  have := RR_two (G := G) (f := fun p => if Om p.1 p.2 then (1:ℝ) else 0) (fun p => by split_ifs <;> norm_num) hp hq h
  rw [← om_eq] at this
  exact_mod_cast this

lemma om_one {p : V × V} (hp : p ∈ RR G X Y) : (if Om p.1 p.2 then 1 else 0) ≤ om G Om X Y := by
  split_ifs with h
  · exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, h⟩⟩
  · exact Nat.zero_le _

/-- **Three right angles** between mates. -/
theorem gain_three (hx : IsEmbedding G x) (H : Two G X Y w u) {i i' k k' j₁ j₂ j₃ l₁ l₂ l₃ : Fin 2} (hi : i ≠ i')
    (hk : k ≠ k') (h1 : Partner G (w i j₁) (u k l₁)) (h2 : Partner G (w i j₂) (u k' l₂))
    (h3 : Partner G (w i' j₃) (u k l₃)) :
    333 - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := by
  have pos : Position G x := ⟨hx.ne_zero, hx.orth⟩
  have hj : j₁ ≠ j₂ := fun e => by subst e; exact hk (H.right h1.1 h2.1).1
  have hl : l₁ ≠ l₃ := fun e => by subst e; exact hi (H.swap.right h1.1.symm h3.1.symm).1
  have s1 := frame_sum pos (H.bX.adj i j₁) (H.bX.adj i j₂) (H.bX.tri i _ _ hj) Y
  have s2 := frame_sum pos (H.bY.adj k l₁) (H.bY.adj k l₃) (H.bY.tri k _ _ hl) X
  have er := edge_rel pos (H.bX.adj i j₁) (H.bX.adj i j₂) (H.bX.tri i _ _ hj) (H.bY.adj k l₁) h1.1
  rw [cosq_comm (x Y) (x X), cosq_comm (x Y) (x (w i j₁)), cosq_comm (x Y) (x (w i j₂))] at s1
  rw [cosq_comm (x X) (x (u k l₁)), cosq_comm (x X) (x (u k l₃))] at s2
  set α := cosq (x (w i j₁)) (x Y) with hα
  set β := cosq (x (u k l₁)) (x X) with hβ
  have α0 : 0 ≤ α := cosq_nonneg _ _
  have β0 : 0 ≤ β := cosq_nonneg _ _
  have c0 := cosq_nonneg (x X) (x Y)
  have α2 := cosq_nonneg (x (w i j₂)) (x Y)
  have β2 := cosq_nonneg (x (u k l₃)) (x X)
  have α1 : α ≤ 1 := by linarith
  have β1 : β ≤ 1 := by linarith
  have eα : cosq (x (w i j₂)) (x Y) = (1 - α) * β := by linarith
  have eβ : cosq (x (u k l₃)) (x X) = (1 - β) * α := by linarith
  have f1 := phi_outer α0 α1 β0 β1
  have f2 := phi_outer β0 β1 α0 α1
  have f3 := phi_three (a := 1 - α) (b := β) (by linarith) (by linarith) β0 β1
  have f4 := phi_three (a := 1 - β) (b := α) (by linarith) (by linarith) α0 α1
  rw [phi_flip, sub_sub_cancel] at f3 f4
  rw [mul_comm α] at f3
  rw [mul_comm β] at f4
  have m1 : (w i j₁, u k l₁) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h1⟩
  have m2 : (w i' j₃, u k l₃) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h3⟩
  have m3 : (u k l₁, w i j₁) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h1⟩
  have m4 : (u k' l₂, w i j₂) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h2⟩
  have d1 : (w i j₁, u k l₁) ≠ (w i' j₃, u k l₃) := fun e => hi (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).1
  have d2 : (u k l₁, w i j₁) ≠ (u k' l₂, w i j₂) := fun e => hk (H.bY.inj _ _ _ _ (Prod.mk.inj e).1).1
  have t1 := RR_two (f := fun p => gain x Om X p.1 p.2) (fun _ => gain_nonneg _ _ _ _) m1 m2 d1
  have t2 := RR_two (f := fun p => gain x Om Y p.1 p.2) (fun _ => gain_nonneg _ _ _ _) m3 m4 d2
  have o1 := om_two (Om := Om) m1 m2 d1
  have o2 := om_two (Om := Om) m3 m4 d2
  have r1 : 0 ≤ ∑ v ∈ Arr G X Y, gain x Om X v Y := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  have r2 : 0 ≤ ∑ v ∈ Arr G Y X, gain x Om Y v X := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  have := four_omitted (o0 := Om (u k l₁) (w i j₁)) (o1 := Om (w i j₁) (u k l₁)) (o2 := Om (u k' l₂) (w i j₂))
    (o3 := Om (w i' j₃) (u k l₃)) (n := om G Om X Y + om G Om Y X) (phi_nonneg α) (phi_nonneg β)
    (phi_nonneg ((1 - α) * β)) (phi_nonneg ((1 - β) * α))
    (by have := phi_nonneg α; linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by simp only at o1 o2; omega)
  unfold TT
  simp only [gain, Fd_eq, eα, eβ, ← hα, ← hβ] at t1 t2 r1 r2 ⊢
  linarith

lemma arrow_gain (hO : ∀ v z, Om v z → ¬IsShared G z) (hX : IsShared G X) {v : V} (hv : v ∈ Arr G Y X) :
    phi (cosq (x X) (x Y)) ≤ ∑ v ∈ Arr G Y X, gain x Om Y v X := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => gain_nonneg _ _ _ _) hv)
  unfold gain; rw [if_neg fun h => hO _ _ h hX]; rfl

/-- **An arrow and one right angle** between mates. -/
theorem gain_arrow_one (hx : IsEmbedding G x) (H : Two G X Y w u) (hO : ∀ v z, Om v z → ¬IsShared G z)
    (hX : IsShared G X) {v : V} (hv : v ∈ Arr G Y X) {i j k l : Fin 2} (h : Partner G (w i j) (u k l)) :
    157 - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := by
  have pos : Position G x := ⟨hx.ne_zero, hx.orth⟩
  obtain ⟨j', hj⟩ : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩
  obtain ⟨l', hl⟩ : ∃ l', l ≠ l' := ⟨l + 1, by fin_cases l <;> decide⟩
  have a := arrow_gain (x := x) hO hX hv
  have er := edge_rel pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i _ _ hj) (H.bY.adj k l) h.1
  have f := phi_three (cosq_nonneg (x (w i j)) (x Y))
    (cosq_le_one pos (H.bY.adj k l) (H.bY.adj k l') (H.bY.tri k l l' hl) _) (cosq_nonneg (x (u k l)) (x X))
    (cosq_le_one pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i j j' hj) _)
  rw [er] at f
  have m1 : (w i j, u k l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h⟩
  have m3 : (u k l, w i j) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h⟩
  have t1 := Finset.single_le_sum (f := fun p : V × V => gain x Om X p.1 p.2) (fun _ _ => gain_nonneg _ _ _ _) m1
  have t2 := Finset.single_le_sum (f := fun p : V × V => gain x Om Y p.1 p.2) (fun _ _ => gain_nonneg _ _ _ _) m3
  have r1 : 0 ≤ ∑ v ∈ Arr G X Y, gain x Om X v Y := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  have p0 := phi_nonneg (cosq (x X) (x Y))
  have o1 := om_one (Om := Om) m1
  have o2 := om_one (Om := Om) m3
  have g1 := gain_nonneg (x := x) Om X (w i j) (u k l)
  have g2 := gain_nonneg (x := x) Om Y (u k l) (w i j)
  unfold TT
  rcases Nat.eq_zero_or_pos (om G Om X Y + om G Om Y X) with h0 | h0
  · have n1 : ¬Om (w i j) (u k l) := fun h => by rw [if_pos h] at o1; omega
    have n2 : ¬Om (u k l) (w i j) := fun h => by rw [if_pos h] at o2; omega
    rw [h0]
    simp only [gain, n1, n2, if_false, Fd_eq] at t1 t2 r1 a ⊢
    push_cast; linarith
  · have : (1:ℝ) ≤ ((om G Om X Y + om G Om Y X : ℕ) : ℝ) := by exact_mod_cast h0
    linarith

/-- **An arrow and two right angles** between mates. -/
theorem gain_arrow_two (hx : IsEmbedding G x) (H : Two G X Y w u) (hO : ∀ v z, Om v z → ¬IsShared G z)
    (hX : IsShared G X) {v : V} (hv : v ∈ Arr G Y X) {i i' j j' k l l' : Fin 2} (hi : i ≠ i')
    (h : Partner G (w i j) (u k l)) (h' : Partner G (w i' j') (u k l')) :
    333 - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := by
  have pos : Position G x := ⟨hx.ne_zero, hx.orth⟩
  have hl : l ≠ l' := fun e => by subst e; exact hi (H.swap.right h.1.symm h'.1.symm).1
  have a := arrow_gain (x := x) hO hX hv
  have cp : ∀ i j l l', l ≠ l' → G.Adj (w i j) (u k l) →
      157 / 1000 ≤ phi (cosq (x (w i j)) (x Y)) + phi (cosq (x (u k l)) (x X)) + phi (cosq (x X) (x Y)) := by
    intro i j l l' hl h
    obtain ⟨j', hj⟩ : ∃ j', j ≠ j' := ⟨j + 1, by fin_cases j <;> decide⟩
    have er := edge_rel pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i _ _ hj) (H.bY.adj k l) h
    have f := phi_three (cosq_nonneg (x (w i j)) (x Y))
      (cosq_le_one pos (H.bY.adj k l) (H.bY.adj k l') (H.bY.tri k l l' hl) _) (cosq_nonneg (x (u k l)) (x X))
      (cosq_le_one pos (H.bX.adj i j) (H.bX.adj i j') (H.bX.tri i j j' hj) _)
    rwa [er] at f
  have f1 := cp i j l l' hl h.1
  have f2 := cp i' j' l' l hl.symm h'.1
  have s := frame_sum pos (H.bY.adj k l) (H.bY.adj k l') (H.bY.tri k _ _ hl) X
  have f3 := phi_base s
  rw [cosq_comm (x X) (x (u k l)), cosq_comm (x X) (x (u k l'))] at f3
  have m1 : (w i j, u k l) ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h⟩
  have m2 : (w i' j', u k l') ∈ RR G X Y := mem_RR.2 ⟨mateX H _ _, mateY H _ _, h'⟩
  have m3 : (u k l, w i j) ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h⟩
  have m4 : (u k l', w i' j') ∈ RR G Y X := mem_RR.2 ⟨mateY H _ _, mateX H _ _, partner_symm h'⟩
  have d1 : (w i j, u k l) ≠ (w i' j', u k l') := fun e => hi (H.bX.inj _ _ _ _ (Prod.mk.inj e).1).1
  have d2 : (u k l, w i j) ≠ (u k l', w i' j') := fun e => hl (H.bY.inj _ _ _ _ (Prod.mk.inj e).1).2
  have t1 := RR_two (f := fun p => gain x Om X p.1 p.2) (fun _ => gain_nonneg _ _ _ _) m1 m2 d1
  have t2 := RR_two (f := fun p => gain x Om Y p.1 p.2) (fun _ => gain_nonneg _ _ _ _) m3 m4 d2
  have o1 := om_two (Om := Om) m1 m2 d1
  have o2 := om_two (Om := Om) m3 m4 d2
  have r1 : 0 ≤ ∑ v ∈ Arr G X Y, gain x Om X v Y := Finset.sum_nonneg fun _ _ => gain_nonneg _ _ _ _
  have p0 := phi_nonneg (cosq (x X) (x Y))
  have p1 := phi_nonneg (cosq (x (w i j)) (x Y))
  have p2 := phi_nonneg (cosq (x (w i' j')) (x Y))
  have p3 := phi_nonneg (cosq (x (u k l)) (x X))
  have p4 := phi_nonneg (cosq (x (u k l')) (x X))
  unfold TT
  simp only [gain, Fd_eq] at t1 t2 r1 a ⊢
  generalize hn : om G Om X Y + om G Om Y X = n at *
  have hn' : (if Om (w i j) (u k l) then 1 else 0) + (if Om (w i' j') (u k l') then 1 else 0) +
      ((if Om (u k l) (w i j) then 1 else 0) + (if Om (u k l') (w i' j') then 1 else 0)) ≤ n := by
    rw [← hn]; exact add_le_add o1 o2
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have c0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    by_cases q1 : Om (w i j) (u k l) <;> by_cases q2 : Om (w i' j') (u k l') <;> by_cases q3 : Om (u k l) (w i j) <;>
      by_cases q4 : Om (u k l') (w i' j') <;> simp only [q1, q2, q3, q4, if_true, if_false] at hn' t1 t2 <;>
      first
        | omega
        | (have : (1:ℝ) ≤ n := by exact_mod_cast hn'
           linarith)
        | linarith
  · have : (2:ℝ) ≤ n := by exact_mod_cast h2
    have : 0 ≤ ∑ p ∈ RR G X Y, (if Om p.1 p.2 then 0 else phi (cosq (x p.2) (x X))) :=
      Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, phi_nonneg _]
    have : 0 ≤ ∑ p ∈ RR G Y X, (if Om p.1 p.2 then 0 else phi (cosq (x p.2) (x Y))) :=
      Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, phi_nonneg _]
    linarith

/-- At most one right angle per pair of bases. -/
lemma card_RR (H : Two G X Y w u) : (RR G X Y).card ≤
    ∑ q : Fin 2 × Fin 2, if ∃ j l, Partner G (w q.1 j) (u q.2 l) then 1 else 0 := by
  rw [← Finset.card_filter]
  have a : ∀ v, ∃ i, v ∈ mates G X → ∃ j, v = w i j := fun v => by
    by_cases h : v ∈ mates G X
    · obtain ⟨i, j, e⟩ := (H.bX.mem v).1 h; exact ⟨i, fun _ => ⟨j, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have b : ∀ v, ∃ i, v ∈ mates G Y → ∃ j, v = u i j := fun v => by
    by_cases h : v ∈ mates G Y
    · obtain ⟨i, j, e⟩ := (H.bY.mem v).1 h; exact ⟨i, fun _ => ⟨j, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using a
  choose g hg using b
  refine Finset.card_le_card_of_injOn (fun p => (f p.1, g p.2)) (fun p hp => ?_) fun p hp q hq e => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (p.1, p.2) ∈ RR G X Y from hp)
    obtain ⟨j, e1⟩ := hf _ h1
    obtain ⟨l, e2⟩ := hg _ h2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, l, ?_⟩)
    show Partner G (w (f p.1) j) (u (g p.2) l)
    rw [← e1, ← e2]; exact h3
  · obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (p.1, p.2) ∈ RR G X Y from hp)
    obtain ⟨k1, k2, k3⟩ := mem_RR.1 (show (q.1, q.2) ∈ RR G X Y from hq)
    obtain ⟨j, e1⟩ := hf _ h1
    obtain ⟨l, e2⟩ := hg _ h2
    obtain ⟨j', e3⟩ := hf _ k1
    obtain ⟨l', e4⟩ := hg _ k2
    obtain ⟨c1, c2⟩ := Prod.mk.inj e
    rw [← c1] at e3; rw [← c2] at e4
    have h3 := h3.1; have k3 := k3.1
    rw [e1, e2] at h3; rw [e3, e4] at k3
    obtain ⟨rfl, rfl⟩ := H.cell h3 k3
    exact Prod.ext (e1.trans e3.symm) (e2.trans e4.symm)

/-- With an arrow. -/
theorem pair_arrow (hx : IsEmbedding G x) (H : Two G X Y w u) (hO : ∀ v z, Om v z → ¬IsShared G z)
    (hX : IsShared G X) (hA : (Arr G Y X).Nonempty) {L : ℝ} (L0 : 177 ≤ L) :
    L * ((RR G X Y).card - 2) + 333 * ((Arr G X Y).card + (Arr G Y X).card)
      - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := by
  obtain ⟨v, hv⟩ := hA
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨k, l, rfl⟩ := (H.bY.mem v).1 hv1
  have hXu := hv2.1.symm
  have c1 : (Arr G X Y).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
    obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, j, rfl⟩ := (H.bX.mem z).1 z1
    exact H.arrow_two hXu z2.1.symm
  have c2 : (Arr G Y X).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    obtain ⟨i, j, rfl⟩ := (H.bY.mem a).1 a1
    obtain ⟨i', j', rfl⟩ := (H.bY.mem b).1 b1
    obtain ⟨rfl, rfl⟩ := H.arrow_one a2.1.symm b2.1.symm
    rfl
  have c2' : ((Arr G Y X).card : ℝ) ≤ 1 := by exact_mod_cast c2
  have r := card_RR H
  rw [Fintype.sum_prod_type] at r
  simp only [Fin.sum_univ_two] at r
  have no : ∀ i, ¬∃ j l', Partner G (w i j) (u k l') := fun i ⟨j, l', h⟩ => H.arrow hXu h.1
  obtain ⟨k', hk, r⟩ : ∃ k', k ≠ k' ∧ (RR G X Y).card ≤ (if ∃ j l, Partner G (w 0 j) (u k' l) then 1 else 0) +
      (if ∃ j l, Partner G (w 1 j) (u k' l) then 1 else 0) := by
    have n0 := no 0; have n1 := no 1
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · refine ⟨1, by decide, r.trans (le_of_eq ?_)⟩
      rw [if_neg n0, if_neg n1]; ring
    · refine ⟨0, by decide, r.trans (le_of_eq ?_)⟩
      rw [if_neg n0, if_neg n1]; ring
  have t0 : 0 ≤ TT G x Om X Y + TT G x Om Y X := add_nonneg (TT_nonneg _ _) (TT_nonneg _ _)
  have o0 : (0:ℝ) ≤ ((om G Om X Y + om G Om Y X : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [c1]
  by_cases p0 : ∃ j l, Partner G (w 0 j) (u k' l) <;> by_cases p1 : ∃ j l, Partner G (w 1 j) (u k' l) <;>
    simp only [p0, p1, if_true, if_false] at r
  · obtain ⟨j, l, p0⟩ := p0
    obtain ⟨j', l', p1⟩ := p1
    have g := gain_arrow_two (Om := Om) hx H hO hX hv (show (0 : Fin 2) ≠ 1 by decide) p0 p1
    have r : ((RR G X Y).card : ℝ) ≤ 2 := by exact_mod_cast r
    push_cast at *; nlinarith
  · obtain ⟨j, l, p0⟩ := p0
    have g := gain_arrow_one (Om := Om) hx H hO hX hv p0
    have r : ((RR G X Y).card : ℝ) ≤ 1 := by exact_mod_cast r
    push_cast at *; nlinarith
  · obtain ⟨j, l, p1⟩ := p1
    have g := gain_arrow_one (Om := Om) hx H hO hX hv p1
    have r : ((RR G X Y).card : ℝ) ≤ 1 := by exact_mod_cast r
    push_cast at *; nlinarith
  · have r : ((RR G X Y).card : ℝ) ≤ 0 := by exact_mod_cast r
    push_cast at *; nlinarith

/-- **The gain of a pair of bow-ties**, for `L` between 177 and 333. -/
theorem pair_gain (hx : IsEmbedding G x) (H : Two G X Y w u) (hO : ∀ v z, Om v z → ¬IsShared G z)
    (hX : IsShared G X) (hY : IsShared G Y) {L : ℝ} (L0 : 177 ≤ L) (L1 : L ≤ 333) :
    L * ((RR G X Y).card - 2) + 333 * ((Arr G X Y).card + (Arr G Y X).card)
      - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := by
  rcases (Arr G Y X).eq_empty_or_nonempty with a1 | a1
  swap
  · exact pair_arrow hx H hO hX a1 L0
  rcases (Arr G X Y).eq_empty_or_nonempty with a2 | a2
  swap
  · have := pair_arrow hx H.swap hO hY a2 L0
    rw [RR_swap Y X, add_comm (om G Om Y X), add_comm (TT G x Om Y X), add_comm ((Arr G Y X).card : ℝ)] at this
    exact this
  rw [a1, a2]
  have t0 : 0 ≤ TT G x Om X Y + TT G x Om Y X := add_nonneg (TT_nonneg _ _) (TT_nonneg _ _)
  have o0 : (0:ℝ) ≤ ((om G Om X Y + om G Om Y X : ℕ) : ℝ) := Nat.cast_nonneg _
  have r := card_RR H
  rw [Fintype.sum_prod_type] at r
  simp only [Fin.sum_univ_two] at r
  have triv : (RR G X Y).card ≤ 2 → L * ((RR G X Y).card - 2) + 333 * (((∅ : Finset V).card : ℝ) + (∅ : Finset V).card)
      - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := fun h => by
    have h : ((RR G X Y).card : ℝ) ≤ 2 := by exact_mod_cast h
    simp only [Finset.card_empty, Nat.cast_zero]; nlinarith
  have fin : (RR G X Y).card ≤ 3 → 333 - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤
      1000 * (TT G x Om X Y + TT G x Om Y X) → L * ((RR G X Y).card - 2) +
      333 * (((∅ : Finset V).card : ℝ) + (∅ : Finset V).card)
      - 176 * ((om G Om X Y + om G Om Y X : ℕ) : ℝ) ≤ 1000 * (TT G x Om X Y + TT G x Om Y X) := fun h g => by
    have h : ((RR G X Y).card : ℝ) ≤ 3 := by exact_mod_cast h
    simp only [Finset.card_empty, Nat.cast_zero]; nlinarith
  by_cases p00 : ∃ j l, Partner G (w 0 j) (u 0 l) <;> by_cases p01 : ∃ j l, Partner G (w 0 j) (u 1 l) <;>
    by_cases p10 : ∃ j l, Partner G (w 1 j) (u 0 l) <;> by_cases p11 : ∃ j l, Partner G (w 1 j) (u 1 l) <;>
    simp only [p00, p01, p10, p11, if_true, if_false] at r <;> try exact triv (by omega)
  · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10; obtain ⟨_, _, h4⟩ := p11
    exact (H.not_four hx h1.1 h2.1 h3.1 h4.1).elim
  · obtain ⟨_, _, h1⟩ := p00; obtain ⟨_, _, h2⟩ := p01; obtain ⟨_, _, h3⟩ := p10
    exact fin r (gain_three hx H (by decide) (by decide) h1 h2 h3)
  · obtain ⟨_, _, h1⟩ := p01; obtain ⟨_, _, h2⟩ := p00; obtain ⟨_, _, h3⟩ := p11
    exact fin r (gain_three hx H (by decide) (by decide) h1 h2 h3)
  · obtain ⟨_, _, h1⟩ := p10; obtain ⟨_, _, h2⟩ := p11; obtain ⟨_, _, h3⟩ := p00
    exact fin r (gain_three hx H (by decide) (by decide) h1 h2 h3)
  · obtain ⟨_, _, h1⟩ := p11; obtain ⟨_, _, h2⟩ := p10; obtain ⟨_, _, h3⟩ := p01
    exact fin r (gain_three hx H (by decide) (by decide) h1 h2 h3)

end Gain

end WeightedWinners
