import TwoForests.Forests
import Mathlib.Data.ZMod.Basic

/-! # Pentagons and rectangles (section 3, second half) -/

open IntegralTurns SimpleGraph

namespace TwoForests

variable {V Φ : Type} {mem : V → Φ → Prop} {σ : V → Bool}

/-- Two different rays of one frame. -/
def Near (mem : V → Φ → Prop) (u v : V) : Prop := u ≠ v ∧ ∃ F, mem u F ∧ mem v F

/-- No four rays with a right angle between neighbours. -/
def NoSquares (mem : V → Φ → Prop) : Prop := ∀ a b c d, a ≠ c → b ≠ d → Near mem a b → Near mem b c → Near mem c d → Near mem d a → False

/-- A **pentagon**: five different rays, neighbours in a common frame. -/
def IsPentagon (mem : V → Φ → Prop) (v : ZMod 5 → V) : Prop := Function.Injective v ∧ ∀ i, Near mem (v i) (v (i + 1))

/-- **A ring of five turns around a rectangle.**  `P, Q, R, S` are the corners.  The side `S P` has two pivots `x`, `y` (with the frame `H` between them) on the side `b`;
the sides `P Q`, `Q R`, `R S` have one pivot each: `p` on the other side, `q` on the side `b`, `r` on the other side. -/
structure Around (mem : V → Φ → Prop) (σ : V → Bool) (b : Bool) (P Q R S H : Φ) (x y p q r : V) : Prop where
  sx : σ x = b
  sy : σ y = b
  sq : σ q = b
  sp : σ p = !b
  sr : σ r = !b
  xS : mem x S
  xH : mem x H
  yH : mem y H
  yP : mem y P
  pP : mem p P
  pQ : mem p Q
  qQ : mem q Q
  qR : mem q R
  rR : mem r R
  rS : mem r S
  xy : x ≠ y
  SH : S ≠ H
  HP : H ≠ P
  PQ : P ≠ Q
  QR : Q ≠ R
  RS : R ≠ S

theorem Near.symm {u v : V} (h : Near mem u v) : Near mem v u := ⟨h.1.symm, h.2.imp fun _ k => k.symm⟩

section
variable (S : Sides mem σ)
include S

/-- There is no closed path of length at most four on one side. -/
theorem Sides.no_four {b : Bool} {x y z t : V} {F G H I : Φ} (hx : σ x = b) (hy : σ y = b) (hz : σ z = b) (ht : σ t = b) (h1 : mem x F) (h2 : mem x G) (h3 : mem y G)
    (h4 : mem y H) (h5 : mem z H) (h6 : mem z I) (h7 : mem t I) (h8 : mem t F) (xy : x ≠ y) (yz : y ≠ z) (zt : z ≠ t) (FG : F ≠ G) (GH : G ≠ H) (HI : H ≠ I) (IF : I ≠ F) : False :=
  S.closed b x t F F (((Chain.one ⟨hx, h1⟩ ⟨hx, h2⟩ FG).snoc xy.symm ⟨hy, h3⟩ ⟨hy, h4⟩ GH).snoc yz.symm ⟨hz, h5⟩ ⟨hz, h6⟩ HI |>.snoc zt.symm ⟨ht, h7⟩ ⟨ht, h8⟩ IF) rfl

theorem Sides.no_three {b : Bool} {x y z : V} {F G H : Φ} (hx : σ x = b) (hy : σ y = b) (hz : σ z = b) (h1 : mem x F) (h2 : mem x G) (h3 : mem y G)
    (h4 : mem y H) (h5 : mem z H) (h6 : mem z F) (xy : x ≠ y) (yz : y ≠ z) (FG : F ≠ G) (GH : G ≠ H) (HF : H ≠ F) : False :=
  S.closed b x z F F ((Chain.one ⟨hx, h1⟩ ⟨hx, h2⟩ FG).snoc xy.symm ⟨hy, h3⟩ ⟨hy, h4⟩ GH |>.snoc yz.symm ⟨hz, h5⟩ ⟨hz, h6⟩ HF) rfl

/-- Two frames are not joined both by one pivot and by two pivots of one side. -/
theorem Sides.one_or_two {b : Bool} {x y z : V} {F G H : Φ} (hx : σ x = b) (hy : σ y = b) (hz : σ z = b) (h1 : mem x F) (h2 : mem x H) (h3 : mem y H)
    (h4 : mem y G) (h5 : mem z G) (h6 : mem z F) (xy : x ≠ y) (FH : F ≠ H) (HG : H ≠ G) (GF : G ≠ F) : False := by
  by_cases yz : y = z
  · subst yz; exact xy (S.once F H FH x y h1 h2 h6 h3)
  · exact S.no_three hx hy hz h1 h2 h3 h4 h5 h6 xy yz FH HG GF

/-- The two pivots between two frames are given by the frames. -/
theorem Sides.two_unique {b : Bool} {x y x' y' : V} {F G H H' : Φ} (hx : σ x = b) (hy : σ y = b) (hx' : σ x' = b) (hy' : σ y' = b) (h1 : mem x F) (h2 : mem x H)
    (h3 : mem y H) (h4 : mem y G) (k1 : mem x' F) (k2 : mem x' H') (k3 : mem y' H') (k4 : mem y' G) (xy : x ≠ y) (xy' : x' ≠ y') (FH : F ≠ H) (HG : H ≠ G)
    (FH' : F ≠ H') (HG' : H' ≠ G) : x = x' ∧ y = y' := by
  by_cases e : y = y'
  · subst e
    refine ⟨?_, rfl⟩
    by_contra n
    have HH : H ≠ H' := by rintro rfl; exact n (S.once F H FH x x' h1 h2 k1 k2)
    exact S.no_three hx hy hx' h1 h2 h3 k3 k2 k1 xy xy'.symm FH HH FH'.symm
  · exact (S.no_four hx hy hy' hx' h1 h2 h3 h4 k4 k3 k2 k1 xy e xy'.symm FH HG HG'.symm FH'.symm).elim

end

section
variable {b : Bool} {P Q R T H : Φ} {x y p q r : V} (A : Around mem σ b P Q R T H x y p q r)
include A

/-- The blocks of the four corners: `S`, `P` in one block and `Q`, `R` in another on the side `b`; `P`, `Q` and `R`, `S` on the other side. -/
theorem Around.corners : block mem σ b T = block mem σ b P ∧ block mem σ b Q = block mem σ b R ∧ block mem σ (!b) P = block mem σ (!b) Q ∧ block mem σ (!b) R = block mem σ (!b) T :=
  ⟨block_eq.2 ((reach_pivot A.sx A.xS A.xH).trans (reach_pivot A.sy A.yH A.yP)), block_eq.2 (reach_pivot A.sq A.qQ A.qR),
    block_eq.2 (reach_pivot A.sp A.pP A.pQ), block_eq.2 (reach_pivot A.sr A.rR A.rS)⟩

theorem Around.mixed : ∀ F, F = P ∨ F = Q ∨ F = R ∨ F = T → ∀ c, ∃ v, σ v = c ∧ mem v F := by
  have h : ∀ c, c = b ∨ c = !b := fun c => by cases c <;> cases b <;> simp
  rintro F (rfl | rfl | rfl | rfl) c <;> rcases h c with rfl | rfl
  exacts [⟨y, A.sy, A.yP⟩, ⟨p, A.sp, A.pP⟩, ⟨q, A.sq, A.qQ⟩, ⟨p, A.sp, A.pQ⟩, ⟨q, A.sq, A.qR⟩, ⟨r, A.sr, A.rR⟩, ⟨x, A.sx, A.xS⟩, ⟨r, A.sr, A.rS⟩]

/-- **The four corners are the cells of two different blocks on each side.** -/
theorem Around.distinct (S : Sides mem σ) : block mem σ b P ≠ block mem σ b Q ∧ block mem σ (!b) Q ≠ block mem σ (!b) R := by
  obtain ⟨h1, h2, h3, h4⟩ := A.corners
  exact ⟨fun e => A.PQ (S.cell e h3), fun e => A.QR (S.cell h2 e)⟩

/-- The other direction of reading. -/
theorem Around.reverse : Around mem σ b T R Q P H y x r q p :=
  ⟨A.sy, A.sx, A.sq, A.sr, A.sp, A.yP, A.yH, A.xH, A.xS, A.rS, A.rR, A.qR, A.qQ, A.pQ, A.pP, A.xy.symm, A.HP.symm, A.SH.symm, A.RS.symm, A.QR.symm, A.PQ.symm⟩

/-- **From a rectangle to a pentagon.** -/
theorem Around.pentagon (S : Sides mem σ) : ∃ v : ZMod 5 → V, IsPentagon mem v ∧ Set.range v = {x, y, p, q, r} := by
  obtain ⟨d1, d2⟩ := A.distinct S
  have nb : ∀ {u v : V}, σ u = b → σ v = !b → u ≠ v := fun h k e => by subst e; rw [h] at k; cases b <;> simp at k
  have qx : q ≠ y := by rintro rfl; exact d1 ((blockOf_eq A.sq A.yP).symm.trans (blockOf_eq A.sq A.qQ))
  have qx' : q ≠ x := by rintro rfl; exact d1 (A.corners.1.symm.trans ((blockOf_eq A.sq A.xS).symm.trans (blockOf_eq A.sq A.qQ)))
  have pr : p ≠ r := by rintro rfl; exact d2 ((blockOf_eq A.sp A.pQ).symm.trans (blockOf_eq A.sp A.rR))
  have h1 := nb A.sx A.sp; have h2 := nb A.sx A.sr; have h3 := nb A.sy A.sp; have h4 := nb A.sy A.sr; have h5 := nb A.sq A.sp; have h6 := nb A.sq A.sr
  refine ⟨fun i => ![x, y, p, q, r] i, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    have xy := A.xy
    change Fin 5 at i; change Fin 5 at j
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; first | exact absurd h (by assumption) | exact absurd h.symm (by assumption))
  · intro i
    change Fin 5 at i
    fin_cases i
    · exact ⟨A.xy, H, A.xH, A.yH⟩
    · exact ⟨h3, P, A.yP, A.pP⟩
    · exact ⟨h5.symm, Q, A.pQ, A.qQ⟩
    · exact ⟨h6, R, A.qR, A.rR⟩
    · exact ⟨h2.symm, T, A.rS, A.xS⟩
  · ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; change Fin 5 at i; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨(0 : Fin 5), rfl⟩, ⟨(1 : Fin 5), rfl⟩, ⟨(2 : Fin 5), rfl⟩, ⟨(3 : Fin 5), rfl⟩, ⟨(4 : Fin 5), rfl⟩]

end

/-- **Any rectangle of mixed frames has at least five pivots**: its four sides do not all have one pivot. -/
theorem Sides.five_pivots (S : Sides mem σ) (sq : NoSquares mem) {b : Bool} {P Q R T : Φ} {p q r x : V} (sp : σ p = !b) (sq' : σ q = b) (sr : σ r = !b) (sx : σ x = b)
    (pP : mem p P) (pQ : mem p Q) (qQ : mem q Q) (qR : mem q R) (rR : mem r R) (rT : mem r T) (xT : mem x T) (xP : mem x P) (PQ : P ≠ Q) (QR : Q ≠ R) : False := by
  have nb : ∀ {u v : V}, σ u = b → σ v = !b → u ≠ v := fun h k e => by subst e; rw [h] at k; cases b <;> simp at k
  have qx : q ≠ x := by rintro rfl; exact PQ (S.cell (block_eq.2 (reach_pivot sx xP qQ)) (block_eq.2 (reach_pivot sp pP pQ)))
  have pr : p ≠ r := by rintro rfl; exact QR (S.cell (block_eq.2 (reach_pivot sq' qQ qR)) (block_eq.2 (reach_pivot sp pQ rR)))
  exact sq p q r x pr qx ⟨(nb sq' sp).symm, Q, pQ, qQ⟩ ⟨nb sq' sr, R, qR, rR⟩ ⟨(nb sx sr).symm, T, rT, xT⟩ ⟨nb sx sp, P, xP, pP⟩

/-! ### From a pentagon to a rectangle -/

theorem distance_two : ∀ i j : ZMod 5, i ≠ j → ∃ k, (k = i ∨ k = i + 1 ∨ k = j ∨ k = j + 1) ∧ (k + 2 = i ∨ k + 2 = i + 1 ∨ k + 2 = j ∨ k + 2 = j + 1) := by decide

theorem patterns_fin : ∀ s : Fin 5 → Bool, (∃ i : Fin 5, s i = s (i + 1) ∧ ∀ j, s j = s (j + 1) → j = i) ∨ (∀ i, s i = s 0) ∨
    ∃ (i : Fin 5) (b : Bool), (s i = b ∧ s (i + 1) = b ∧ s (i + 2) = b ∧ s (i + 3) = b ∧ s (i + 4) = !b) ∨
      (s i = b ∧ s (i + 1) = b ∧ s (i + 2) = b ∧ s (i + 3) = !b ∧ s (i + 4) = !b) := by decide +kernel

theorem patterns (s : ZMod 5 → Bool) : (∃ i : ZMod 5, s i = s (i + 1) ∧ ∀ j, s j = s (j + 1) → j = i) ∨ (∀ i, s i = s 0) ∨
    ∃ (i : ZMod 5) (b : Bool), (s i = b ∧ s (i + 1) = b ∧ s (i + 2) = b ∧ s (i + 3) = b ∧ s (i + 4) = !b) ∨
      (s i = b ∧ s (i + 1) = b ∧ s (i + 2) = b ∧ s (i + 3) = !b ∧ s (i + 4) = !b) := patterns_fin s

theorem apart : ∀ k : ZMod 5, k ≠ k + 3 ∧ k + 2 ≠ k + 4 ∧ k ≠ k + 2 := by decide

/-- **Every pentagon goes around a rectangle**: exactly one pair of neighbours is on one side, and the four other frames are corners. -/
theorem Sides.around (S : Sides mem σ) (sq : NoSquares mem) {v : ZMod 5 → V} (h : IsPentagon mem v) :
    ∃ i, (∀ j, σ (v j) = σ (v (j + 1)) ↔ j = i) ∧ ∃ P Q R T H, Around mem σ (σ (v i)) P Q R T H (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4)) := by
  obtain ⟨inj, near⟩ := h
  have near' := near
  choose ne F f1 f2 using near
  have two : ∀ k, ¬Near mem (v k) (v (k + 2)) := fun k c => by
    have a := near' (k + 2); have b := near' (k + 3); have d := near' (k + 4)
    have e1 : k + 2 + 1 = k + 3 := by ring
    have e2 : k + 3 + 1 = k + 4 := by ring
    have e3 : k + 4 + 1 = k := by linear_combination (by decide : (5 : ZMod 5) = 0)
    rw [e1] at a; rw [e2] at b; rw [e3] at d
    exact sq _ _ _ _ (fun e => (apart k).1 (inj e)) (fun e => (apart k).2.1 (inj e)) c a b d
  have fne : ∀ i j, i ≠ j → F i ≠ F j := fun i j ij e => by
    obtain ⟨k, h1, h2⟩ := distance_two i j ij
    have m : ∀ l, (l = i ∨ l = i + 1 ∨ l = j ∨ l = j + 1) → mem (v l) (F i) := by
      rintro l (rfl | rfl | rfl | rfl)
      exacts [f1 _, f2 _, e ▸ f1 _, e ▸ f2 _]
    exact two k ⟨fun e => (apart k).2.2 (inj e), F i, m _ h1, m _ h2⟩
  -- the frames `F (i - 1)`, `F i` at the ray `v i`
  have g : ∀ i, mem (v (i + 1)) (F i) ∧ mem (v (i + 1)) (F (i + 1)) := fun i => ⟨f2 i, f1 (i + 1)⟩
  have add : ∀ i a b c : ZMod 5, a + b = c → i + a + b = i + c := fun i a b c h => by rw [add_assoc, h]
  have g' : ∀ i a c : ZMod 5, a + 1 = c → mem (v (i + c)) (F (i + a)) ∧ mem (v (i + c)) (F (i + c)) := fun i a c h => by
    have := g (i + a); rwa [add i a 1 c h] at this
  have n' : ∀ i a c : ZMod 5, a ≠ c → F (i + a) ≠ F (i + c) := fun i a c h => fne _ _ fun e => h (add_left_cancel e)
  have vn : ∀ i a c : ZMod 5, a ≠ c → v (i + a) ≠ v (i + c) := fun i a c h e => h (add_left_cancel (inj e))
  rcases patterns (fun i => σ (v i)) with u | u | ⟨i, b, u | u⟩
  · obtain ⟨i, hi, un⟩ := u
    have eqv : ∀ j : ZMod 5, σ (v j) = σ (v (j + 1)) ↔ j = i := fun j => ⟨fun h => un j h, fun h => by subst h; exact hi⟩
    have other : ∀ a c : ZMod 5, a + 1 = c → a ≠ 0 → σ (v (i + c)) = !σ (v (i + a)) := fun a c e a0 => by
      have := (eqv (i + a)).not.2 (fun k => a0 (by simpa using k))
      rw [add i a 1 c e] at this
      revert this; cases σ (v (i + a)) <;> cases σ (v (i + c)) <;> simp
    have s1 : σ (v (i + 1)) = σ (v i) := ((eqv i).2 rfl).symm
    have s2 := other 1 2 (by decide) (by decide)
    have s3 := other 2 3 (by decide) (by decide)
    have s4 := other 3 4 (by decide) (by decide)
    rw [s1] at s2; rw [s2, Bool.not_not] at s3; rw [s3] at s4
    have z : ∀ w : ZMod 5 → Prop, w (i + 0) → w i := fun w h => by simpa using h
    have a0 := g' i 4 0 (by decide); have a1 := g' i 0 1 (by decide); have a2 := g' i 1 2 (by decide); have a3 := g' i 2 3 (by decide); have a4 := g' i 3 4 (by decide)
    have v0 := vn i 0 1 (by decide)
    have n1 := n' i 4 0 (by decide); have n2 := n' i 0 1 (by decide); have n3 := n' i 1 2 (by decide); have n4 := n' i 2 3 (by decide); have n5 := n' i 3 4 (by decide)
    rw [add_zero] at a0 a1 v0 n1 n2
    exact ⟨i, eqv, F (i + 1), F (i + 2), F (i + 3), F (i + 4), F i, rfl, s1, s3, s2, s4, a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, v0, n1, n2, n3, n4, n5⟩
  · exfalso
    have a0 := g' 0 4 0 (by decide); have a1 := g' 0 0 1 (by decide); have a2 := g' 0 1 2 (by decide); have a3 := g' 0 2 3 (by decide); have a4 := g' 0 3 4 (by decide)
    have c := fun i : ZMod 5 => u (0 + i)
    refine S.closed (σ (v 0)) _ _ _ _ ((Chain.snoc (Chain.snoc (Chain.snoc (Chain.snoc (Chain.one ⟨c 0, a0.1⟩ ⟨c 0, a0.2⟩ (n' 0 4 0 (by decide))) (vn 0 1 0 (by decide)) ⟨c 1, a1.1⟩ ⟨c 1, a1.2⟩ (n' 0 0 1 (by decide)))
      (vn 0 2 1 (by decide)) ⟨c 2, a2.1⟩ ⟨c 2, a2.2⟩ (n' 0 1 2 (by decide))) (vn 0 3 2 (by decide)) ⟨c 3, a3.1⟩ ⟨c 3, a3.2⟩ (n' 0 2 3 (by decide))) (vn 0 4 3 (by decide)) ⟨c 4, a4.1⟩ ⟨c 4, a4.2⟩ (n' 0 3 4 (by decide)))) rfl
  · exfalso
    obtain ⟨u0, u1, u2, u3, u4⟩ := u
    have a0 := g' i 4 0 (by decide); have a1 := g' i 0 1 (by decide); have a2 := g' i 1 2 (by decide); have a3 := g' i 2 3 (by decide); have a4 := g' i 3 4 (by decide)
    have u0 : σ (v (i + 0)) = b := by rw [add_zero]; exact u0
    have r1 := ((reach_pivot u0 a0.1 a0.2).trans (reach_pivot u1 a1.1 a1.2)).trans ((reach_pivot u2 a2.1 a2.2).trans (reach_pivot u3 a3.1 a3.2))
    have r2 := reach_pivot u4 a4.1 a4.2
    exact n' i 4 3 (by decide) (S.cell (block_eq.2 r1) (block_eq.2 r2.symm))
  · exfalso
    obtain ⟨u0, u1, u2, u3, u4⟩ := u
    have a0 := g' i 4 0 (by decide); have a1 := g' i 0 1 (by decide); have a2 := g' i 1 2 (by decide); have a3 := g' i 2 3 (by decide); have a4 := g' i 3 4 (by decide)
    have u0 : σ (v (i + 0)) = b := by rw [add_zero]; exact u0
    have r1 := ((reach_pivot u0 a0.1 a0.2).trans (reach_pivot u1 a1.1 a1.2)).trans (reach_pivot u2 a2.1 a2.2)
    have r2 := (reach_pivot u3 a3.1 a3.2).trans (reach_pivot u4 a4.1 a4.2)
    exact n' i 4 2 (by decide) (S.cell (block_eq.2 r1) (block_eq.2 r2.symm))

/-! ### The correspondence -/

/-- The set of rows (`b = true`) and the set of columns (`b = false`) of a set of rays. -/
def blocksOf (mem : V → Φ → Prop) (σ : V → Bool) (s : Set V) (b : Bool) : Set (Set Φ) := {B | ∃ v ∈ s, σ v = b ∧ B = blockOf mem σ b v}

/-- A **rectangle** of the kind in the text: two blocks on each side (given as sets of blocks), whose four cells are mixed frames, three of the sides with one pivot and the fourth
with two. -/
def IsRectangle (mem : V → Φ → Prop) (σ : V → Bool) (ρ : Bool → Set (Set Φ)) : Prop :=
  ∃ b P Q R T H x y p q r, Around mem σ b P Q R T H x y p q r ∧ ρ b = {block mem σ b P, block mem σ b Q} ∧ ρ (!b) = {block mem σ (!b) Q, block mem σ (!b) R}

/-- The ray sets of the pentagons. -/
def Pentagons (mem : V → Φ → Prop) : Set (Set V) := {s | ∃ v, IsPentagon mem v ∧ Set.range v = s}

theorem Around.blocksOf {b : Bool} {P Q R T H : Φ} {x y p q r : V} (A : Around mem σ b P Q R T H x y p q r) :
    blocksOf mem σ {x, y, p, q, r} b = {block mem σ b P, block mem σ b Q} ∧ TwoForests.blocksOf mem σ {x, y, p, q, r} (!b) = {block mem σ (!b) Q, block mem σ (!b) R} := by
  obtain ⟨c1, c2, c3, c4⟩ := A.corners
  have nb : ∀ {u : V}, σ u = b → σ u = (!b) → False := fun h k => by rw [h] at k; cases b <;> simp at k
  constructor <;> ext B <;> constructor
  · rintro ⟨v, hv, s, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · left; rw [blockOf_eq s A.xS, c1]
    · left; exact blockOf_eq s A.yP
    · exact (nb s A.sp).elim
    · right; exact blockOf_eq s A.qQ
    · exact (nb s A.sr).elim
  · rintro (rfl | rfl)
    · exact ⟨y, by simp, A.sy, (blockOf_eq A.sy A.yP).symm⟩
    · exact ⟨q, by simp, A.sq, (blockOf_eq A.sq A.qQ).symm⟩
  · rintro ⟨v, hv, s, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact (nb A.sx s).elim
    · exact (nb A.sy s).elim
    · left; exact blockOf_eq s A.pQ
    · exact (nb A.sq s).elim
    · right; exact blockOf_eq s A.rR
  · rintro (rfl | rfl)
    · exact ⟨p, by simp, A.sp, (blockOf_eq A.sp A.pQ).symm⟩
    · exact ⟨r, by simp, A.sr, (blockOf_eq A.sr A.rR).symm⟩

theorem pair_cases {α : Type*} {a b c d : α} (h : ({a, b} : Set α) = {c, d}) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [Set.pair_eq_pair_iff] at h; exact h

/-- Two rings around one rectangle have the same rays. -/
theorem Sides.ring_unique (S : Sides mem σ) {b b' : Bool} {P Q R T H P' Q' R' T' H' : Φ} {x y p q r x' y' p' q' r' : V} (A : Around mem σ b P Q R T H x y p q r)
    (A' : Around mem σ b' P' Q' R' T' H' x' y' p' q' r') (h : ∀ c, blocksOf mem σ {x, y, p, q, r} c = blocksOf mem σ {x', y', p', q', r'} c) :
    ({x, y, p, q, r} : Set V) = {x', y', p', q', r'} := by
  -- the case of equal corners
  have same : ∀ {P' Q' R' T' H' : Φ} {x' y' p' q' r' : V}, Around mem σ b P' Q' R' T' H' x' y' p' q' r' → P = P' → Q = Q' → R = R' → T = T' →
      ({x, y, p, q, r} : Set V) = {x', y', p', q', r'} := by
    rintro P' Q' R' T' H' x' y' p' q' r' A' rfl rfl rfl rfl
    obtain ⟨rfl, rfl⟩ := S.two_unique A.sx A.sy A'.sx A'.sy A.xS A.xH A.yH A.yP A'.xS A'.xH A'.yH A'.yP A.xy A'.xy A.SH A.HP A'.SH A'.HP
    rw [S.once _ _ A.PQ p p' A.pP A.pQ A'.pP A'.pQ, S.once _ _ A.QR q q' A.qQ A.qR A'.qQ A'.qR, S.once _ _ A.RS r r' A.rR A.rS A'.rR A'.rS]
  obtain ⟨c1, c2, c3, c4⟩ := A.corners
  have hb : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
  rcases hb with rfl | rfl
  · obtain ⟨c1', c2', c3', c4'⟩ := A'.corners
    have h1 := h b'; have h2 := h (!b')
    rw [A.blocksOf.1, A'.blocksOf.1] at h1
    rw [A.blocksOf.2, A'.blocksOf.2] at h2
    rcases pair_cases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases pair_cases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact same A' (S.cell e1 (c3.trans (f1.trans c3'.symm))) (S.cell e2 f1) (S.cell (c2.symm.trans (e2.trans c2')) f2) (S.cell (c1.trans (e1.trans c1'.symm)) (c4.symm.trans (f2.trans c4')))
    · have := same A'.reverse (S.cell (e1.trans c1'.symm) (c3.trans (f1.trans c4'))) (S.cell (e2.trans c2') f1) (S.cell (c2.symm.trans e2) f2)
        (S.cell (c1.trans e1) (c4.symm.trans (f2.trans c3'.symm)))
      rw [this]; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · -- the side with two pivots of the second ring is the side `Q R` of the first
      have i1 : Q = P' := S.cell e2 (f1.trans c3'.symm)
      have i2 : R = T' := S.cell (c2.symm.trans (e2.trans c1'.symm)) (f2.trans c4')
      subst i1; subst i2
      exact (S.one_or_two A'.sx A'.sy A.sq A'.xS A'.xH A'.yH A'.yP A.qQ A.qR A'.xy A'.SH A'.HP A.QR).elim
    · have i1 : Q = T' := S.cell (e2.trans c1'.symm) (f1.trans c4')
      have i2 : R = P' := S.cell (c2.symm.trans e2) (f2.trans c3'.symm)
      subst i1; subst i2
      exact (S.one_or_two A'.sx A'.sy A.sq A'.xS A'.xH A'.yH A'.yP A.qR A.qQ A'.xy A'.SH A'.HP A.QR.symm).elim
  · exfalso
    obtain ⟨c1', c2', c3', c4'⟩ := A'.corners
    have h1 := h (!b); have h2 := h (!!b)
    rw [A'.blocksOf.1, A.blocksOf.2] at h1
    rw [A'.blocksOf.2] at h2
    rw [Bool.not_not] at h2 c3' c4'
    rw [A.blocksOf.1] at h2
    have sg : ∀ {F G : Φ}, block mem σ (!b) F = block mem σ (!b) G → block mem σ b F = block mem σ b G → F = G := fun u v => S.cell v u
    rcases pair_cases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases pair_cases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · -- `P'` is `P`, `T'` is `Q`
      have i1 : P' = P := sg (e1.symm.trans c3.symm) (c3'.trans f1.symm)
      have i2 : T' = Q := sg (c1'.trans e1.symm) (c4'.symm.trans f2.symm)
      subst i1; subst i2
      exact S.one_or_two A'.sx A'.sy A.sp A'.xS A'.xH A'.yH A'.yP A.pP A.pQ A'.xy A'.SH A'.HP A.PQ
    · have i1 : P' = Q := sg e1.symm (c3'.trans f2.symm)
      have i2 : T' = P := sg (c1'.trans (e1.symm.trans c3.symm)) (c4'.symm.trans f1.symm)
      subst i1; subst i2
      exact S.one_or_two A'.sx A'.sy A.sp A'.xS A'.xH A'.yH A'.yP A.pQ A.pP A'.xy A'.SH A'.HP A.PQ.symm
    · have i1 : P' = T := sg (e2.symm.trans c4) (c3'.trans (f1.symm.trans c1.symm))
      have i2 : T' = R := sg (c1'.trans e2.symm) (c4'.symm.trans (f2.symm.trans c2))
      subst i1; subst i2
      exact S.one_or_two A'.sx A'.sy A.sr A'.xS A'.xH A'.yH A'.yP A.rS A.rR A'.xy A'.SH A'.HP A.RS.symm
    · have i1 : P' = R := sg e2.symm (c3'.trans (f2.symm.trans c2))
      have i2 : T' = T := sg (c1'.trans (e2.symm.trans c4)) (c4'.symm.trans (f1.symm.trans c1.symm))
      subst i1; subst i2
      exact S.one_or_two A'.sx A'.sy A.sr A'.xS A'.xH A'.yH A'.yP A.rR A.rS A'.xy A'.SH A'.HP A.RS

/-- **Pentagons correspond to rectangles**, bijectively: a pentagon goes to the set of its rows and the set of its columns. -/
theorem Sides.bijection (S : Sides mem σ) (sq : NoSquares mem) : Set.BijOn (blocksOf mem σ) (Pentagons mem) {ρ | IsRectangle mem σ ρ} := by
  have rg : ∀ {v : ZMod 5 → V} (i : ZMod 5), Set.range v = {v i, v (i + 1), v (i + 2), v (i + 3), v (i + 4)} := fun {v} i => by
    have : ∀ i j : ZMod 5, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by decide
    ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; rcases this i j with rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro s ⟨v, hv, rfl⟩
    obtain ⟨i, -, P, Q, R, T, H, A⟩ := S.around sq hv
    exact ⟨_, P, Q, R, T, H, _, _, _, _, _, A, by rw [rg i]; exact A.blocksOf.1, by rw [rg i]; exact A.blocksOf.2⟩
  · rintro s ⟨v, hv, rfl⟩ s' ⟨v', hv', rfl⟩ e
    obtain ⟨i, -, P, Q, R, T, H, A⟩ := S.around sq hv
    obtain ⟨i', -, P', Q', R', T', H', A'⟩ := S.around sq hv'
    rw [rg i, rg i'] at e ⊢
    exact S.ring_unique A A' fun c => congrFun e c
  · rintro ρ ⟨b, P, Q, R, T, H, x, y, p, q, r, A, h1, h2⟩
    obtain ⟨v, hv, e⟩ := A.pentagon S
    refine ⟨_, ⟨v, hv, e⟩, funext fun c => ?_⟩
    have hb : c = b ∨ c = !b := by cases b <;> cases c <;> simp
    rcases hb with rfl | rfl
    · rw [h1]; exact A.blocksOf.1
    · rw [h2]; exact A.blocksOf.2

end TwoForests
