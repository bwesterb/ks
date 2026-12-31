import StrongLinks.Main
import CaseTrees.Checks

/-! # The two eights with 26 contacts as frames

READ THIS.  A further ray with two old neighbours is their common perpendicular, so it is on one of 93 (pattern A) or 95 (pattern B) known lines, listed as `points` in the coordinates of `StrongLinks.placed`.
`Pattern` is what the kernel checks about the list; `Pattern.frame`: every system of real rays with the eight bases is then a `Frame`. -/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree StrongLinks ThirtyContacts

namespace CaseTrees

/-- `f p k`, `f q (k + 1)`, … for the members `p`, `q`, … of a list. -/
def allL (f : Tri → ℕ → Bool) : List Tri → ℕ → Bool
  | [], _ => true
  | p :: l, k => f p k && fo (k +. 1) (allL f l)
theorem allL_good {f : Tri → ℕ → Bool} : ∀ {l : List Tri} {k : ℕ}, allL f l k = true → ∀ i < l.length, f (l.getD i (0, 0, 0)) (k + i) = true
  | [], _, _, i, hi => by simp at hi
  | p :: l, k, h, i, hi => by
    simp only [allL, fo_eq, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := allL_good h.2 i (by simpa using hi)
      rw [add_eq, show k + 1 + i = k + (i + 1) by omega] at this; simpa using this

/-- The common perpendicular `u` of the old rays `a`, `b` is an old ray or the known ray that the tables say. -/
def crossOK (P : Pat) (R L : List Tri) (g : Tri) (a b : ℕ) : Bool := force3 (crossT g (R.getD a (0, 0, 0)) (R.getD b (0, 0, 0))) fun u => !zeroT u &&
  fo (P.ha a &. P.ha b) fun s => bif s =. 0 then oldT u R else fo (Nat.log2 s) fun k => Nat.ble 25 k && Nat.blt (k -. 25) L.length && zeroT (cross3 u (L.getD (k -. 25) (0, 0, 0)))

/-- The checks for a pattern. -/
structure Pattern (P : Pat) (nb eD : ℕ) (m : Fin 2) (L : List Tri) : Prop where
  cross : (allN 24 fun a => allN 24 fun b => a =. b || crossOK P (rows m) L (gT m) a b) = true
  sup : allL (fun p k => !zeroT p && allL (fun q a => isZ (dotT (gT m) p q) == (P.su k) TB a) (rows m) 0) L 25 = true
  known : allL (fun p k => allL (fun q l => isZ (dotT (gT m) p q) == (r256 eD k) TB l) L 25) L 25 = true
  only : (allN L.length fun k => (Nat.mod (r256 eD (k +. 25)) (Nat.pow 2 25) =. 0) && (Nat.shiftRight (r256 eD (k +. 25)) (L.length +. 25) =. 0)) = true
  one : (allN 24 fun a => P.su a =. Nat.pow 2 a) = true
  zero : P.su 24 = 0
  old : ∀ a b : Fin 24, edge8 (pattern m) a b = (r32 nb a) TB b

theorem patternA : Pattern EightA.pat EightA.nb EightA.known 0 EightA.points := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem patternB : Pattern EightB.pat EightB.nb EightB.known 1 EightB.points := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section
variable {V : Type} {x : V → E} {e : Fin 8 → Fin 3 → V} {m : Fin 2} {X : Fin 3 → E} {C : ℝ}

/-- The old ray number `i`. -/
def oldRay (e : Fin 8 → Fin 3 → V) (i : ℕ) : V := if h : i < 24 then lab e ⟨i, h⟩ else lab e 0
theorem oldRay_fin (n : Fin 24) : oldRay e n = lab e n := dif_pos n.2

open Classical in
/-- The kind of a further ray. -/
noncomputable def kindOf (x : V → E) (e : Fin 8 → Fin 3 → V) (X : Fin 3 → E) (L : List Tri) (v : V) : ℕ :=
  if h : ∃ k < L.length, OnLine X (x v) (L.getD k (0, 0, 0)) then 25 + h.choose else if h : ∃ a < 24, ⟪x v, x (oldRay e a)⟫_ℝ = 0 then h.choose else 24

theorem dot_comm (g p q : Tri) : dotT g p q = dotT g q p := by unfold dotT; ring
theorem rows_getD (m : Fin 2) (n : Fin 24) : (rows m).getD n (0, 0, 0) = row m n := by revert m n; decide +kernel
theorem rows_length (m : Fin 2) : (rows m).length = 24 := by revert m; decide

variable {P : Pat} {nb eD nt : ℕ} {L : List Tri}

theorem Pattern.frame (K : Pattern P nb eD m L) (T : Tables P 24 nt nb eD) (hL : L.length + 25 = nt) (hx : RealRays x) (ex : Exactly x e (pattern m)) (h : Placed m x e X C) :
    Frame P 24 nt nb eD (fun v w => ⟪x v, x w⟫_ℝ = 0) (oldRay e) (kindOf x e X L) := by
  classical
  have A := h.axesT
  have fin : ∀ {i} (hi : i < 24), oldRay e i = lab e ⟨i, hi⟩ := fun hi => oldRay_fin ⟨_, hi⟩
  have sym : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact k
  have irr : ∀ {u}, ¬⟪x u, x u⟫_ℝ = 0 := fun {u} k => hx.1 u (inner_self_eq_zero.1 k)
  have sq : ∀ {u v p q}, u ≠ v → ⟪x u, x p⟫_ℝ = 0 → ⟪x v, x p⟫_ℝ = 0 → ⟪x u, x q⟫_ℝ = 0 → ⟪x v, x q⟫_ℝ = 0 → p = q := fun {u v p q} n k1 k2 k3 k4 => by
    by_contra ne
    obtain ⟨r, e⟩ := ThirtyContacts.parallel (indep hx.1 hx.2 n) (hx.1 p) (sym k3) (sym k4) (sym k1) (sym k2)
    exact hx.2 p q ne r e
  have inj : ∀ {i j}, i < 24 → j < 24 → oldRay e i = oldRay e j → i = j := fun {i j} hi hj q => by
    rw [fin hi, fin hj] at q
    obtain ⟨h1, h2⟩ := ex.disjoint _ _ _ _ q
    have h1 := congrArg Fin.val h1; have h2 := congrArg Fin.val h2
    dsimp only at h1 h2; omega
  have rg : ∀ {i} (hi : i < 24), OnLine X (x (oldRay e i)) ((rows m).getD i (0, 0, 0)) := fun hi => by
    have := h.onLine ⟨_, hi⟩
    rw [← rows_getD, ← oldRay_fin] at this; exact this
  -- the known lines
  have pt : ∀ {k}, k < L.length → zeroT (L.getD k (0, 0, 0)) = false ∧ ∀ a < 24, isZ (dotT (gT m) (L.getD k (0, 0, 0)) ((rows m).getD a (0, 0, 0))) = (P.su (25 + k)) TB a := fun {k} hk => by
    have := allL_good K.sup k hk
    rw [Bool.and_eq_true, Bool.not_eq_true'] at this
    refine ⟨this.1, fun a ha => ?_⟩
    have := allL_good this.2 a (by rw [rows_length]; exact ha)
    rw [Nat.zero_add] at this; exact eq_of_beq this
  have two : ∀ {v a b}, New 24 (oldRay e) v → a < 24 → b < 24 → a ≠ b → ⟪x v, x (oldRay e a)⟫_ℝ = 0 → ⟪x v, x (oldRay e b)⟫_ℝ = 0 → ∃ k < L.length, OnLine X (x v) (L.getD k (0, 0, 0)) := fun {v a b} hv ha hb ab ka kb => by
    have := allN_good (allN_good K.cross a ha) b hb
    rw [beq_false.2 ab, Bool.false_or, crossOK, force3_eq, Bool.and_eq_true, Bool.not_eq_true', fo_eq] at this
    have on := A.cross (rg ha) (rg hb) (hx.1 v) (indep hx.1 hx.2 fun q => ab (inj ha hb q)) ka kb this.1
    have t := this.2
    cases z : (P.ha a &. P.ha b =. 0) <;> rw [z] at t
    · rw [cond_false, fo_eq, Bool.and_eq_true, Bool.and_eq_true, blt_iff] at t
      obtain ⟨r, r0⟩ := on
      refine ⟨_, t.1.2, ?_⟩
      -- the same line
      have y : OnLine X (((L.getD (Nat.log2 (P.ha a &. P.ha b) -. 25) (0, 0, 0)).1 : ℝ) • X 0 + ((L.getD (Nat.log2 (P.ha a &. P.ha b) -. 25) (0, 0, 0)).2.1 : ℝ) • X 1 + ((L.getD (Nat.log2 (P.ha a &. P.ha b) -. 25) (0, 0, 0)).2.2 : ℝ) • X 2)
        (L.getD (Nat.log2 (P.ha a &. P.ha b) -. 25) (0, 0, 0)) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      obtain ⟨s, hs⟩ := same_line ⟨r, r0⟩ y (hx.1 v) t.2
      have s0 : s ≠ 0 := fun k => A.ne (pt t.1.2).1 (by rw [hs, k, zero_smul])
      exact ⟨s⁻¹, inv_ne_zero s0, by rw [hs, smul_smul, inv_mul_cancel₀ s0, one_smul]⟩
    · obtain ⟨n, hn⟩ := h.old hx on t
      exact (hv n n.2 (by rw [oldRay_fin, hn])).elim
  have kd : ∀ {v}, New 24 (oldRay e) v → (∃ k < L.length, OnLine X (x v) (L.getD k (0, 0, 0)) ∧ kindOf x e X L v = 25 + k) ∨
      (¬∃ k < L.length, OnLine X (x v) (L.getD k (0, 0, 0))) ∧ ((∃ a < 24, ⟪x v, x (oldRay e a)⟫_ℝ = 0 ∧ kindOf x e X L v = a) ∨ (¬∃ a < 24, ⟪x v, x (oldRay e a)⟫_ℝ = 0) ∧ kindOf x e X L v = 24) := fun {v} hv => by
    unfold kindOf
    split_ifs with h1 h2
    · exact Or.inl ⟨_, h1.choose_spec.1, h1.choose_spec.2, rfl⟩
    · exact Or.inr ⟨h1, Or.inl ⟨_, h2.choose_spec.1, h2.choose_spec.2, rfl⟩⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h2, rfl⟩⟩
  have big : ∀ {v}, New 24 (oldRay e) v → 24 < kindOf x e X L v → ∃ k < L.length, OnLine X (x v) (L.getD k (0, 0, 0)) ∧ kindOf x e X L v = 25 + k := fun {v} hv l => by
    rcases kd hv with q | ⟨-, ⟨a, ha, -, q⟩ | ⟨-, q⟩⟩; exacts [q, by omega, by omega]
  have sup : ∀ {v a}, New 24 (oldRay e) v → a < 24 → (⟪x v, x (oldRay e a)⟫_ℝ = 0 ↔ (P.su (kindOf x e X L v)) TB a = true) := fun {v a} hv ha => by
    rcases kd hv with ⟨k, hk, on, q⟩ | ⟨no, ⟨b, hb, kb, q⟩ | ⟨none, q⟩⟩
    · rw [q, ← (pt hk).2 a ha, isZ_iff, A.perp on (rg ha)]
    · rw [q, beq_iff.1 (allN_good K.one b hb), tb_pow, decide_eq_true_iff]
      refine ⟨fun ka => ?_, fun e => e ▸ kb⟩
      by_contra ne; exact no (two hv hb ha ne kb ka)
    · rw [q, K.zero, tb_zero]; exact ⟨fun ka => (none ⟨a, ha, ka⟩).elim, fun e => by cases e⟩
  refine ⟨sym, irr, sq, inj, ?_, ?_, sup, ?_, ?_, ?_⟩
  · intro i j hi hj
    have := ray_edge hx ex ⟨i, hi⟩ ⟨j, hj⟩
    rw [K.old] at this
    rw [fin hi, fin hj]; exact this
  · intro v hv
    rcases kd hv with ⟨k, hk, -, q⟩ | ⟨-, ⟨a, ha, -, q⟩ | ⟨-, q⟩⟩ <;> omega
  · intro v w hv hw l q
    obtain ⟨k, hk, on, k'⟩ := big hv l
    obtain ⟨k2, hk2, on2, k2'⟩ := big hw (q ▸ l)
    have : k = k2 := by omega
    subst this
    by_contra ne
    obtain ⟨r, hr⟩ := same_line on on2 (hx.1 v) (by
      simp only [zeroT, cross3, Bool.and_eq_true, isZ_iff]
      exact ⟨⟨show _ - _ = (0 : ℤ) from sub_eq_zero.2 (mul_comm _ _), show _ - _ = (0 : ℤ) from sub_eq_zero.2 (mul_comm _ _)⟩, show _ - _ = (0 : ℤ) from sub_eq_zero.2 (mul_comm _ _)⟩)
    exact hx.2 v w ne r hr
  · intro v w hv hw l l'
    obtain ⟨k, hk, on, k'⟩ := big hv l
    obtain ⟨k2, hk2, on2, k2'⟩ := big hw l'
    have := eq_of_beq (allL_good (allL_good K.known k hk) k2 hk2)
    rw [k', k2', ← this, isZ_iff, A.perp on on2]
  · intro v w q hv hw l l' H k1 k2
    obtain ⟨k, hk, on, k'⟩ := big hv l
    -- `q` is a known line
    have o := allN_good K.only k hk
    rw [Bool.and_eq_true, add_eq, Nat.add_comm k 25, ← k'] at o
    have q1 : 25 ≤ q := by
      by_contra n
      have z : (Nat.mod (r256 eD (kindOf x e X L v)) (Nat.pow 2 25)) TB q = true := by
        rw [tb_eq] at k1 ⊢; show Nat.testBit (_ % 2 ^ 25) q = true
        rw [Nat.testBit_mod_two_pow, k1]; simp; omega
      rw [beq_iff.1 o.1, tb_zero] at z; cases z
    have q2 : q < L.length + 25 := by
      by_contra n
      have z : (Nat.shiftRight (r256 eD (kindOf x e X L v)) (L.length + 25)) TB (q - (L.length + 25)) = true := by
        rw [tb_eq] at k1 ⊢; show Nat.testBit (_ >>> _) _ = true
        rw [Nat.testBit_shiftRight, show L.length + 25 + (q - (L.length + 25)) = q by omega]; exact k1
      have o2 := beq_iff.1 o.2; rw [add_eq] at o2
      rw [o2, tb_zero] at z; cases z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le q1
    have hj : j < L.length := by omega
    -- the old neighbour of `w`
    rcases kd hw with ⟨j', -, -, q'⟩ | ⟨no, ⟨a, ha, ka, qa⟩ | ⟨-, q'⟩⟩
    · omega
    · rw [qa] at k2
      have su : (P.su (25 + j)) TB a = true := by
        have := allN_good T.sup (25 + j) (by omega)
        simp only [supOK, fo_eq, Bool.and_eq_true] at this
        have := allN_good this.2 a ha
        rw [k2] at this; simpa using this
      have y : OnLine X (((L.getD j (0, 0, 0)).1 : ℝ) • X 0 + ((L.getD j (0, 0, 0)).2.1 : ℝ) • X 1 + ((L.getD j (0, 0, 0)).2.2 : ℝ) • X 2) (L.getD j (0, 0, 0)) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      have y1 := (A.perp y on).2 (by
        have := eq_of_beq (allL_good (allL_good K.known k hk) j hj)
        rw [← k', k1] at this
        have := (isZ_iff _).1 this
        rw [← dot_comm]; exact this)
      have y2 := (A.perp y (rg ha)).2 ((isZ_iff _).1 (((pt hj).2 a ha).trans su))
      obtain ⟨r, hr⟩ := ThirtyContacts.parallel (indep hx.1 hx.2 fun q => hv a ha q.symm) (A.ne (pt hj).1) (sym H) ka y1 y2
      exact no ⟨j, hj, r, fun z => hx.1 w (by rw [hr, z, zero_smul]), hr⟩
    · omega
end

end CaseTrees
