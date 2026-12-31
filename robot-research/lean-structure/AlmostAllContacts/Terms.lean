import AlmostAllContacts.Check
import AlmostAllContacts.Family

/-!
# The equations of a table hold

`Ext n t sl`: the partial table `t` agrees with the slots `sl`.  `eqT_sem`: the terms of an equation that `eqT` lists are not 0 and have
the sum 0.
-/

namespace AlmostAllContacts
open SevenFrames (bs st ry rot enc)

lemma brec {α : Type} (x y : α) (b : Bool) : (@Bool.rec (fun _ => α) y x b) = if b = true then x else y := by cases b <;> rfl
lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := Nat.beq_eq ▸ Iff.rfl
lemma band {a b : Bool} : (@Bool.rec (fun _ => Bool) false b a) = true ↔ a = true ∧ b = true := by cases a <;> simp
lemma bor {a b : Bool} : (@Bool.rec (fun _ => Bool) b true a) = true ↔ a = true ∨ b = true := by cases a <;> simp
lemma bne' {a b : ℕ} : (@Bool.rec (fun _ => Bool) true false (Nat.beq a b)) = true ↔ a ≠ b := by
  rw [Ne, ← beq_iff]; cases Nat.beq a b <;> simp
lemma force_eq {α : Type} (w : ℕ) (f : ℕ → α) : force w f = f w := by cases w <;> rfl
lemma blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by unfold Nat.blt; rw [Nat.ble_eq]; exact Iff.rfl

/-- The partial table `t` agrees with the slots `sl`. -/
def Ext (n t : ℕ) (sl : ℕ → ℕ → ℕ) : Prop := ∀ i j, i < n → j < n → i ≠ j → dg t i j = 0 ∨ dg t i j = sl i j + 1

/-- The entry number `d`. -/
def gv (G : ℕ → ℕ → ℝ) (d : ℕ) : ℝ := G (d / 27) (d % 27)

/-- The value of a term. -/
noncomputable def tv (G : ℕ → ℕ → ℝ) (τ : Tm) : ℝ := (if τ.1 = true then -1 else 1) * (τ.2.map (gv G)).prod
def Good (G : ℕ → ℕ → ℝ) (τ : Tm) : Prop := ∀ d ∈ τ.2, gv G d ≠ 0 ∧ d < 729

/-- `o` lists terms that are not 0, with the sum `r`. -/
def Sem (G : ℕ → ℕ → ℝ) (r : ℝ) (o : Option (List Tm)) : Prop := ∀ l, o = some l → (l.map (tv G)).sum = r ∧ ∀ τ ∈ l, Good G τ

variable {n t : ℕ} {G : ℕ → ℕ → ℝ} {sl : ℕ → ℕ → ℕ}

lemma ry_lt9 (hn : n ≤ 9) {i a : ℕ} (hi : i < n) (ha : a < 3) : ry i a < 27 := by
  show 3 * i + a < 27; omega
lemma bs_ry' {i a : ℕ} (ha : a < 3) : bs (ry i a) = i := by show (3 * i + a) / 3 = i; omega
lemma st_ry' {i a : ℕ} (ha : a < 3) : st (ry i a) = a := by show (3 * i + a) % 3 = a; omega
lemma ry_lt' {i a : ℕ} (hi : i < n) (ha : a < 3) : ry i a < 3 * n := by show 3 * i + a < 3 * n; omega
lemma nx_lt (a : ℕ) : nx a < 3 := Nat.mod_lt _ (by norm_num)
lemma rot_ry {i a : ℕ} (ha : a < 3) : rot (ry i a) = ry i (nx a) := by
  show ry (bs (ry i a)) (Nat.mod (Nat.succ (st (ry i a))) 3) = _
  rw [bs_ry' ha, st_ry' ha]; rfl

lemma gv_idn (W : World n G sl) {x y : ℕ} (hx : x < 27) (hy : y < 27) : gv G (idn x y) = G x y ∧ idn x y < 729 := by
  unfold idn gv
  rw [brec]
  split
  · show G ((27 * x + y) / 27) ((27 * x + y) % 27) = G x y ∧ 27 * x + y < 729
    rw [show (27 * x + y) / 27 = x by omega, show (27 * x + y) % 27 = y by omega]; exact ⟨rfl, by omega⟩
  · show G ((27 * y + x) / 27) ((27 * y + x) % 27) = G x y ∧ 27 * y + x < 729
    rw [show (27 * y + x) / 27 = y by omega, show (27 * y + x) % 27 = x by omega]; exact ⟨W.symm _ _, by omega⟩

/-- `en` says the truth. -/
lemma en_spec (W : World n G sl) (hE : Ext n t sl) {i k a b : ℕ} (hi : i < n) (hk : k < n) (hik : i ≠ k) (ha : a < 3) (hb : b < 3)
    {α : Type} (A B C : α) :
    (en (dg t i k) (dg t k i) a b A B C = A ∧ G (ry i a) (ry k b) = 0) ∨
      (en (dg t i k) (dg t k i) a b A B C = B ∧ G (ry i a) (ry k b) ≠ 0) ∨ en (dg t i k) (dg t k i) a b A B C = C := by
  have h1 := hE i k hi hk hik
  have h2 := hE k i hk hi hik.symm
  have h3 := W.zero i k a b hi hk hik ha hb
  unfold en
  simp only [brec, beq_iff]
  generalize dg t i k = p at *
  generalize dg t k i = q at *
  have s1 : Nat.succ a = a + 1 := rfl
  have s2 : Nat.succ b = b + 1 := rfl
  rw [s1, s2]
  have nz : ¬(sl i k = a ∧ sl k i = b) → G (ry i a) (ry k b) ≠ 0 := fun h e => h (h3.1 e)
  split_ifs with c1 c2 c3 c4 c5 c6 c7
  · exact Or.inr (Or.inl ⟨rfl, nz (by omega)⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl ⟨rfl, nz (by omega)⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨rfl, h3.2 (by omega)⟩
  · exact Or.inr (Or.inl ⟨rfl, nz (by omega)⟩)
  · exact Or.inr (Or.inl ⟨rfl, nz (by omega)⟩)

lemma Sem.none {r : ℝ} : Sem G r none := fun l h => by simp at h

lemma Sem.cn {r : ℝ} {o : Option (List Tm)} (h : Sem G r o) {s : Bool} {l : List ℕ} (hg : Good G (s, l)) :
    Sem G (tv G (s, l) + r) (cn s l o) := by
  intro L hL
  cases o with
  | none => simp [AlmostAllContacts.cn] at hL
  | some M =>
    simp only [AlmostAllContacts.cn, Option.some.injEq] at hL
    subst hL
    obtain ⟨h1, h2⟩ := h M rfl
    refine ⟨by simp [h1], fun τ hτ => ?_⟩
    rcases List.mem_cons.1 hτ with rfl | hτ
    · exact hg
    · exact h2 τ hτ

lemma Sem.cast {r s : ℝ} {o : Option (List Tm)} (h : Sem G r o) (e : r = s) : Sem G s o := e ▸ h

/-- Two entries in front. -/
lemma two_sem {x y z w : ℕ} (W : World n G sl) (hx : x < 27) (hy : y < 27) (hz : z < 27) (hw : w < 27)
    {r : ℝ} {o : Option (List Tm)} (h : Sem G r o) (s : Bool) {f : Option (List Tm) → Option (List Tm) → Option (List Tm) → Option (List Tm)}
    {g : Option (List Tm) → Option (List Tm) → Option (List Tm) → Option (List Tm)}
    (hf : ∀ A B C, (f A B C = A ∧ G x y = 0) ∨ (f A B C = B ∧ G x y ≠ 0) ∨ f A B C = C)
    (hg : ∀ A B C, (g A B C = A ∧ G z w = 0) ∨ (g A B C = B ∧ G z w ≠ 0) ∨ g A B C = C) :
    Sem G ((if s = true then -1 else 1) * (G x y * G z w) + r) (f o (g o (cn s [idn x y, idn z w] o) none) (g o none none)) := by
  have e1 := gv_idn W hx hy
  have e2 := gv_idn W hz hw
  rcases hf o (g o (cn s [idn x y, idn z w] o) none) (g o none none) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;> rw [h1]
  · exact h.cast (by rw [h2]; ring)
  · rcases hg o (cn s [idn x y, idn z w] o) none with ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3 <;> rw [h3]
    · exact h.cast (by rw [h4]; ring)
    · refine (h.cn ?_).cast ?_
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨by rw [e1.1]; exact h2, e1.2⟩
        · exact ⟨by rw [e2.1]; exact h4, e2.2⟩
      · simp [tv, e1.1, e2.1]
    · exact Sem.none
  · rcases hg o none none with ⟨h3, h4⟩ | ⟨h3, -⟩ | h3 <;> rw [h3]
    · exact h.cast (by rw [h4]; ring)
    · exact Sem.none
    · exact Sem.none

/-- The last term `- G x y`. -/
lemma one_sem {i a k b : ℕ} (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (hi : i < n) (hk : k < n) (hik : i ≠ k) (ha : a < 3) (hb : b < 3) :
    Sem G (-G (ry i a) (ry k b))
      (en (dg t i k) (dg t k i) a b (some []) (some [(true, [idn (ry i a) (ry k b)])]) none) := by
  have e1 := gv_idn W (ry_lt9 hn hi ha) (ry_lt9 hn hk hb)
  rcases en_spec W hE hi hk hik ha hb (some []) (some [(true, [idn (ry i a) (ry k b)])]) none with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;> rw [h1]
  · intro l hl; simp only [Option.some.injEq] at hl; subst hl; simp [h2]
  · intro l hl
    simp only [Option.some.injEq] at hl; subst hl
    refine ⟨by simp [tv, e1.1], ?_⟩
    intro τ hτ d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    subst hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact ⟨by rw [e1.1]; exact h2, e1.2⟩
  · exact Sem.none

/-- **The equations hold.** -/
theorem eqT_sem (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) {i a k b j : ℕ} (ha : a < 3) (hb : b < 3) :
    Sem G 0 (eqT n t i a k b j) := by
  unfold eqT
  rw [brec]
  split_ifs with h0
  swap; · exact Sem.none
  rw [band, blt_iff, blt_iff] at h0
  obtain ⟨hi, hk⟩ := h0
  have hx := ry_lt9 hn hi ha
  have hy := ry_lt9 hn hk hb
  rw [brec]
  split_ifs with hj
  · rw [brec]
    split_ifs with hik
    · exact Sem.none
    rw [beq_iff] at hik
    simp only [force_eq]
    have a1 := nx_lt a; have a2 := nx_lt (nx a); have b1 := nx_lt b; have b2 := nx_lt (nx b)
    have hc := W.cof (ry i a) (ry k b) (ry_lt' hi ha) (ry_lt' hk hb) (by rw [bs_ry' ha, bs_ry' hb]; exact hik)
    rw [rot_ry ha, rot_ry hb, rot_ry a1, rot_ry b1] at hc
    refine Sem.cast (two_sem W (ry_lt9 hn hi a1) (ry_lt9 hn hk b1) (ry_lt9 hn hi a2) (ry_lt9 hn hk b2)
      (two_sem W (ry_lt9 hn hi a1) (ry_lt9 hn hk b2) (ry_lt9 hn hi a2) (ry_lt9 hn hk b1)
        (one_sem hn W hE hi hk hik ha hb) true (en_spec W hE hi hk hik a1 b2) (en_spec W hE hi hk hik a2 b1)) false
        (en_spec W hE hi hk hik a1 b1) (en_spec W hE hi hk hik a2 b2)) ?_
    rw [hc]; simp only [ite_true, ite_false, Bool.false_eq_true]; ring
  · rw [brec]
    split_ifs with h1
    swap; · exact Sem.none
    rw [band, band, blt_iff, bne', bne'] at h1
    obtain ⟨hjn, hji, hjk⟩ := h1
    simp only [force_eq]
    have hp := W.par (ry i a) (ry k b) j (ry_lt' hi ha) (ry_lt' hk hb) hjn
    have key : ∀ {r : ℝ} {o : Option (List Tm)}, Sem G r o → ∀ c, c < 3 →
        Sem G (G (ry i a) (ry j c) * G (ry j c) (ry k b) + r) (thr i a k b j c (dg t i j) (dg t j i) (dg t j k) (dg t k j) o) := by
      intro r o h c hc
      refine Sem.cast (two_sem W hx (ry_lt9 hn hjn hc) (ry_lt9 hn hjn hc) hy h false (en_spec W hE hi hjn hji.symm ha hc)
        (en_spec W hE hjn hk hjk hc hb)) ?_
      simp
    have h3 : Sem G (-G (ry i a) (ry k b)) (@Bool.rec (fun _ => Option (List Tm))
        (en (dg t i k) (dg t k i) a b (some []) (some [(true, [idn (ry i a) (ry k b)])]) none)
        (@Bool.rec (fun _ => Option (List Tm)) (some []) none (Nat.beq a b)) (Nat.beq i k)) := by
      rw [brec]
      split_ifs with hik
      · rw [beq_iff] at hik
        rw [brec]
        split_ifs with hab
        · exact Sem.none
        · rw [beq_iff] at hab
          subst hik
          have := W.one i a b hi ha hb
          rw [ite_eq_right hab] at this
          intro l hl; simp only [Option.some.injEq] at hl; subst hl; simp [this]
      · rw [beq_iff] at hik
        exact one_sem hn W hE hi hk hik ha hb
    refine Sem.cast (key (key (key h3 2 (by norm_num)) 1 (by norm_num)) 0 (by norm_num)) ?_
    linarith

theorem eqE_sem (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (e : ℕ) : Sem G 0 (eqE n t e) := by
  unfold eqE
  simp only [force_eq]
  exact eqT_sem hn W hE (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

end AlmostAllContacts
