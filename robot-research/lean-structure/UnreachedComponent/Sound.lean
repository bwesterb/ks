import UnreachedComponent.Rules

/-! # The checker is right -/

namespace UnreachedComponent

variable {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V} {c : Cfg} {φ : ℕ → V}

/-- `φ` names the members of `O` by the labels of the configuration. -/
structure Lab (c : Cfg) (O A : Set V) (μ : V → V) (φ : ℕ → V) : Prop where
  mem : ∀ i < c.m, φ i ∈ O
  inj : ∀ i < c.m, ∀ j < c.m, φ i = φ j → i = j
  surj : ∀ v ∈ O, ∃ i < c.m, φ i = v
  axis : ∀ i < c.m, φ i ∈ A ↔ i < 3
  pt : ∀ i < c.m, c.pt i < c.m ∧ μ (φ i) = φ (c.pt i)

/-- The word `w` fails. -/
def Fail (G : SimpleGraph V) (O A : Set V) (μ : V → V) (c : Cfg) (φ : ℕ → V) (w : ℕ) : Prop :=
  if w < 65536 then Unsuccessful G O A μ (φ '' {i | i < c.m ∧ Nat.testBit w i = true}) else Shut G O μ (φ (w / 65536 - 1))

-- otherwise `axc a < 65536` is evaluated in unary
attribute [irreducible] Fail

/-- What the checker uses about the graph. -/
structure Hyp (c : Cfg) (G : SimpleGraph V) (O A : Set V) (μ : V → V) : Prop where
  outer : Outer G O A μ
  ax : ∀ φ, Lab c O A μ φ → ∀ a ∈ c.ax, Fail G O A μ c φ (axc a)
  com : ∀ φ, Lab c O A μ φ → ∀ v ∈ c.com, ∃ B < 7, (v < 3 → Nat.testBit B v = true) ∧ Fail G O A μ c φ (wcode c v B)
  ex : c.ex = true → ∀ φ, Lab c O A μ φ → ∃ a < 3, Fail G O A μ c φ (axc a)
  alt : c.alt = true → ∀ φ, Lab c O A μ φ → ∀ v w, 3 ≤ v → v < c.m → 3 ≤ w → w < c.m → v ≠ w → c.pt v ≠ w →
    (G.Adj (φ v) (φ w) ∨ ∃ k < c.m, G.Adj (φ v) (φ k) ∧ G.Adj (φ w) (φ k)) →
    ∃ u, (u = v ∨ u = w) ∧ ∃ B < 7, Fail G O A μ c φ (wcode c u B)

/-- All edges in `M` are there. -/
def Holds (c : Cfg) (G : SimpleGraph V) (φ : ℕ → V) (M : ℕ) : Prop := ∀ i j, j < 16 → has M i j = true → i < c.m ∧ j < c.m ∧ G.Adj (φ i) (φ j)

structure Sat (c : Cfg) (G : SimpleGraph V) (O A : Set V) (μ : V → V) (φ : ℕ → V) (n : Node) : Prop where
  edge : ∀ e ∈ eds n, e / 16 < c.m ∧ e % 16 < c.m ∧ G.Adj (φ (e / 16)) (φ (e % 16))
  word : ∀ w ∈ wsl n, Fail G O A μ c φ w

/-- One of the graphs of the list occurs. -/
def Found (c : Cfg) (G : SimpleGraph V) (O A : Set V) (μ : V → V) : Prop :=
  ∃ φ, Lab c O A μ φ ∧ ∃ p ∈ c.pat, ∀ e ∈ p, e / 16 < c.m ∧ e % 16 < c.m ∧ G.Adj (φ (e / 16)) (φ (e % 16))

theorem has_ins {M i j a b : ℕ} (hi : i < 16) (hj : j < 16) (hb : b < 16) : has (ins M i j) a b = true ↔ has M a b = true ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  unfold has ins
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ ?_) <;> omega

section
variable (h16 : c.m < 17)
include h16

theorem Holds.ins {M i j : ℕ} (h : Holds c G φ M) (hi : i < c.m) (hj : j < c.m) (a : G.Adj (φ i) (φ j)) : Holds c G φ (ins M i j) := by
  intro x y hy hh
  rcases (has_ins (by omega) (by omega) hy).1 hh with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h _ _ hy h', ⟨hi, hj, a⟩, ⟨hj, hi, a.symm⟩]

theorem holds_mask {n : Node} (h0 : Holds c G φ c.bm) (hs : ∀ e ∈ eds n, e / 16 < c.m ∧ e % 16 < c.m ∧ G.Adj (φ (e / 16)) (φ (e % 16))) : Holds c G φ (mask c n) := by
  unfold mask
  generalize eds n = l at hs
  generalize c.bm = M at h0
  induction l generalizing M with
  | nil => exact h0
  | cons e l ih =>
    obtain ⟨h1, h2, h3⟩ := hs e (by simp)
    exact ih (fun e he => hs e (by simp [he])) _ (h0.ins h16 h1 h2 h3)

end

theorem beqF {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by rw [← Bool.not_eq_true, Nat.beq_eq]

theorem mem_labels {i : ℕ} : i ∈ labels c ↔ i < c.m := List.mem_range

theorem perm_lab {p : ℕ} (hp : permOK c p = true) (L : Lab c O A μ φ) : Lab c O A μ (fun i => φ (nib p i)) := by
  unfold permOK at hp
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, mem_labels, Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  have lt : ∀ i < c.m, nib p i < c.m := fun i hi => (h1 i hi).1
  have inj : ∀ i < c.m, ∀ j < c.m, nib p i = nib p j → i = j := by
    let f : Fin c.m → Fin c.m := fun i => ⟨nib p i, lt i i.2⟩
    have hf : Function.Surjective f := fun ⟨i, hi⟩ => by
      obtain ⟨j, hj, e⟩ := h2 i hi
      exact ⟨⟨j, hj⟩, Fin.ext e⟩
    intro i hi j hj e
    have := (Finite.injective_iff_surjective.2 hf) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (Fin.ext e)
    exact congrArg Fin.val this
  refine ⟨fun i hi => L.mem _ (lt i hi), fun i hi j hj e => inj i hi j hj (L.inj _ (lt i hi) _ (lt j hj) e), fun v hv => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := L.surj v hv
    obtain ⟨j, hj, e⟩ := h2 i hi
    exact ⟨j, hj, congrArg φ e⟩
  · refine (L.axis _ (lt i hi)).trans ?_
    have := (h1 i hi).2.1
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq] at this
    exact this.symm
  · have h3 := (L.pt _ (lt i hi)).2
    have h4 := (h1 i hi).2.2
    exact ⟨(L.pt i hi).1, h3.trans (congrArg φ h4.symm)⟩

theorem img_fail {p w w' : ℕ} (hp : permOK c p = true) (hi : imgOK c p w w' = true) (L : Lab c O A μ φ) (h : Fail G O A μ c φ w') :
    Fail G O A μ c (fun i => φ (nib p i)) w := by
  have hL := perm_lab hp L
  unfold permOK at hp
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, mem_labels, Nat.blt_eq, Nat.beq_eq] at hp
  unfold imgOK at hi
  unfold Fail at h ⊢
  by_cases hw : w < 65536
  · have hb : Nat.blt w 65536 = true := Nat.blt_eq.mpr hw
    rw [hb] at hi
    simp only [Bool.cond_true, Bool.and_eq_true, List.all_eq_true, mem_labels, Nat.blt_eq, beq_iff_eq] at hi
    rw [ite_eq_left hi.1] at h
    rw [ite_eq_left hw]
    convert h using 1
    ext v
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨nib p i, ⟨(hp.1 i h1).1, hi.2 i h1 ▸ h2⟩, rfl⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      obtain ⟨j, hj, e⟩ := hp.2 i h1
      exact ⟨j, ⟨hj, by rw [hi.2 j hj, e]; exact h2⟩, congrArg φ e⟩
  · have hb : Nat.blt w 65536 = false := by rw [Bool.eq_false_iff]; exact fun h => hw (Nat.blt_eq.mp h)
    rw [hb] at hi
    simp only [Bool.cond_false, Nat.beq_eq, axc] at hi
    rw [ite_eq_right hw]
    rw [ite_eq_right (by omega)] at h
    convert h using 2
    omega

section Main
variable (h16 : c.m < 17) (H : Hyp c G O A μ) {t : Table} {own : ℕ} (ih : ∀ j < own, ∀ φ, Lab c O A μ φ → Sat c G O A μ φ (t.get j) → Found c G O A μ)
  (L : Lab c O A μ φ)

include ih L in
theorem ref_sound {M : ℕ} (hM : Holds c G φ M) {W : List ℕ} (hW : ∀ w ∈ W, Fail G O A μ c φ w) {e : ℕ} (h : refOK c t own M W e = true) : Found c G O A μ := by
  unfold refOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ih _ h1 _ (perm_lab h2 L) ⟨fun e he => ?_, fun w hw => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := h3 e he
    exact ⟨e1, e2, (hM _ _ (Nat.mod_lt _ (by norm_num)) e3).2.2⟩
  · obtain ⟨w', hw', k⟩ := h4 w hw
    exact img_fail h2 k L (hW w' hw')

include H L in
/-- A closed pair is not joined. -/
theorem far {M i j x y : ℕ} (hM : Holds c G φ M) (hi : i < c.m) (hj : j < c.m) (h16 : x < 16 ∧ y < 16) (h1 : has M i x = true) (h2 : has M j y = true)
    (h : (x = y ∧ (3 ≤ i ∨ 3 ≤ j)) ∨ (has M x y = true ∧ i ≠ y ∧ j ≠ x)) : ¬G.Adj (φ i) (φ j) := by
  intro a
  obtain ⟨-, hx, a1⟩ := hM _ _ h16.1 h1
  obtain ⟨-, hy, a2⟩ := hM _ _ h16.2 h2
  have o := H.outer
  rcases h with ⟨rfl, h⟩ | ⟨h3, n1, n2⟩
  · rcases h with h | h
    · have := (L.axis _ hi).1 (o.tri _ (L.mem _ hi) _ (L.mem _ hj) _ (L.mem _ hx) a a1 a2); omega
    · have := (L.axis _ hj).1 (o.tri _ (L.mem _ hj) _ (L.mem _ hi) _ (L.mem _ hx) a.symm a2 a1); omega
  · obtain ⟨-, -, a3⟩ := hM _ _ h16.2 h3
    exact o.square _ (L.mem _ hi) _ (L.mem _ hx) _ (L.mem _ hy) _ (L.mem _ hj) (fun e => n1 (L.inj _ hi _ hy e)) (fun e => n2 (L.inj _ hx _ hj e).symm) a1 a3 a2.symm a.symm

include h16 H L in
theorem apart_sound {M i j : ℕ} (hM : Holds c G φ M) (hi : i < c.m) (hj : j < c.m) (h : apart c M i j = true) : ¬G.Adj (φ i) (φ j) := by
  unfold apart at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, mem_labels, Nat.ble_eq, Bool.not_eq_true', beqF] at h
  rcases h with ⟨h, x, hx, h1, h2⟩ | ⟨x, hx, h1, n, y, hy, h2, h3, n1, -⟩
  · exact far H L hM hi hj ⟨by omega, by omega⟩ h1 h2 (Or.inl ⟨rfl, h⟩)
  · exact far H L hM hi hj ⟨by omega, by omega⟩ h1 h3 (Or.inr ⟨h2, n1, n⟩)

include h16 H ih L in
theorem kid_sound {M : ℕ} (hM : Holds c G φ M) {W : List ℕ} (hW : ∀ w ∈ W, Fail G O A μ c φ w) {i j e : ℕ} (hi : i < c.m) (hj : j < c.m)
    (h : kid c t own M W i j e = true) (a : G.Adj (φ i) (φ j)) : Found c G O A μ := by
  unfold kid at h
  by_cases h3 : Nat.beq (e % 4) 3 = true
  · rw [h3, Bool.cond_true] at h
    unfold wit at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h⟩ := h
    refine absurd a (far H L hM hi hj ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩ h1 h2 ?_)
    by_cases hxy : Nat.beq ((e >>> 2) % 16) ((e >>> 6) % 16) = true
    · rw [hxy, Bool.cond_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
      exact Or.inl ⟨Nat.beq_eq.mp hxy, h⟩
    · rw [Bool.not_eq_true] at hxy
      rw [hxy, Bool.cond_false] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beqF] at h
      exact Or.inr h
  · rw [Bool.not_eq_true] at h3
    rw [h3, Bool.cond_false, Bool.and_eq_true] at h
    exact ref_sound ih L (hM.ins h16 hi hj a) hW h.2

theorem mem_prs {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : (a, b) ∈ prs l ∨ (b, a) ∈ prs l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [prs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    · exact absurd (e.trans e'.symm) hab
    · exact Or.inl (Or.inl ⟨b, hb', e.symm, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha', e'.symm, rfl⟩)
    · exact (ih ha' hb').imp Or.inr Or.inr

theorem prs_sub {l : List ℕ} {p : ℕ × ℕ} (h : p ∈ prs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [prs] at h
  | cons x l ih =>
    simp only [prs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact ⟨by simp, by simp [hb]⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem mem_members {T i : ℕ} : i ∈ members c T ↔ i < c.m ∧ Nat.testBit T i = true := by
  unfold members; rw [List.mem_filter, mem_labels]

/-- A test set with no joined pair refutes the word. -/
theorem tok_joined (H : Hyp c G O A μ) (L : Lab c O A μ φ) {w T : ℕ} (h : tok c w T = true) (hf : Fail G O A μ c φ w) (h3 : 2 < c.m) :
    ∃ p ∈ prs (members c T), G.Adj (φ p.1) (φ p.2) := by
  by_contra hno
  push Not at hno
  have ind : ∀ v ∈ φ '' {i | i < c.m ∧ Nat.testBit T i = true}, ∀ w ∈ φ '' {i | i < c.m ∧ Nat.testBit T i = true}, ¬G.Adj v w := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ a
    rcases mem_prs (mem_members.2 hi) (mem_members.2 hj) (fun e => a.ne (congrArg φ e)) with h | h
    · exact hno _ h a
    · exact hno _ h a.symm
  have sub : φ '' {i | i < c.m ∧ Nat.testBit T i = true} ⊆ O := by rintro _ ⟨i, hi, rfl⟩; exact L.mem _ hi.1
  have bit : ∀ {S i : ℕ}, i < c.m → φ i ∉ φ '' {i | i < c.m ∧ Nat.testBit S i = true} → Nat.testBit S i = false := fun {S i} hi hn => by
    rw [← Bool.not_eq_true]; exact fun h => hn ⟨i, ⟨hi, h⟩, rfl⟩
  unfold tok at h
  unfold Fail at hf
  by_cases hw : w < 65536
  · have hb : Nat.blt w 65536 = true := Nat.blt_eq.mpr hw
    rw [hb] at h
    simp only [Bool.cond_true, Bool.and_eq_true, List.all_eq_true, mem_labels, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Nat.beq_eq] at h
    obtain ⟨h1, h2, h4⟩ := h
    rw [ite_eq_left hw] at hf
    obtain ⟨v, hv, n0, n1, n2, n3⟩ := hf _ sub ind (by
      rintro _ ⟨i, ⟨hi, ti⟩, rfl⟩ ⟨j, ⟨hj, tj⟩, e⟩
      obtain rfl := L.inj _ hj _ hi e
      rcases h1 j hj with h | h
      · rw [h] at ti; exact absurd ti (by simp)
      · rw [h] at tj; exact absurd tj (by simp)) (by
      rcases h2 with h | h | h
      · exact ⟨φ 0, (L.axis 0 (by omega)).2 (by omega), 0, ⟨by omega, h⟩, rfl⟩
      · exact ⟨φ 1, (L.axis 1 (by omega)).2 (by omega), 1, ⟨by omega, h⟩, rfl⟩
      · exact ⟨φ 2, (L.axis 2 (by omega)).2 (by omega), 2, ⟨by omega, h⟩, rfl⟩)
    obtain ⟨i, hi, rfl⟩ := L.surj v hv
    obtain ⟨p1, p2⟩ := L.pt i hi
    rw [p2] at n0 n3
    have b1 := bit hi n1; have b2 := bit hi n2; have b3 := bit p1 n3
    rcases h4 i hi with h | h | h | h
    · exact n0 (congrArg φ h)
    · rw [b1] at h; exact absurd h (by simp)
    · rw [b2] at h; exact absurd h (by simp)
    · rw [b3] at h; exact absurd h (by simp)
  · have hb : Nat.blt w 65536 = false := by rw [Bool.eq_false_iff]; exact fun h => hw (Nat.blt_eq.mp h)
    rw [hb] at h
    simp only [Bool.cond_false, Bool.and_eq_true, List.all_eq_true, mem_labels, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨h1, h2, h4⟩ := h
    rw [ite_eq_right hw] at hf
    obtain ⟨v, hv, n0, n2, n3⟩ := hf _ sub ind ⟨_, ⟨h2, h1⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := L.surj v hv
    obtain ⟨p1, p2⟩ := L.pt i hi
    rw [p2] at n0 n3
    have b2 := bit hi n2; have b3 := bit p1 n3
    rcases h4 i hi with h | h | h
    · exact n0 (congrArg φ h)
    · rw [b2] at h; exact absurd h (by simp)
    · rw [b3] at h; exact absurd h (by simp)

theorem kids_mem {M : ℕ} {W : List ℕ} {l : List (ℕ × ℕ)} {es : List ℕ} (h : kids c t own M W l es = true) {p : ℕ × ℕ} (hp : p ∈ l) :
    ∃ e, kid c t own M W p.1 p.2 e = true := by
  induction l generalizing es with
  | nil => simp at hp
  | cons q l ih =>
    cases es with
    | nil => simp [kids] at h
    | cons e es =>
      simp only [kids, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hp with rfl | hp
      exacts [⟨e, h.1⟩, ih h.2 hp]

include h16 H ih L in
theorem words_sound (h3 : 2 < c.m) {M : ℕ} (hM : Holds c G φ M) {W : List ℕ} (hW : ∀ w ∈ W, Fail G O A μ c φ w) {v : ℕ} {ch : List ℕ} (h : words c t own M W v ch = true)
    (hv : ∃ B < 7, (v < 3 → Nat.testBit B v = true) ∧ Fail G O A μ c φ (wcode c v B)) : Found c G O A μ := by
  obtain ⟨B, hB, h1, hf⟩ := hv
  unfold words at h
  rw [List.all_eq_true] at h
  have h := h B (List.mem_range.2 hB)
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h, h'⟩ | h
  · rw [h1 (Nat.blt_eq.mp h)] at h'; simp at h'
  unfold wkid at h
  by_cases h2 : Nat.beq (ch.getD B 0 % 4) 2 = true
  · rw [h2, Bool.cond_true, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨p, hp, a⟩ := tok_joined H L h.1 hf h3
    exact absurd a (apart_sound h16 H L hM (mem_members.1 (prs_sub hp).1).1 (mem_members.1 (prs_sub hp).2).1 (h.2 p hp))
  · rw [Bool.not_eq_true] at h2
    rw [h2, Bool.cond_false, Bool.and_eq_true] at h
    refine ref_sound ih L hM (fun w hw => ?_) h.2
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [hf, hW w hw]

include h16 H ih L in
theorem node_sound (h3 : 2 < c.m) (h0 : Holds c G φ c.bm) (hs : Sat c G O A μ φ (t.get own)) (h : okNode c t own = true) : Found c G O A μ := by
  have hM := holds_mask h16 h0 hs.edge
  have hW : ∀ w ∈ wsl (t.get own) ++ c.ax.map (fun a => axc a), Fail G O A μ c φ w := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact hs.word w hw
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 hw; have k := H.ax φ L a ha
      rw [e] at k
      exact k
  unfold okNode at h
  simp only at h
  generalize wsl (t.get own) ++ c.ax.map (fun a => axc a) = W at h hW
  generalize mask c (t.get own) = M at h hM
  by_cases k0 : Nat.beq (t.get own).k 0 = true
  · rw [k0, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨w, hw, e⟩, h1, h2⟩ := h
    obtain rfl := Nat.beq_eq.mp e
    obtain ⟨p, hp, a⟩ := tok_joined H L h1 (hW _ hw) h3
    obtain ⟨e, he⟩ := kids_mem h2 hp
    exact kid_sound h16 H ih L hM hW (mem_members.1 (prs_sub hp).1).1 (mem_members.1 (prs_sub hp).2).1 he a
  rw [Bool.not_eq_true] at k0; rw [k0, Bool.cond_false] at h
  by_cases k1 : Nat.beq (t.get own).k 1 = true
  · rw [k1, Bool.cond_true, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨v, hv, e⟩, h1⟩ := h
    obtain rfl := Nat.beq_eq.mp e
    exact words_sound h16 H ih L h3 hM hW h1 (H.com φ L _ hv)
  rw [Bool.not_eq_true] at k1; rw [k1, Bool.cond_false] at h
  by_cases k2 : Nat.beq (t.get own).k 2 = true
  · rw [k2, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', beqF] at h
    obtain ⟨ha, ⟨v1, v2⟩, ⟨w1, w2⟩, ⟨n1, n2⟩, hj, c1, c2⟩ := h
    obtain ⟨u, hu, B, hB, hf⟩ := H.alt ha φ L _ _ v1 v2 w1 w2 n1 n2 (by
      rcases hj with h | ⟨h, h'⟩
      · exact Or.inl (hM _ _ (by omega) h).2.2
      · have hk : (t.get own).b / 16 % 16 < 16 := Nat.mod_lt _ (by norm_num)
        exact Or.inr ⟨_, (hM _ _ hk h).2.1, (hM _ _ hk h).2.2, (hM _ _ hk h').2.2⟩)
    rcases hu with rfl | rfl
    · exact words_sound h16 H ih L h3 hM hW c1 ⟨B, hB, fun h => by omega, hf⟩
    · exact words_sound h16 H ih L h3 hM hW c2 ⟨B, hB, fun h => by omega, hf⟩
  rw [Bool.not_eq_true] at k2; rw [k2, Bool.cond_false] at h
  by_cases k3 : Nat.beq (t.get own).k 3 = true
  · rw [k3, Bool.cond_true, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨a, ha, hf⟩ := H.ex h.1 φ L
    refine ref_sound ih L hM (fun w hw => ?_) (h.2 a (List.mem_range.2 ha))
    rcases List.mem_cons.1 hw with e | hw
    · rw [e]
      exact hf
    · exact hW w hw
  rw [Bool.not_eq_true] at k3; rw [k3, Bool.cond_false] at h
  by_cases k4 : Nat.beq (t.get own).k 4 = true
  · rw [k4, Bool.cond_true, Bool.and_eq_true, List.all_eq_true] at h
    have ha := Nat.blt_eq.mp h.1
    obtain ⟨u, hu, n, a⟩ := H.outer.degree _ (L.mem _ ha) (φ (t.get own).b)
    obtain ⟨u, hu', rfl⟩ := L.surj u hu
    have h' := h.2 u (mem_labels.2 hu')
    rw [Bool.or_eq_true, Bool.or_eq_true] at h'
    rcases h' with h' | h' | h'
    · exact absurd (congrArg φ (Nat.beq_eq.mp h')) a.ne'
    · exact absurd (congrArg φ (Nat.beq_eq.mp h')) n
    · exact kid_sound h16 H ih L hM hW ha hu' h' a
  rw [Bool.not_eq_true] at k4; rw [k4, Bool.cond_false, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨-, p, hp, h⟩ := h
  rw [List.all_eq_true] at h
  exact ⟨φ, L, p, hp, fun e he => hM _ _ (Nat.mod_lt _ (by norm_num)) (h e he)⟩

end Main

/-- The permanent edges. -/
theorem okCfg_sound (h : okCfg c = true) (H : Hyp c G O A μ) (L : Lab c O A μ φ) : c.m < 17 ∧ 2 < c.m ∧ Holds c G φ c.bm := by
  unfold okCfg at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2, -, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun i j hj hh => ?_⟩
  unfold has at hh
  have hlt : 16 * i + j < 256 := by
    by_contra hge
    have : Nat.testBit (c.bm >>> 256) (16 * i + j - 256) = true := by
      rw [Nat.testBit_shiftRight]; convert hh using 2; omega
    rw [h4] at this; simp at this
  have e1 : (16 * i + j) / 16 = i := by omega
  have e2 : (16 * i + j) % 16 = j := by omega
  have k := h3 _ (List.mem_range.2 hlt)
  rw [e1, e2, hh] at k
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true', beqF] at k
  obtain ⟨hi, hj', ne, k⟩ := k
  refine ⟨hi, hj', ?_⟩
  have ne' : φ i ≠ φ j := fun e => ne (L.inj _ hi _ hj' e)
  rcases k with ⟨a, b⟩ | k
  · exact H.outer.base _ ((L.axis _ hi).2 a) _ ((L.axis _ hj').2 b) ne'
  · have p := (L.pt i hi).2
    rw [k] at p
    exact p ▸ H.outer.adj _ (L.mem _ hi) (p ▸ ne'.symm)

/-- **The search is right.** -/
theorem run {t : Table} {n : ℕ} (h0 : okCfg c = true) (h : ∀ i < n, okNode c t i = true) (hr : 0 < n) (hroot : eds (t.get (n - 1)) = [] ∧ wsl (t.get (n - 1)) = [])
    (H : Hyp c G O A μ) (L : Lab c O A μ φ) : Found c G O A μ := by
  have key : ∀ i < n, ∀ φ, Lab c O A μ φ → Sat c G O A μ φ (t.get i) → Found c G O A μ := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi φ L hs
      obtain ⟨h1, h2, h3⟩ := okCfg_sound h0 H L
      exact node_sound h1 H (fun j hj φ L hs => ih j hj (by omega) φ L hs) L h2 h3 hs (h i hi)
  exact key (n - 1) (by omega) φ L ⟨by simp [hroot.1], by simp [hroot.2]⟩

theorem okFrom_iff {t : Table} {i n : ℕ} (h : okFrom c t i n = true) : ∀ j, i ≤ j → j < i + n → okNode c t j = true := fun j h1 h2 => by
  unfold okFrom at h
  rw [List.all_eq_true] at h
  have := h (j - i) (List.mem_range.2 (by omega))
  rwa [Nat.add_sub_cancel' h1] at this

end UnreachedComponent
