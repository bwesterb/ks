import EightPattern.Strict
import EightPattern.Statement
import AlmostAllContacts.SevenList

/-!
# The trees are sound

`Bad8 z t`: no family of the class `X8` whose missing contacts are allowed by `hz z` agrees with the partial table `t`.  `chk_sound`: a tree
that passes `chk` proves `Bad8`.
-/

namespace EightPattern
open AlmostAllContacts
open SevenFrames (f3 f3_eq)

variable {t z : ℕ} {sl : ℕ → ℕ → ℕ}

def Bad8 (z t : ℕ) : Prop := Bad X8 8 (hz z) t

/-! ### The class `X8` does not depend on the order -/

lemma inv_of_inj {σ : ℕ → ℕ} (h1 : ∀ i, i < 8 → σ i < 8) (h2 : ∀ i j, i < 8 → j < 8 → σ i = σ j → i = j) {x : ℕ} (hx : x < 8) :
    ∃ i, i < 8 ∧ σ i = x := by
  have hi : Function.Injective fun i : Fin 8 => (⟨σ i, h1 i i.2⟩ : Fin 8) := fun i j h => Fin.ext (h2 i j i.2 j.2 (congrArg Fin.val h))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hi ⟨x, hx⟩
  exact ⟨i, i.2, congrArg Fin.val hi⟩

lemma ps_eq_three {π : Equiv.Perm (Fin 3)} {a : ℕ} (ha : a ≤ 3) : ps π a = 3 ↔ a = 3 := by
  constructor
  · intro h; have := ps_three h; omega
  · rintro rfl; rfl

lemma Three.rel (hR : Real' 8 sl) (h : Three sl) {σ : ℕ → ℕ} (τ : ℕ → Equiv.Perm (Fin 3)) (h1 : ∀ i, i < 8 → σ i < 8)
    (h2 : ∀ i j, i < 8 → j < 8 → σ i = σ j → i = j) : Three (rel σ τ sl) := by
  obtain ⟨a, b, c, d, e, f, ⟨ha, hb, hc, hd, he, hf⟩, hn, h⟩ := h
  obtain ⟨a', ha', rfl⟩ := inv_of_inj h1 h2 ha
  obtain ⟨b', hb', rfl⟩ := inv_of_inj h1 h2 hb
  obtain ⟨c', hc', rfl⟩ := inv_of_inj h1 h2 hc
  obtain ⟨d', hd', rfl⟩ := inv_of_inj h1 h2 hd
  obtain ⟨e', he', rfl⟩ := inv_of_inj h1 h2 he
  obtain ⟨f', hf', rfl⟩ := inv_of_inj h1 h2 hf
  refine ⟨a', b', c', d', e', f', ⟨ha', hb', hc', hd', he', hf'⟩, List.Nodup.of_map σ (by simpa using hn), fun i j hi hj hij => ?_⟩
  have h3 : σ i ≠ σ j := fun e => hij (h2 i j hi hj e)
  show ps (τ i) (sl (σ i) (σ j)) = 3 ↔ _
  rw [ps_eq_three (hR.le (h1 i hi) (h1 j hj) h3), h _ _ (h1 i hi) (h1 j hj) h3]
  have k : ∀ {x y : ℕ}, x < 8 → y < 8 → (σ x = σ y ↔ x = y) := fun hx hy => ⟨h2 _ _ hx hy, fun h => by rw [h]⟩
  simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, k hi ha', k hi hb', k hi hc', k hi hd', k hi he', k hi hf',
    k hj ha', k hj hb', k hj hc', k hj hd', k hj he', k hj hf']

theorem cls8 : Cls 8 X8 := by
  refine ⟨fun _ h => h.1, fun sl h σ τ h1 h2 => ⟨h.1.rel σ τ h1 h2, h.2.1.rel h.1 τ h1 h2, ?_⟩⟩
  rintro ⟨σ', τ', h3, h4, h5⟩
  refine h.2.2 ⟨fun i => σ (σ' i), fun i => τ (σ' i) * τ' i, fun i hi => h1 _ (h3 i hi), fun i j hi hj e => h4 i j hi hj (h2 _ _ (h3 i hi) (h3 j hj) e), ?_⟩
  intro i j hij
  rw [← h5 i j hij, AlmostAllContacts.rel_rel]

/-! ### The missing contacts -/

/-- Each base has at most one missing contact. -/
lemma Three.one (h : Three sl) {i j k : ℕ} (hi : i < 8) (hj : j < 8) (hk : k < 8) (hij : i ≠ j) (hik : i ≠ k) (h1 : sl i j = 3) (h2 : sl i k = 3) :
    j = k := by
  obtain ⟨a, b, c, d, e, f, -, hn, h⟩ := h
  have h1 := (h i j hi hj hij).1 h1
  have h2 := (h i k hi hk hik).1 h2
  simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  clear h
  rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases h2 with (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;> first
      | exact e2.symm
      | exact e1.symm
      | (exfalso; simp_all)

lemma hz_iff : ∀ z ∈ [0, 2, 3, 4], ∀ i : Fin 8, ∀ j : Fin 8, dg (hz z) i j = 4 ↔ InList [(0, 5), (1, 6)] i j ∨
    (InList [(2, 7), (3, 7), (4, 7)] i j ∧ (z = 0 ∨ InList [(z, 7)] i j)) := by decide +kernel

/-- One of the contacts `2, 7`; `3, 7`; `4, 7` is missing. -/
lemma Three.third (h : Three sl) (hM : Miss 8 (hz 0) sl) : sl 2 7 = 3 ∨ sl 3 7 = 3 ∨ sl 4 7 = 3 := by
  obtain ⟨a, b, c, d, e, f, ⟨ha, hb, hc, hd, he, hf⟩, hn, h⟩ := h
  by_contra hcon
  have key : ∀ x y, x < 8 → y < 8 → x ≠ y → InList [(a, b), (c, d), (e, f)] x y → x ∈ [0, 5, 1, 6] ∧ y ∈ [0, 5, 1, 6] := by
    intro x y hx hy hxy hl
    have h3 := (h x y hx hy hxy).2 hl
    have h4 := (hz_iff 0 (by simp) ⟨x, hx⟩ ⟨y, hy⟩).1 (hM x y hx hy hxy h3)
    have h3' := (h y x hy hx hxy.symm).2 (by unfold InList at *; tauto)
    simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h4 ⊢
    rcases h4 with h4 | ⟨h4, -⟩
    · omega
    · exfalso; apply hcon
      rcases h4 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  have k1 := key a b ha hb (by omega) (by simp [InList])
  have k2 := key c d hc hd (by omega) (by simp [InList])
  have k3 := key e f he hf (by omega) (by simp [InList])
  have hs : [a, b, c, d, e, f] ⊆ [0, 5, 1, 6] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  have := (hn.subperm hs).length_le
  simp at this

/-! ### Closed tables -/

/-- The family has the digit of the entry. -/
def En.Has (sl : ℕ → ℕ → ℕ) : En → Prop
  | .mk i j d => sl i j + 1 = d

/-- The closed table is really closed. -/
def Root.Good (r : Root) : Prop := r.ok = true ∧
  ∀ sl, X8 sl → (r.u = true → Miss 8 (hz 0) sl) → (∀ e ∈ r.l, e.Has sl) → False

lemma all8_iff (f : ℕ → Bool) : all8 f = true ↔ ∀ i < 8, f i = true := by
  unfold all8
  simp only [band]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i hi
    interval_cases i <;> assumption
  · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num),
      h 6 (by norm_num), h 7 (by norm_num)⟩

lemma allE (f : ℕ → ℕ → ℕ → Bool) (l : List En) :
    (List.rec true (fun e _ ih => @Bool.rec (fun _ => Bool) false ih (En.rec (fun i j d => f i j d) e)) l : Bool) = true ↔
      ∀ i j d, En.mk i j d ∈ l → f i j d = true := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨i, j, d⟩ := e
    show (@Bool.rec (fun _ => Bool) false _ (f i j d)) = true ↔ _
    rw [band, ih]
    constructor
    · rintro ⟨h1, h2⟩ i' j' d' h
      rcases List.mem_cons.1 h with h | h
      · cases h; exact h1
      · exact h2 _ _ _ h
    · exact fun h => ⟨h _ _ _ (List.mem_cons_self ..), fun _ _ _ h' => h _ _ _ (List.mem_cons_of_mem _ h')⟩

lemma anyE (f : ℕ → ℕ → ℕ → Bool) (l : List En) :
    (List.rec false (fun e _ ih => @Bool.rec (fun _ => Bool) ih true (En.rec (fun i j d => f i j d) e)) l : Bool) = true ↔
      ∃ i j d, En.mk i j d ∈ l ∧ f i j d = true := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨i, j, d⟩ := e
    show (@Bool.rec (fun _ => Bool) _ true (f i j d)) = true ↔ _
    rw [bor, ih]
    constructor
    · rintro (h | ⟨i', j', d', h, h'⟩)
      · exact ⟨_, _, _, List.mem_cons_self .., h⟩
      · exact ⟨_, _, _, List.mem_cons_of_mem _ h, h'⟩
    · rintro ⟨i', j', d', h, h'⟩
      rcases List.mem_cons.1 h with h | h
      · cases h; exact Or.inl h'
      · exact Or.inr ⟨_, _, _, h, h'⟩

/-- What `Root.ok` says. -/
lemma Root.ok_iff (r : Root) : r.ok = true ↔ (∀ i < 8, ∀ j < 8, dg r.R i j = 0 ∨ i = j ∨ En.mk i j (dg r.R i j) ∈ r.l) ∧
    ∀ i j d, En.mk i j d ∈ r.l → i < 8 ∧ j < 8 ∧ i ≠ j ∧ d ≠ 0 ∧ d < 5 := by
  unfold Root.ok
  rw [band, allE (fun i j d => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
    (@Bool.rec (fun _ => Bool) false (Nat.blt d 5) (@Bool.rec (fun _ => Bool) true false (Nat.beq d 0))) (@Bool.rec (fun _ => Bool) true false (Nat.beq i j)))
      (Nat.blt j 8)) (Nat.blt i 8))]
  refine and_congr ?_ ?_
  · rw [all8_iff]
    refine forall₂_congr fun i _ => ?_
    rw [all8_iff]
    refine forall₂_congr fun j _ => ?_
    rw [force_eq, bor, bor, beq_iff, beq_iff, anyE (fun i' j' d' => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
      (Nat.beq (dg r.R i j) d') (Nat.beq j j')) (Nat.beq i i'))]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    simp only [band, beq_iff]
    constructor
    · rintro ⟨_, _, _, h, rfl, rfl, rfl⟩; exact h
    · exact fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩
  · simp only [band, bne', blt_iff]

/-- A closed table from an excluded table. -/
theorem good_of_bad {r : Root} (hk : r.ok = true) (hb : if r.u = true then Bad8 0 r.R else ∀ sl, X8 sl → Ext 8 r.R sl → False) : r.Good := by
  refine ⟨hk, fun sl hx hM hl => ?_⟩
  have hE : Ext 8 r.R sl := by
    intro i j hi hj hij
    rcases (r.ok_iff.1 hk).1 i hi j hj with h | h | h
    · exact Or.inl h
    · exact absurd h hij
    · exact Or.inr (hl _ h).symm
  split_ifs at hb with hu
  · exact hb sl hx (hM hu) hE
  · exact hb sl hx hE

theorem good_of_cert {r : Root} {s : Bool} {w : ℕ} (h : rootOK r s w = true) : r.Good := by
  unfold rootOK at h
  simp only [band] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hu : r.u ≠ true := by intro h; rw [h] at h1; cases h1
  refine good_of_bad h2 ?_
  rw [ite_eq_right hu]
  intro sl hx hE
  obtain ⟨G, W⟩ := world_of_real hx.1
  rw [brec] at h3
  split_ifs at h3
  · exact strictOK_sound (by norm_num) W hE h3
  · exact certOK_sound (by norm_num) W hE h3

lemma oct_lt (a i : ℕ) : oct a i < 8 := Nat.mod_lt _ (by norm_num)

theorem refOK_sound {g g' a : ℕ} {r : Root} (hr : r.Good) (hz' : z ∈ [0, 2, 3, 4]) (h : refOK z t g g' a r = true) : Bad8 z t := by
  intro sl hx hM hE
  unfold refOK at h
  rw [band, band, all8_iff, allE (fun i j d => Nat.beq (dg t (nib g i) (nib g j)) (tr (oct a i) d))] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [band, blt_iff, beq_iff] at h1 h3
  have inj : ∀ i j, i < 8 → j < 8 → nib g i = nib g j → i = j := by
    have hs : Function.Surjective fun i : Fin 8 => (⟨nib g i, (h1 i i.2).1⟩ : Fin 8) := fun x =>
      ⟨⟨nib g' x, (h1 x x.2).2.1⟩, Fin.ext (h1 x x.2).2.2.1⟩
    intro i j hi hj e
    have := Finite.injective_iff_surjective.2 hs (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (Fin.ext e)
    exact congrArg Fin.val this
  have hR := hx.1
  refine hr.2 (rel (nib g) (fun i => prm (oct a i)) sl) (cls8.rel sl hx _ _ (fun i hi => (h1 i hi).1) inj) ?_ ?_
  · intro hu i j hi hj hij h4
    rw [brec, ite_eq_left hu] at h2
    have h5 := ps_three h4
    have ne : nib g i ≠ nib g j := fun e => hij (inj i j hi hj e)
    have h6 := hR.le (h1 i hi).1 (h1 j hj).1 ne
    have h7 := hM _ _ (h1 i hi).1 (h1 j hj).1 ne (by omega)
    have h8 := (hz_iff z hz' ⟨_, (h1 i hi).1⟩ ⟨_, (h1 j hj).1⟩).1 h7
    have inv : ∀ i, i < 8 → nib g' (nib g i) = i := fun i hi =>
      inj _ _ (h1 _ (h1 i hi).1).2.1 hi (h1 _ (h1 i hi).1).2.2.1
    have sym : ∀ x : Fin 8, ∀ y : Fin 8, dg (hz 0) x y = 4 → dg (hz 0) y x = 4 := by decide +kernel
    have fin : ∀ x y, pairOK g' x y = true → (x = nib g i ∧ y = nib g j) ∨ (x = nib g j ∧ y = nib g i) → dg (hz 0) i j = 4 := by
      intro x y hp hxy
      unfold pairOK at hp; rw [beq_iff] at hp
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [inv i hi, inv j hj] at hp
      · rw [inv i hi, inv j hj] at hp; exact sym ⟨j, hj⟩ ⟨i, hi⟩ hp
    rw [band, band, brec] at h2
    simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h8
    obtain ⟨p1, p2, p3⟩ := h2
    rcases h8 with ((h8 | h8) | (h8 | h8)) | ⟨h8, h9⟩
    · exact fin _ _ p1 (Or.inl ⟨h8.1.symm, h8.2.symm⟩)
    · exact fin _ _ p2 (Or.inl ⟨h8.1.symm, h8.2.symm⟩)
    · exact fin _ _ p1 (Or.inr ⟨h8.1.symm, h8.2.symm⟩)
    · exact fin _ _ p2 (Or.inr ⟨h8.1.symm, h8.2.symm⟩)
    · by_cases h0 : z = 0
      · rw [ite_eq_left (beq_iff.2 h0), band, band] at p3
        obtain ⟨p3, p4, p5⟩ := p3
        rcases h8 with (h8 | h8 | h8) | (h8 | h8 | h8)
        · exact fin _ _ p3 (Or.inl ⟨h8.1.symm, h8.2.symm⟩)
        · exact fin _ _ p4 (Or.inl ⟨h8.1.symm, h8.2.symm⟩)
        · exact fin _ _ p5 (Or.inl ⟨h8.1.symm, h8.2.symm⟩)
        · exact fin _ _ p3 (Or.inr ⟨h8.1.symm, h8.2.symm⟩)
        · exact fin _ _ p4 (Or.inr ⟨h8.1.symm, h8.2.symm⟩)
        · exact fin _ _ p5 (Or.inr ⟨h8.1.symm, h8.2.symm⟩)
      · rw [ite_eq_right (mt beq_iff.1 h0)] at p3
        rcases h9.resolve_left h0 with h9 | h9
        · exact fin _ _ p3 (Or.inl ⟨h9.1.symm, h9.2.symm⟩)
        · exact fin _ _ p3 (Or.inr ⟨h9.1.symm, h9.2.symm⟩)
  · rintro ⟨i, j, d⟩ he
    obtain ⟨hi, hj, hij, hd, hd5⟩ := (r.ok_iff.1 hr.1).2 i j d he
    have h4 := h3 i j d he
    have ne : nib g i ≠ nib g j := fun e => hij (inj i j hi hj e)
    have h6 := hR.le (h1 i hi).1 (h1 j hj).1 ne
    have h5 := (hE _ _ (h1 i hi).1 (h1 j hj).1 ne).resolve_left (by
      rw [h4]; unfold tr; rw [brec]; split
      · norm_num
      · exact Nat.succ_ne_zero _)
    exact (ps_prm (h1 i hi).2.2.2 hd5 hd _ h6 (h4.symm.trans h5)).symm

/-! ### Trees of closed tables -/

/-- All tables in the tree are closed. -/
def BT.Good : BT → Prop
  | .e => True
  | .n r a b => r.Good ∧ a.Good ∧ b.Good

lemma BT.get_sound {f : Root → Bool} : ∀ {T : BT} {k : ℕ}, T.Good → T.get k f = true → ∃ r : Root, r.Good ∧ f r = true
  | .e, _, _, h => by cases (h : false = true)
  | .n r a b, k, hT, h => by
    have h' : (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (b.get (Nat.pred (Nat.div k 2)) f) (a.get (Nat.div k 2) f)
      (Nat.beq (Nat.mod k 2) 1)) (f r) (Nat.beq k 0)) = true := h
    rw [brec, brec] at h'
    split_ifs at h'
    · exact ⟨r, hT.1, h'⟩
    · exact BT.get_sound hT.2.1 h'
    · exact BT.get_sound hT.2.2 h'

/-! ### The slots in use -/

/-- `U` contains the slots in use. -/
def Use (t U : ℕ) : Prop := ∀ i j a, i < 8 → j < 8 → a < 3 → dg t i j = a + 1 → U.testBit (3 * i + a) = true

lemma useOK_iff {U : ℕ} (h : useOK t U = true) : Use t U := by
  intro i j a hi hj ha hd
  unfold useOK at h
  have h1 := (all8_iff _).1 ((all8_iff _).1 h i hi) j hj
  rw [force_eq, bor, bor, band, beq_iff, beq_iff, blt_iff, beq_iff, hd] at h1
  have h2 := (h1.resolve_left (by omega)).resolve_left (by omega) |>.2
  have h3 : (U >>> (3 * i + a)) % 2 = 1 := h2
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h3]; rfl

/-- A slot in use, or the first one not in use, is allowed by the check. -/
lemma can_ble {U i : ℕ} (hU : Use t U) (h9 : ∀ i j, i < 8 → j = 8 → dg t i j = 0) (hi : i < 8) :
    (can t i 1 = true → Nat.ble 1 (oct U i) = true) ∧ (can t i 2 = true → Nat.ble 3 (oct U i) = true) := by
  have b : ∀ a, a < 3 → used t i a = true → (oct U i).testBit a = true := by
    intro a ha h
    obtain ⟨j, hj, h⟩ := (anyB_iff 9 _).1 h
    rw [beq_iff] at h
    have h' : dg t i j = a + 1 := h
    have hj8 : j < 8 := by
      by_contra hc
      have := h9 i j hi (by omega); omega
    have := hU i j a hi hj8 ha h'
    show (Nat.shiftRight U (3 * i) % 2 ^ 3).testBit a = true
    rw [Nat.testBit_mod_two_pow]
    simp only [ha, decide_true, Bool.true_and]
    rw [← this]; exact Nat.testBit_shiftRight ..
  have c1 : can t i 1 = (@Bool.rec (fun _ => Bool) (used t i 0) true (used t i 1)) := rfl
  have c2 : can t i 2 = (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false (used t i 1) (used t i 0)) true (used t i 2)) := rfl
  rw [c1, c2]
  have hl := oct_lt U i
  have b0 := b 0 (by norm_num); have b1 := b 1 (by norm_num); have b2 := b 2 (by norm_num)
  simp only [bor, band]
  generalize oct U i = m at *
  generalize used t i 0 = u0 at *; generalize used t i 1 = u1 at *; generalize used t i 2 = u2 at *
  clear b c1 c2
  interval_cases m <;> cases u0 <;> cases u1 <;> cases u2 <;> revert b0 b1 b2 <;> decide

/-! ### The trees -/

lemma put8 {i j d : ℕ} (hd : d < 8) (hj : j < 8) (h0 : dg t i j = 0) (h9 : ∀ i j, i < 8 → j = 8 → dg t i j = 0) :
    ∀ k l, k < 8 → l = 8 → dg (put t i j d) k l = 0 := by
  rintro k l hk rfl
  rw [dg_put hd (by omega) (by norm_num) h0, ite_eq_right (by omega)]; exact h9 _ _ hk rfl

lemma use_put {U i j u v : ℕ} (hi : i < 8) (hj : j < 8) (hij : i ≠ j) (hu : u < 3) (hv : v < 3) (h1 : dg t i j = 0) (h2 : dg t j i = 0) (hU : Use t U) :
    Use (put (put t i j (Nat.succ u)) j i (Nat.succ v))
      (Nat.lor (Nat.lor U (Nat.shiftLeft 1 (Nat.add (Nat.mul 3 i) u))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 3 j) v))) := by
  intro k l a hk hl ha hd
  have hu' : Nat.succ u < 8 := by have : Nat.succ u = u + 1 := rfl; omega
  have hv' : Nat.succ v < 8 := by have : Nat.succ v = v + 1 := rfl; omega
  have e1 := dg_put (t := t) (i := i) (j := j) (d := Nat.succ u) (k := j) (l := i) hu' (by omega) (by omega) h1
  rw [ite_eq_right (fun e => hij e.1), h2] at e1
  rw [dg_put hv' (by omega) (by omega) e1, dg_put hu' (by omega) (by omega) h1] at hd
  show ((U ||| (1 <<< (3 * i + u))) ||| (1 <<< (3 * j + v))).testBit _ = true
  rw [Nat.testBit_or, Nat.testBit_or, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]
  have s1 : Nat.succ u = u + 1 := rfl
  have s2 : Nat.succ v = v + 1 := rfl
  rw [s1, s2] at hd
  split_ifs at hd with c1 c2
  · obtain ⟨rfl, rfl⟩ := c1
    have : 3 * j + v = 3 * j + a := by omega
    simp [this]
  · obtain ⟨rfl, rfl⟩ := c2
    have : 3 * i + u = 3 * i + a := by omega
    simp [this]
  · simp [hU k l a hk hl ha hd]

lemma opt_imp {U i j u v cu cv x y : ℕ} {f : ℕ → ℕ → Bool} (H : opt t U i j u v cu cv x y f = true) (h1 : Nat.ble cu x = true)
    (h2 : Nat.ble cv y = true) : f (put (put t i j (Nat.succ u)) j i (Nat.succ v))
      (Nat.lor (Nat.lor U (Nat.shiftLeft 1 (Nat.add (Nat.mul 3 i) u))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 3 j) v))) = true := by
  unfold opt at H
  rw [brec, ite_eq_left (band.2 ⟨h1, h2⟩), force_eq, force_eq] at H
  exact H

lemma piece_mem : ∀ {L : List (ℕ × ℕ)} {k : ℕ}, piece L k z t = true → (z, t) ∈ L
  | [], _, h => by cases (h : false = true)
  | a :: L, 0, h => by
    have h' : (@Bool.rec (fun _ => Bool) false (Nat.beq a.2 t) (Nat.beq a.1 z)) = true := h
    rw [band, beq_iff, beq_iff] at h'
    rw [← h'.1, ← h'.2]; exact List.mem_cons_self ..
  | a :: L, k + 1, h => List.mem_cons_of_mem _ (piece_mem (L := L) (k := k) h)

/-- **The three cases for the missing contact of base 7.** -/
theorem split_sound (h1 : dg t 0 5 = 4) (h2 : dg t 1 6 = 4)
    (H : ∀ z ∈ [2, 3, 4], dg t z 7 = 0 ∧ dg t 7 z = 0 ∧ Bad8 z (put (put t z 7 4) 7 z 4)) : Bad8 0 t := by
  intro sl hx hM hE
  have hR := hx.1
  have m1 : sl 0 5 = 3 := by have := hE 0 5 (by norm_num) (by norm_num) (by norm_num); omega
  have m2 : sl 1 6 = 3 := by have := hE 1 6 (by norm_num) (by norm_num) (by norm_num); omega
  have key : ∀ z ∈ [2, 3, 4], sl z 7 = 3 → False := by
    intro z hz3 h3
    obtain ⟨h4, h5, h6⟩ := H z hz3
    have hz8 : z < 8 ∧ z ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz3; omega
    have h7 := hR.mis hz8.1 (by norm_num) hz8.2 h3
    refine h6 sl hx ?_ ?_
    · intro i j hi hj hij h8
      refine (hz_iff z (List.mem_cons_of_mem _ hz3) ⟨i, hi⟩ ⟨j, hj⟩).2 ?_
      rcases (hz_iff 0 (by simp) ⟨i, hi⟩ ⟨j, hj⟩).1 (hM i j hi hj hij h8) with h9 | ⟨h9, -⟩
      · exact Or.inl h9
      · refine Or.inr ⟨h9, Or.inr ?_⟩
        simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h9 ⊢
        have h10 := hR.mis hi hj hij h8
        by_cases h11 : j = 7
        · subst h11; left; exact ⟨hx.2.1.one (by norm_num) hi hz8.1 (by omega) (by omega) h10 h7, rfl⟩
        · have : i = 7 := by omega
          subst this; right; exact ⟨hx.2.1.one (by norm_num) hj hz8.1 (by omega) (by omega) h8 h7, rfl⟩
    · intro i j hi hj hij
      have e1 := dg_put (t := t) (i := z) (j := 7) (d := 4) (k := 7) (l := z) (by norm_num) (by norm_num) (by omega) h4
      rw [ite_eq_right (fun e => hz8.2 e.1), h5] at e1
      rw [dg_put (by norm_num) (by omega) (by omega) e1, dg_put (by norm_num) (by norm_num) (by omega) h4]
      split_ifs with c1 c2
      · obtain ⟨rfl, rfl⟩ := c1; right; omega
      · obtain ⟨rfl, rfl⟩ := c2; right; omega
      · exact hE i j hi hj hij
  rcases hx.2.1.third hM with h | h | h
  · exact key 2 (by simp) h
  · exact key 3 (by simp) h
  · exact key 4 (by simp) h

lemma ble0 (x : ℕ) : Nat.ble 0 x = true := by rw [Nat.ble_eq]; exact Nat.zero_le x

lemma chk_n (B : BT) (L : List (ℕ × ℕ)) (i j : ℕ) (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Tree) (z t U : ℕ) : chk B L (.n i j c00 c01 c02 c10 c11 c12 c20 c21 c22) z t U =
    (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (force (oct U i) fun x => force (oct U j) fun y => (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (opt t U i j 2 2 3 3 x y (chk B L c22 z)) (opt t U i j 2 1 3 1 x y (chk B L c21 z))) (opt t U i j 2 0 3 0 x y (chk B L c20 z))) (opt t U i j 1 2 1 3 x y (chk B L c12 z))) (opt t U i j 1 1 1 1 x y (chk B L c11 z))) (opt t U i j 1 0 1 0 x y (chk B L c10 z))) (opt t U i j 0 2 0 3 x y (chk B L c02 z))) (opt t U i j 0 1 0 1 x y (chk B L c01 z))) (opt t U i j 0 0 0 0 x y (chk B L c00 z)))) (@Bool.rec (fun _ => Bool) true false (Nat.beq (dg (hz z) i j) 4))) (Nat.beq (dg t j i) 0)) (Nat.beq (dg t i j) 0)) (@Bool.rec (fun _ => Bool) true false (Nat.beq i j))) (Nat.blt j 8)) (Nat.blt i 8)) := rfl

lemma chk_s (B : BT) (L : List (ℕ × ℕ)) (a b c : Tree) (z t U : ℕ) : chk B L (.s a b c) z t U =
    (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (spl 4 t fun t => chk B L c 4 t U) (spl 3 t fun t => chk B L b 3 t U)) (spl 2 t fun t => chk B L a 2 t U)) (Nat.beq (dg t 1 6) 4)) (Nat.beq (dg t 0 5) 4)) (Nat.beq z 0)) := rfl

/-- **A tree that passes the check excludes its table.** -/
theorem chk_sound {B : BT} (hB : B.Good) {L : List (ℕ × ℕ)} (hL : ∀ p ∈ L, Bad8 p.1 p.2) (T : Tree) : ∀ z t U, z ∈ [0, 2, 3, 4] →
    Use t U → (∀ i j, i < 8 → j = 8 → dg t i j = 0) → chk B L T z t U = true → Bad8 z t := by
  induction T with
  | z => intro z t U _ _ _ H; cases (H : false = true)
  | t i j k =>
    intro z t U _ _ _ H sl hx hM hE
    obtain ⟨G, W⟩ := world_of_real hx.1
    exact triOK_sound W hE (H : triOK 8 t i j k = true)
  | q i j k l =>
    intro z t U _ _ _ H sl hx hM hE
    obtain ⟨G, W⟩ := world_of_real hx.1
    exact quadOK_sound W hE (H : quadOK 8 t i j k l = true)
  | c w =>
    intro z t U _ _ _ H sl hx hM hE
    obtain ⟨G, W⟩ := world_of_real hx.1
    exact certOK_sound (by norm_num) W hE (H : certOK 8 t w = true)
  | d w =>
    intro z t U _ _ _ H sl hx hM hE
    obtain ⟨G, W⟩ := world_of_real hx.1
    exact strictOK_sound (by norm_num) W hE (H : strictOK 8 t w = true)
  | r k g g' a =>
    intro z t U hz' _ _ H
    obtain ⟨r, hr, h⟩ := BT.get_sound hB (H : B.get k (refOK z t g g' a) = true)
    exact refOK_sound hr hz' h
  | p k =>
    intro z t U _ _ _ H
    exact hL _ (piece_mem (H : piece L k z t = true))
  | n i j c00 c01 c02 c10 c11 c12 c20 c21 c22 h00 h01 h02 h10 h11 h12 h20 h21 h22 =>
    intro z t U hz' hU h9 H
    rw [chk_n] at H
    simp only [band, blt_iff, beq_iff, bne', force_eq] at H
    obtain ⟨hi, hj, hij, h1, h2, h3, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := H
    refine node_sound cls8 (by norm_num) hi hj hij h1 h2 h3 fun u v hu hv hcu hcv => ?_
    have a1 := can_ble hU h9 hi
    have a2 := can_ble hU h9 hj
    have hU' := use_put hi hj hij hu hv h1 h2 hU
    have h9' : ∀ k l, k < 8 → l = 8 → dg (put (put t i j (Nat.succ u)) j i (Nat.succ v)) k l = 0 := by
      refine put8 (by have : Nat.succ v = v + 1 := rfl; omega) hi ?_ (put8 (by have : Nat.succ u = u + 1 := rfl; omega) hj h1 h9)
      rw [dg_put (by have : Nat.succ u = u + 1 := rfl; omega) (by omega) (by omega) h1, ite_eq_right (fun e => hij e.1), h2]
    interval_cases u <;> interval_cases v
    · have := opt_imp o1 (ble0 _) (ble0 _); exact h00 _ _ _ hz' hU' h9' this
    · have := opt_imp o2 (ble0 _) (a2.1 hcv); exact h01 _ _ _ hz' hU' h9' this
    · have := opt_imp o3 (ble0 _) (a2.2 hcv); exact h02 _ _ _ hz' hU' h9' this
    · have := opt_imp o4 (a1.1 hcu) (ble0 _); exact h10 _ _ _ hz' hU' h9' this
    · have := opt_imp o5 (a1.1 hcu) (a2.1 hcv); exact h11 _ _ _ hz' hU' h9' this
    · have := opt_imp o6 (a1.1 hcu) (a2.2 hcv); exact h12 _ _ _ hz' hU' h9' this
    · have := opt_imp o7 (a1.2 hcu) (ble0 _); exact h20 _ _ _ hz' hU' h9' this
    · have := opt_imp o8 (a1.2 hcu) (a2.1 hcv); exact h21 _ _ _ hz' hU' h9' this
    · have := opt_imp o9 (a1.2 hcu) (a2.2 hcv); exact h22 _ _ _ hz' hU' h9' this
  | s a b c ha hb hc =>
    intro z t U hz' hU h9 H
    rw [chk_s] at H
    simp only [band, beq_iff] at H
    obtain ⟨rfl, h1, h2, s1, s2, s3⟩ := H
    have key : ∀ z ∈ [2, 3, 4], ∀ f : ℕ → Bool, spl z t f = true → dg t z 7 = 0 ∧ dg t 7 z = 0 ∧ f (put (put t z 7 4) 7 z 4) = true := by
      intro z _ f h; unfold spl at h; rw [band, band, beq_iff, beq_iff, force_eq] at h; exact h
    have fin : ∀ z ∈ [2, 3, 4], dg t z 7 = 0 → dg t 7 z = 0 → Use (put (put t z 7 4) 7 z 4) U ∧ ∀ i j, i < 8 → j = 8 → dg (put (put t z 7 4) 7 z 4) i j = 0 := by
      intro z hz3 h4 h5
      have hz8 : z < 8 ∧ z ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz3; omega
      have e1 := dg_put (t := t) (i := z) (j := 7) (d := 4) (k := 7) (l := z) (by norm_num) (by norm_num) (by omega) h4
      rw [ite_eq_right (fun e => hz8.2 e.1), h5] at e1
      refine ⟨?_, put8 (by norm_num) hz8.1 e1 (put8 (by norm_num) (by norm_num) h4 h9)⟩
      intro k l a hk hl ha hd
      rw [dg_put (by norm_num) (by omega) (by omega) e1, dg_put (by norm_num) (by norm_num) (by omega) h4] at hd
      split_ifs at hd
      · omega
      · omega
      · exact hU k l a hk hl ha hd
    refine split_sound h1 h2 fun z hz3 => ?_
    have hz3' := hz3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz3'
    rcases hz3' with rfl | rfl | rfl
    · obtain ⟨h4, h5, h6⟩ := key 2 (by simp) _ s1
      exact ⟨h4, h5, ha _ _ _ (by simp) (fin 2 (by simp) h4 h5).1 (fin 2 (by simp) h4 h5).2 h6⟩
    · obtain ⟨h4, h5, h6⟩ := key 3 (by simp) _ s2
      exact ⟨h4, h5, hb _ _ _ (by simp) (fin 3 (by simp) h4 h5).1 (fin 3 (by simp) h4 h5).2 h6⟩
    · obtain ⟨h4, h5, h6⟩ := key 4 (by simp) _ s3
      exact ⟨h4, h5, hc _ _ _ (by simp) (fin 4 (by simp) h4 h5).1 (fin 4 (by simp) h4 h5).2 h6⟩

/-! ### What the tables use -/

lemma good_e : BT.e.Good := trivial
lemma good_n {r : Root} {a b : BT} (h : r.Good) (ha : a.Good) (hb : b.Good) : (BT.n r a b).Good := ⟨h, ha, hb⟩

/-- All tables in the list are excluded. -/
def AllBad (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, Bad8 p.1 p.2
lemma bad_nil : AllBad [] := fun _ h => by simp at h
lemma bad_cons {z t : ℕ} {L : List (ℕ × ℕ)} (h : Bad8 z t) (hL : AllBad L) : AllBad ((z, t) :: L) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hL p hp

/-- **A checked tree.** -/
theorem tree_bad {B : BT} (hB : B.Good) {L : List (ℕ × ℕ)} (hL : AllBad L) (T : Tree) (z t U : ℕ) (h : treeOK B L T z t U = true) : Bad8 z t := by
  unfold treeOK at h
  rw [band, band, band, all8_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine chk_sound hB hL T z t U ?_ (useOK_iff h3) (fun i j hi hj => ?_) h4
  · simp only [bor, beq_iff] at h1; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h1
  · subst hj; exact beq_iff.1 (h2 i hi)

/-- A table with the missing contacts `0, 5` and `1, 6`, whose tree is checked, is closed. -/
theorem unit_good {R : ℕ} {l : List En} (hk : Root.ok ⟨true, R, l⟩ = true) (h : Bad8 0 R) : Root.Good ⟨true, R, l⟩ :=
  good_of_bad hk (by rw [ite_eq_left rfl]; exact h)

/-- The pattern `shown8` as a closed table. -/
def shownRoot : Root where
  u := false
  R := (List.range 8).foldl (fun x i => (List.range 8).foldl (fun x j => if i = j then x else put x i j (shown8 (Fin.ofNat 8 i) (Fin.ofNat 8 j) + 1)) x) 0
  l := (List.range 8).flatMap fun i => (List.range 8).filterMap fun j => if i = j then none else some (.mk i j (shown8 (Fin.ofNat 8 i) (Fin.ofNat 8 j) + 1))

theorem shown_good : shownRoot.Good := by
  refine ⟨by decide +kernel, fun sl hx _ h => hx.2.2 ⟨id, fun _ => 1, fun _ h => h, fun _ _ _ _ h => h, fun i j hij => ?_⟩⟩
  have h1 : ∀ i j : Fin 8, i ≠ j → En.mk i j (shown8 i j + 1) ∈ shownRoot.l := by
    intro i j hij
    unfold shownRoot
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_range.2 i.2, List.mem_filterMap.2 ⟨j, List.mem_range.2 j.2, ?_⟩⟩
    rw [ite_eq_right (fun h => hij (Fin.ext h))]
    simp
  have h2 : sl i j + 1 = shown8 i j + 1 := h _ (h1 i j hij)
  show ps 1 (sl i j) = _
  rw [ps_one (hx.1.le i.2 j.2 fun h => hij (Fin.ext h))]; omega

end EightPattern
