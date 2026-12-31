import UnreachedComponent.Label
import UnreachedComponent.Data.C10
import UnreachedComponent.Data.C11
import UnreachedComponent.Data.C20
import UnreachedComponent.Data.C21
import UnreachedComponent.Data.C22
import UnreachedComponent.Data.C30
import UnreachedComponent.Data.C31
import UnreachedComponent.Data.C32
import UnreachedComponent.Data.C33
import UnreachedComponent.Data.C40
import UnreachedComponent.Data.C41
import UnreachedComponent.Data.C42
import UnreachedComponent.Data.C43
import UnreachedComponent.Data.C51
import UnreachedComponent.Data.C52
import UnreachedComponent.Data.C53
import UnreachedComponent.Data.C63

/-! # Section 3: all graphs with at most twelve vertices, by the kernel -/

namespace UnreachedComponent

variable {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V}

/-- **The results of the tests of sections 1 and 2**, by size; `2 q` is the number of vertices with a partner. -/
structure Tests (G : SimpleGraph V) (O A : Set V) (μ : V → V) : Prop where
  outer : Outer G O A μ
  finite : O.Finite
  three : A.ncard = 3
  /-- section 1: from eight vertices on no axis is available; an axis with a partner never is; if there is more than `A`, some axis is not available -/
  shut : 8 ≤ O.ncard → ∀ a ∈ A, Shut G O μ a
  shut_mate : ∀ a ∈ A, μ a ≠ a → Shut G O μ a
  shut_one : O.ncard ≠ 3 → ∃ a ∈ A, Shut G O μ a
  /-- section 2 -/
  ten : O.ncard = 10 → {v | v ∈ O ∧ μ v ≠ v}.ncard = 10 → ∀ a ∈ A, CanBeOne G O A μ a
  eleven : O.ncard = 11 → ∀ a ∈ A, CanBeOne G O A μ a
  eleven_five : O.ncard = 11 → {v | v ∈ O ∧ μ v ≠ v}.ncard = 10 → ∀ v ∈ O, CanBeOne G O A μ v
  eleven_two : O.ncard = 11 → ∀ v ∈ O, ∀ w ∈ O, v ∉ A → w ∉ A → v ≠ w → μ v ≠ w → (G.Adj v w ∨ ∃ k ∈ O, G.Adj v k ∧ G.Adj w k) → CanBeOne G O A μ v ∨ CanBeOne G O A μ w
  twelve : O.ncard = 12 → ∀ v ∈ O, CanBeOne G O A μ v

section
variable {c : Cfg} {φ : ℕ → V} (H : Outer G O A μ) (L : Lab c O A μ φ) (h16 : c.m < 17) (h3 : 2 < c.m)

theorem fail_shut {a : ℕ} (h : Shut G O μ (φ a)) : Fail G O A μ c φ (axc a) := by
  unfold Fail
  have h1 : ¬axc a < 65536 := by unfold axc; omega
  have h2 : axc a / 65536 - 1 = a := by unfold axc; omega
  rw [ite_eq_right h1, h2]; exact h

theorem bits_of (P : ℕ → Prop) : ∃ B < 8, ∀ i < 3, (Nat.testBit B i = true ↔ P i) := by
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2
  · exact ⟨7, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨3, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨5, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨1, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨6, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨2, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨4, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩
  · exact ⟨0, by norm_num, fun i hi => by interval_cases i <;> simp [h0, h1, h2] <;> rfl⟩

theorem bit_one {v i : ℕ} : Nat.testBit (2 ^ v ||| 2 ^ c.pt v) i = true ↔ i = v ∨ i = c.pt v := by
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact or_congr eq_comm eq_comm

theorem bit_cond {b : Bool} {n i : ℕ} : Nat.testBit (bif b then n else 0) i = true ↔ b = true ∧ Nat.testBit n i = true := by
  cases b <;> simp

theorem bit_wcode {v B i : ℕ} : Nat.testBit (wcode c v B) i = true ↔ (i = v ∨ i = c.pt v) ∨ ∃ j < 3, Nat.testBit B j = true ∧ (i = j ∨ i = c.pt j) := by
  unfold wcode
  simp only
  have o : ∀ a b : ℕ, Nat.testBit (a ||| b) i = true ↔ Nat.testBit a i = true ∨ Nat.testBit b i = true := fun a b => by rw [Nat.testBit_or, Bool.or_eq_true]
  rw [o _ (_ ||| (_ ||| _)), o _ (_ ||| _), o (bif _ then _ else _) (bif _ then _ else _), bit_cond, bit_cond, bit_cond, bit_one, bit_one, bit_one, bit_one]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (h | h | h)
    exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩]
  · rintro ⟨j, hj, h⟩
    interval_cases j
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

include H L h16 h3 in
/-- An unsuccessful word stays unsuccessful when all labels but those of the axes and of `v` are set to zero. -/
theorem fail_word {v : ℕ} (hv : v < c.m) (h : CanBeOne G O A μ (φ v)) : ∃ B < 7, (v < 3 → Nat.testBit B v = true) ∧ Fail G O A μ c φ (wcode c v B) := by
  obtain ⟨U, hU, hm, hvU, ⟨a, haA, haU⟩, hun⟩ := h
  obtain ⟨B, hB, hb⟩ := bits_of fun i => φ i ∈ U
  obtain ⟨ia, hia, rfl⟩ := L.surj a (H.axes haA)
  have hia3 := (L.axis ia hia).1 haA
  have hB7 : B ≠ 7 := by
    rintro rfl
    exact haU ((hb ia hia3).1 (by interval_cases ia <;> rfl))
  refine ⟨B, by omega, fun h => (hb v h).2 hvU, ?_⟩
  have lt : wcode c v B < 65536 := by
    refine Nat.lt_pow_two_of_testBit (n := 16) _ fun i hi => ?_
    rw [← Bool.not_eq_true, bit_wcode]
    rintro ((rfl | rfl) | ⟨j, hj, -, rfl | rfl⟩)
    · omega
    · have := (L.pt v hv).1; omega
    · omega
    · have := (L.pt j (by omega)).1; omega
  unfold Fail
  rw [ite_eq_left lt]
  have sub : φ '' {i | i < c.m ∧ Nat.testBit (wcode c v B) i = true} ⊆ U := by
    rintro _ ⟨i, ⟨hi, h⟩, rfl⟩
    rcases bit_wcode.1 h with (rfl | rfl) | ⟨j, hj, b, rfl | rfl⟩
    · exact hvU
    · rw [← (L.pt v hv).2]; exact hm _ hvU
    · exact (hb i hj).1 b
    · rw [← (L.pt j (by omega)).2]; exact hm _ ((hb j hj).1 b)
  intro T hT ind av ⟨a, ha, haT⟩
  obtain ⟨w, hw, n0, n1, n2, n3⟩ := hun (T \ U) (fun x hx => hT hx.1) (fun x hx y hy => ind x hx.1 y hy.1) (fun x hx => hx.2) ⟨a, ha, haT, fun h => av a haT (by
    obtain ⟨i, hi, rfl⟩ := L.surj a (H.axes ha)
    have hi3 := (L.axis i hi).1 ha
    exact ⟨i, ⟨hi, bit_wcode.2 (Or.inr ⟨i, hi3, (hb i hi3).2 h, Or.inl rfl⟩)⟩, rfl⟩)⟩
  refine ⟨w, hw, n0, fun h => n1 (sub h), fun h => n2 ⟨h, n1⟩, fun h => n3 ⟨h, fun k => n1 ?_⟩⟩
  have := hm _ k
  rwa [H.inv w hw] at this

end

/-- The hypotheses of the checker for a configuration. -/
theorem hyp_of (T : Tests G O A μ) {c : Cfg} (h16 : c.m < 17) (h3 : 2 < c.m) (h1 : ∀ φ, Lab c O A μ φ → ∀ a ∈ c.ax, Shut G O μ (φ a))
    (h2 : ∀ φ, Lab c O A μ φ → ∀ v ∈ c.com, v < c.m ∧ CanBeOne G O A μ (φ v)) (h4 : c.ex = true → O.ncard ≠ 3) (h5 : c.alt = true → O.ncard = 11) : Hyp c G O A μ where
  outer := T.outer
  ax φ L a ha := fail_shut (h1 φ L a ha)
  com φ L v hv := fail_word T.outer L h16 h3 (h2 φ L v hv).1 (h2 φ L v hv).2
  ex h φ L := by
    obtain ⟨a, ha, hs⟩ := T.shut_one (h4 h)
    obtain ⟨i, hi, rfl⟩ := L.surj a (T.outer.axes ha)
    exact ⟨i, (L.axis i hi).1 ha, fail_shut hs⟩
  alt h φ L v w v3 vm w3 wm n1 n2 hj := by
    have nA : ∀ i, 3 ≤ i → i < c.m → φ i ∉ A := fun i h3 hi h => by have := (L.axis i hi).1 h; omega
    rcases T.eleven_two (h5 h) _ (L.mem v vm) _ (L.mem w wm) (nA v v3 vm) (nA w w3 wm) (fun e => n1 (L.inj _ vm _ wm e))
      (fun e => n2 (L.inj _ (L.pt v vm).1 _ wm ((L.pt v vm).2 ▸ e))) (hj.imp_right fun ⟨k, hk, h⟩ => ⟨_, L.mem k hk, h⟩) with k | k
    · obtain ⟨B, hB, -, hf⟩ := fail_word T.outer L h16 h3 vm k; exact ⟨v, Or.inl rfl, B, hB, hf⟩
    · obtain ⟨B, hB, -, hf⟩ := fail_word T.outer L h16 h3 wm k; exact ⟨w, Or.inr rfl, B, hB, hf⟩

/-- The number of vertices with a partner is `2 e + 2 r`. -/
theorem matched {e r : ℕ} {φ : ℕ → V} (he : e ≤ 3) (S : Std O A μ e r φ) : {v | v ∈ O ∧ μ v ≠ v}.ncard = 2 * e + 2 * r := by
  classical
  have ne : ∀ i < 3 + e + 2 * r, (μ (φ i) ≠ φ i ↔ ¬(e ≤ i ∧ i < 3)) := fun i hi => by
    rw [S.pt i hi]
    have hp : partner e i < 3 + e + 2 * r ∧ (partner e i = i ↔ e ≤ i ∧ i < 3) := by
      unfold partner; split_ifs <;> omega
    rw [not_iff_not]
    exact ⟨fun h => hp.2.1 (S.inj _ hp.1 _ hi h), fun h => congrArg φ (hp.2.2 h)⟩
  have : {v | v ∈ O ∧ μ v ≠ v} = φ '' ((Finset.range (3 + e + 2 * r)).filter fun i => ¬(e ≤ i ∧ i < 3) : Finset ℕ) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, rfl⟩ := S.surj v h1
      exact ⟨i, by simpa [hi] using (ne i hi).1 h2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨S.mem i hi.1, (ne i hi.1).2 hi.2⟩
  rw [this, Set.InjOn.ncard_image fun i hi j hj h => S.inj i (by simp at hi; exact hi.1) j (by simp at hj; exact hj.1) h, Set.ncard_coe_finset]
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range (3 + e + 2 * r)) fun i => e ≤ i ∧ i < 3
  have h2 : (Finset.range (3 + e + 2 * r)).filter (fun i => e ≤ i ∧ i < 3) = Finset.Ico e 3 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2, Nat.card_Ico, Finset.card_range] at h1
  omega

/-- From a standard labelling to the hypotheses of the checker. -/
theorem search (T : Tests G O A μ) {e r : ℕ} {φ : ℕ → V} (S : Std O A μ e r φ) (hm : O.ncard = 3 + e + 2 * r) (c : Cfg) (h0 : 2 < c.m ∧ c.m < 17) (m1 : c.m = 3 + e + 2 * r)
    (m2 : ∀ i < c.m, c.pt i = partner e i ∧ c.pt i < c.m) (m3 : ∀ a ∈ c.ax, a < 3 ∧ (8 ≤ c.m ∨ c.pt a ≠ a)) (m4 : ∀ v ∈ c.com, v < c.m)
    (m5 : ∀ v ∈ c.com, (∀ w ∈ O, CanBeOne G O A μ w) ∨ v < 3 ∧ ∀ a ∈ A, CanBeOne G O A μ a)
    (h4 : c.ex = true → O.ncard ≠ 3) (h5 : c.alt = true → O.ncard = 11) (found : ∀ φ, Hyp c G O A μ → Lab c O A μ φ → Found c G O A μ) : Found c G O A μ := by
  refine found φ (hyp_of T h0.2 h0.1 (fun φ L a ha => ?_) (fun φ L v hv => ⟨m4 v hv, ?_⟩) h4 h5) (S.lab m1 (fun i hi => (m2 i hi).1) fun i hi => (m2 i hi).2)
  · obtain ⟨a3, h⟩ := m3 a ha
    have haA := (L.axis a (by omega)).2 a3
    rcases h with h | h
    · exact T.shut (by omega) _ haA
    · exact T.shut_mate _ haA fun e => h (L.inj _ (L.pt a (by omega)).1 _ (by omega) ((L.pt a (by omega)).2 ▸ e))
  · rcases m5 v hv with h | ⟨v3, h⟩
    · exact h _ (L.mem v (m4 v hv))
    · exact h _ ((L.axis v (m4 v hv)).2 v3)

/-- **Section 3.**  At most twelve vertices: just `A`; seven vertices; or one of the listed graphs with ten to twelve vertices. -/
theorem exhaust (T : Tests G O A μ) (h12 : O.ncard ≤ 12) : O.ncard = 3 ∨ (O.ncard = 7 ∧ Found C20.cfg G O A μ) ∨ (O.ncard = 10 ∧ Found C41.cfg G O A μ) ∨
    (O.ncard = 11 ∧ Found C40.cfg G O A μ) ∨ (O.ncard = 12 ∧ (Found C51.cfg G O A μ ∨ Found C63.cfg G O A μ)) := by
  obtain ⟨e, r, φ, he, hm, S⟩ := exists_std T.outer T.finite T.three
  have hr : r ≤ 4 := by omega
  have mt := matched he S
  have none : ∀ {c : Cfg}, c.pat = [] → Found c G O A μ → False := fun h ⟨_, _, p, hp, _⟩ => by rw [h] at hp; simp at hp
  interval_cases e <;> interval_cases r
  · exact Or.inl hm
  · have k := search T S hm C10.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C10.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C10.found H L
    exact (none rfl k).elim
  · have k := search T S hm C20.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C20.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C20.found H L
    exact Or.inr (Or.inl ⟨hm, k⟩)
  · have k := search T S hm C30.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C30.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C30.found H L
    exact (none rfl k).elim
  · have k := search T S hm C40.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => Or.inr ⟨by revert v; decide, T.eleven hm⟩) (fun _ => by omega) (fun h => hm) fun φ H L => C40.found H L
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, k⟩)))
  · have k := search T S hm C11.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C11.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C11.found H L
    exact (none rfl k).elim
  · have k := search T S hm C21.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C21.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C21.found H L
    exact (none rfl k).elim
  · have k := search T S hm C31.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C31.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C31.found H L
    exact (none rfl k).elim
  · have k := search T S hm C41.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C41.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C41.found H L
    exact Or.inr (Or.inr (Or.inl ⟨hm, k⟩))
  · have k := search T S hm C51.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v _ => Or.inl (T.twelve hm)) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C51.found H L
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, Or.inl k⟩)))
  · have k := search T S hm C22.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C22.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C22.found H L
    exact (none rfl k).elim
  · have k := search T S hm C32.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C32.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C32.found H L
    exact (none rfl k).elim
  · have k := search T S hm C42.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C42.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C42.found H L
    exact (none rfl k).elim
  · have k := search T S hm C52.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v _ => Or.inl (T.eleven_five hm mt)) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C52.found H L
    exact (none rfl k).elim
  · omega
  · have k := search T S hm C33.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C33.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C33.found H L
    exact (none rfl k).elim
  · have k := search T S hm C43.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => absurd hv (by simp [C43.cfg])) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C43.found H L
    exact (none rfl k).elim
  · have k := search T S hm C53.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v hv => Or.inr ⟨by revert v; decide, T.ten hm mt⟩) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C53.found H L
    exact (none rfl k).elim
  · have k := search T S hm C63.cfg (by decide) rfl (by decide) (by decide) (by decide) (fun v _ => Or.inl (T.twelve hm)) (fun _ => by omega) (fun h => absurd h (by decide)) fun φ H L => C63.found H L
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, Or.inr k⟩)))
  · omega

end UnreachedComponent
