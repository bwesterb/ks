import UnreachedComponent.Sound

/-! # Every graph with its matching has one of the standard labellings -/

namespace UnreachedComponent

variable {V : Type} {G : SimpleGraph V} {O A : Set V} {μ : V → V}

/-- The partner of a label, for `e` pairs at axes: `0, ..., e-1` with `3, ..., 2+e`; then two by two. -/
def partner (e i : ℕ) : ℕ :=
  if i < 3 then (if i < e then i + 3 else i) else if i < 3 + e then i - 3 else if (i - 3 - e) % 2 = 0 then i + 1 else i - 1

/-- A standard labelling with `e` pairs at axes and `r` others: `m = 3 + e + 2 r`. -/
structure Std (O A : Set V) (μ : V → V) (e r : ℕ) (φ : ℕ → V) : Prop where
  mem : ∀ i < 3 + e + 2 * r, φ i ∈ O
  inj : ∀ i < 3 + e + 2 * r, ∀ j < 3 + e + 2 * r, φ i = φ j → i = j
  surj : ∀ v ∈ O, ∃ i < 3 + e + 2 * r, φ i = v
  axis : ∀ i < 3 + e + 2 * r, φ i ∈ A ↔ i < 3
  pt : ∀ i < 3 + e + 2 * r, μ (φ i) = φ (partner e i)

theorem Std.lab {e r : ℕ} {φ : ℕ → V} (h : Std O A μ e r φ) {c : Cfg} (hm : c.m = 3 + e + 2 * r) (hp : ∀ i < c.m, c.pt i = partner e i) (hl : ∀ i < c.m, c.pt i < c.m) :
    Lab c O A μ φ :=
  ⟨fun i hi => h.mem i (hm ▸ hi), fun i hi j hj => h.inj i (hm ▸ hi) j (hm ▸ hj), fun v hv => by rw [hm]; exact h.surj v hv, fun i hi => h.axis i (hm ▸ hi),
    fun i hi => ⟨hl i hi, by rw [hp i hi]; exact h.pt i (hm ▸ hi)⟩⟩

theorem list_pairs [Nonempty V] (n : ℕ) : ∀ D : Set V, D.Finite → D.ncard ≤ n → (∀ v ∈ D, μ v ∈ D ∧ μ (μ v) = v ∧ μ v ≠ v) →
    ∃ (r : ℕ) (ψ : ℕ → V), (∀ i < 2 * r, ψ i ∈ D) ∧ (∀ i < 2 * r, ∀ j < 2 * r, ψ i = ψ j → i = j) ∧ (∀ v ∈ D, ∃ i < 2 * r, ψ i = v) ∧
      ∀ i < 2 * r, μ (ψ i) = ψ (if i % 2 = 0 then i + 1 else i - 1) := by
  induction n with
  | zero =>
    intro D hf hn _
    have : D = ∅ := (Set.ncard_eq_zero hf).1 (by omega)
    subst this
    exact ⟨0, fun _ => Classical.arbitrary V, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro D hf hn hD
    by_cases he : D = ∅
    · exact ih D hf (by simp [he]) hD
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 he
    obtain ⟨h1, h2, h3⟩ := hD v hv
    have hlt : (D \ {v, μ v}).ncard < D.ncard := Set.ncard_lt_ncard ⟨Set.diff_subset, fun h => (h hv).2 (by simp)⟩ hf
    obtain ⟨r, ψ, p1, p2, p3, p4⟩ := ih (D \ {v, μ v}) hf.diff (by omega) (fun w ⟨w1, w2⟩ => by
      obtain ⟨k1, k2, k3⟩ := hD w w1
      refine ⟨⟨k1, fun h => w2 ?_⟩, k2, k3⟩
      rcases h with h | h
      · exact Or.inr (by rw [← h, k2]; rfl)
      · exact Or.inl (by rw [← k2, Set.mem_singleton_iff.1 h, h2]))
    have nv : ∀ i < 2 * r, ψ i ≠ v ∧ ψ i ≠ μ v := fun i hi => ⟨fun e => (p1 i hi).2 (Or.inl e), fun e => (p1 i hi).2 (Or.inr e)⟩
    let χ : ℕ → V := fun i => if i < 2 * r then ψ i else if i = 2 * r then v else μ v
    have c1 : ∀ i < 2 * r, χ i = ψ i := fun i hi => by simp [χ, hi]
    have c2 : χ (2 * r) = v := by simp [χ]
    have c3 : χ (2 * r + 1) = μ v := by simp [χ]
    have cs : ∀ i < 2 * (r + 1), i < 2 * r ∨ i = 2 * r ∨ i = 2 * r + 1 := fun i hi => by omega
    refine ⟨r + 1, χ, fun i hi => ?_, fun i hi j hj e => ?_, fun w hw => ?_, fun i hi => ?_⟩
    · rcases cs i hi with h | rfl | rfl
      · rw [c1 i h]; exact (p1 i h).1
      · rw [c2]; exact hv
      · rw [c3]; exact h1
    · rcases cs i hi with h | rfl | rfl <;> rcases cs j hj with h' | rfl | rfl
      · rw [c1 i h, c1 j h'] at e; exact p2 i h j h' e
      · rw [c1 i h, c2] at e; exact absurd e (nv i h).1
      · rw [c1 i h, c3] at e; exact absurd e (nv i h).2
      · rw [c2, c1 j h'] at e; exact absurd e.symm (nv j h').1
      · rfl
      · rw [c2, c3] at e; exact absurd e.symm h3
      · rw [c3, c1 j h'] at e; exact absurd e.symm (nv j h').2
      · rw [c2, c3] at e; exact absurd e h3
      · rfl
    · by_cases w1 : w = v
      · exact ⟨2 * r, by omega, by rw [c2, w1]⟩
      by_cases w2 : w = μ v
      · exact ⟨2 * r + 1, by omega, by rw [c3, w2]⟩
      obtain ⟨i, hi, e⟩ := p3 w ⟨hw, by rintro (h | h); exacts [w1 h, w2 h]⟩
      exact ⟨i, by omega, by rw [c1 i hi, e]⟩
    · rcases cs i hi with h | rfl | rfl
      · rw [c1 i h, p4 i h, c1]
        split <;> omega
      · rw [c2, ite_eq_left (by omega), c3]
      · rw [c3, ite_eq_right (by omega), h2, Nat.add_sub_cancel, c2]

/-- The axes, those with a partner first. -/
theorem list_axes (hA : A.ncard = 3) : ∃ (e : ℕ) (g : ℕ → V), e ≤ 3 ∧ (∀ i < 3, g i ∈ A) ∧ (∀ i < 3, ∀ j < 3, g i = g j → i = j) ∧ (∀ v ∈ A, ∃ i < 3, g i = v) ∧
    ∀ i < 3, μ (g i) ≠ g i ↔ i < e := by
  classical
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Set.ncard_eq_three.1 hA
  have go : ∀ a' b' c' : V, a' ≠ b' → a' ≠ c' → b' ≠ c' → ({a, b, c} : Set V) = {a', b', c'} → ∀ e ≤ 3, (μ a' ≠ a' ↔ 0 < e) → (μ b' ≠ b' ↔ 1 < e) → (μ c' ≠ c' ↔ 2 < e) →
      ∃ (e : ℕ) (g : ℕ → V), e ≤ 3 ∧ (∀ i < 3, g i ∈ ({a, b, c} : Set V)) ∧ (∀ i < 3, ∀ j < 3, g i = g j → i = j) ∧ (∀ v ∈ ({a, b, c} : Set V), ∃ i < 3, g i = v) ∧
        ∀ i < 3, μ (g i) ≠ g i ↔ i < e := by
    intro a' b' c' h1 h2 h3 hs e he k1 k2 k3
    rw [hs]
    refine ⟨e, fun i => if i = 0 then a' else if i = 1 then b' else c', he, ?_, ?_, ?_, ?_⟩
    · intro i hi; interval_cases i <;> simp
    · intro i hi j hj; interval_cases i <;> interval_cases j <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
    · rintro v (rfl | rfl | rfl)
      exacts [⟨0, by norm_num, by simp⟩, ⟨1, by norm_num, by simp⟩, ⟨2, by norm_num, by simp⟩]
    · intro i hi; interval_cases i <;> simp <;> [simpa using k1; simpa using k2; simpa using k3]
  have p1 : ({a, b, c} : Set V) = {a, c, b} := by ext; simp; tauto
  have p2 : ({a, b, c} : Set V) = {b, c, a} := by ext; simp; tauto
  have p3 : ({a, b, c} : Set V) = {b, a, c} := by ext; simp; tauto
  have p4 : ({a, b, c} : Set V) = {c, a, b} := by ext; simp; tauto
  by_cases ha : μ a = a <;> by_cases hb : μ b = b <;> by_cases hc : μ c = c
  · exact go a b c ab ac bc rfl 0 (by omega) (by simp [ha]) (by simp [hb]) (by simp [hc])
  · exact go c a b ac.symm bc.symm ab p4 1 (by omega) (by simp [hc]) (by simp [ha]) (by simp [hb])
  · exact go b a c ab.symm bc ac p3 1 (by omega) (by simp [hb]) (by simp [ha]) (by simp [hc])
  · exact go b c a bc ab.symm ac.symm p2 2 (by omega) (by simp [hb]) (by simp [hc]) (by simp [ha])
  · exact go a b c ab ac bc rfl 1 (by omega) (by simp [ha]) (by simp [hb]) (by simp [hc])
  · exact go a c b ac ab bc.symm p1 2 (by omega) (by simp [ha]) (by simp [hc]) (by simp [hb])
  · exact go a b c ab ac bc rfl 2 (by omega) (by simp [ha]) (by simp [hb]) (by simp [hc])
  · exact go a b c ab ac bc rfl 3 (by omega) (by simp [ha]) (by simp [hb]) (by simp [hc])

/-- **`m = 3 + 2 q - e`**: with `e` of the pairs at axes and `r = q - e` others, `m = 3 + e + 2 r`. -/
theorem exists_std (H : Outer G O A μ) (hf : O.Finite) (hA : A.ncard = 3) : ∃ e r φ, e ≤ 3 ∧ O.ncard = 3 + e + 2 * r ∧ Std O A μ e r φ := by
  obtain ⟨e, g, he, g1, g2, g3, g4⟩ := list_axes (μ := μ) hA
  have out : ∀ i < e, μ (g i) ∉ A := fun i hi h => (g4 i (by omega)).2 hi (H.axis _ (g1 i (by omega)) h)
  have gO : ∀ i < 3, g i ∈ O := fun i hi => H.axes (g1 i hi)
  haveI : Nonempty V := ⟨g 0⟩
  obtain ⟨r, ψ, p1, p2, p3, p4⟩ := list_pairs (μ := μ) _ {v | v ∈ O ∧ v ∉ A ∧ μ v ∉ A} (hf.subset fun v h => h.1) le_rfl (fun v ⟨h1, h2, h3⟩ =>
    ⟨⟨H.maps v h1, h3, by rw [H.inv v h1]; exact h2⟩, H.inv v h1, H.mate v h1 h2⟩)
  let φ : ℕ → V := fun i => if i < 3 then g i else if i < 3 + e then μ (g (i - 3)) else ψ (i - 3 - e)
  have c1 : ∀ i < 3, φ i = g i := fun i hi => by simp [φ, hi]
  have c2 : ∀ i < e, φ (i + 3) = μ (g i) := fun i hi => by simp [φ, Nat.add_comm i 3, hi]
  have c3 : ∀ i, φ (3 + e + i) = ψ i := fun i => by
    have h1 : ¬3 + e + i < 3 := by omega
    have h2 : ¬3 + e + i < 3 + e := by omega
    have h3 : 3 + e + i - 3 - e = i := by omega
    simp only [φ, ite_eq_right h1, ite_eq_right h2, h3]
  have cs : ∀ i < 3 + e + 2 * r, i < 3 ∨ (∃ j < e, i = j + 3) ∨ ∃ j < 2 * r, i = 3 + e + j := fun i hi => by
    by_cases h1 : i < 3
    · exact Or.inl h1
    by_cases h2 : i < 3 + e
    · exact Or.inr (Or.inl ⟨i - 3, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨i - 3 - e, by omega, by omega⟩)
  have S : Std O A μ e r φ := by
    refine ⟨fun i hi => ?_, fun i hi j hj h => ?_, fun v hv => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rcases cs i hi with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
      · rw [c1 i h]; exact gO i h
      · rw [c2 j h]; exact H.maps _ (gO j (by omega))
      · rw [c3]; exact (p1 j h).1
    · rcases cs i hi with a | ⟨i', a, rfl⟩ | ⟨i', a, rfl⟩ <;> rcases cs j hj with b | ⟨j', b, rfl⟩ | ⟨j', b, rfl⟩
      · rw [c1 i a, c1 j b] at h; exact g2 i a j b h
      · rw [c1 i a, c2 j' b] at h; exact absurd (h ▸ g1 i a) (out j' b)
      · rw [c1 i a, c3] at h; exact absurd (h ▸ g1 i a) (p1 j' b).2.1
      · rw [c2 i' a, c1 j b] at h; exact absurd (h ▸ g1 j b) (out i' a)
      · rw [c2 i' a, c2 j' b] at h
        have := congrArg μ h
        rw [H.inv _ (gO i' (by omega)), H.inv _ (gO j' (by omega))] at this
        rw [g2 i' (by omega) j' (by omega) this]
      · rw [c2 i' a, c3] at h
        exact absurd (by rw [← h, H.inv _ (gO i' (by omega))]; exact g1 i' (by omega)) (p1 j' b).2.2
      · rw [c3, c1 j b] at h; exact absurd (h ▸ g1 j b) (p1 i' a).2.1
      · rw [c3, c2 j' b] at h
        exact absurd (by rw [h, H.inv _ (gO j' (by omega))]; exact g1 j' (by omega)) (p1 i' a).2.2
      · rw [c3, c3] at h; rw [p2 i' a j' b h]
    · by_cases h1 : v ∈ A
      · obtain ⟨i, hi, e'⟩ := g3 v h1
        exact ⟨i, by omega, by rw [c1 i hi, e']⟩
      by_cases h2 : μ v ∈ A
      · obtain ⟨i, hi, e'⟩ := g3 _ h2
        have hie : i < e := (g4 i hi).1 (by rw [e', H.inv v hv]; exact (H.mate v hv h1).symm)
        exact ⟨i + 3, by omega, by rw [c2 i hie, e', H.inv v hv]⟩
      · obtain ⟨i, hi, e'⟩ := p3 v ⟨hv, h1, h2⟩
        exact ⟨3 + e + i, by omega, by rw [c3, e']⟩
    · rcases cs i hi with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
      · rw [c1 i h]; exact ⟨fun _ => h, fun _ => g1 i h⟩
      · rw [c2 j h]; exact ⟨fun k => absurd k (out j h), fun k => by omega⟩
      · rw [c3]; exact ⟨fun k => absurd k (p1 j h).2.1, fun k => by omega⟩
    · unfold partner
      rcases cs i hi with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
      · rw [ite_eq_left h, c1 i h]
        split
        · rename_i h'; rw [c2 i h']
        · rename_i h'; rw [c1 i h]; by_contra k; exact h' ((g4 i h).1 k)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), c2 j h, H.inv _ (gO j (by omega)), Nat.add_sub_cancel, c1 j (by omega)]
      · have e1 : 3 + e + j - 3 - e = j := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), c3, p4 j h, e1]
        by_cases k : j % 2 = 0
        · rw [ite_eq_left k, ite_eq_left k, Nat.add_assoc, c3]
        · rw [ite_eq_right k, ite_eq_right k, Nat.add_sub_assoc (by omega), c3]
  refine ⟨e, r, φ, he, ?_, S⟩
  have : O = φ '' (Finset.range (3 + e + 2 * r) : Set ℕ) := by
    ext v
    constructor
    · intro hv; obtain ⟨i, hi, e'⟩ := S.surj v hv; exact ⟨i, by simpa using hi, e'⟩
    · rintro ⟨i, hi, rfl⟩; exact S.mem i (by simpa using hi)
  rw [this, Set.InjOn.ncard_image fun i hi j hj h => S.inj i (by simpa using hi) j (by simpa using hj) h, Set.ncard_coe_finset, Finset.card_range]

end UnreachedComponent
