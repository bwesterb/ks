import TwoRings.Simple

/-!
# Points of degree two are suppressed

`obstructed_false`: the theorem of `Simple.lean` for multigraphs with points of degree two.  Points of degree two are replaced by a link
between their two neighbours, one after the other (section 2 of the text, first paragraph).
-/

open Classical Finset

namespace TwoRings

variable {W : Type*}

/-- A multigraph `S` without loops, all degrees at least two and at least seven points of degree three or more, **no two disjoint
cores**; a core avoids any one point, and any two points `y`, `z` such that `z` has degree at least 4, and `y` too or `L y z`.  The
relation `L` contains all links and may be continued through points of degree two. -/
structure Obstructed (μ : W → W → ℕ) (L : W → W → Prop) (S : Finset W) : Prop where
  symm : ∀ a b, μ a b = μ b a
  loop : ∀ a, μ a a = 0
  two : ∀ v ∈ S, 2 ≤ deg μ S v
  seven : 7 ≤ {v ∈ S | 3 ≤ deg μ S v}.card
  meet : ∀ X ⊆ S, ∀ Y ⊆ S, IsCore μ X → IsCore μ Y → ¬Disjoint X Y
  one : ∀ y ∈ S, ∃ X ⊆ S, IsCore μ X ∧ y ∉ X
  avoid : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → 4 ≤ deg μ S z → (4 ≤ deg μ S y ∨ L y z) → ∃ X ⊆ S, IsCore μ X ∧ y ∉ X ∧ z ∉ X
  link : ∀ y ∈ S, ∀ z ∈ S, 1 ≤ μ y z → L y z
  chain : ∀ y ∈ S, ∀ v ∈ S, ∀ z ∈ S, deg μ S v = 2 → L y v → L v z → L y z

variable {μ : W → W → ℕ} {L : W → W → Prop} {S X : Finset W} {a b v w : W}

/-- One more link between `a` and `b`. -/
noncomputable def addLink (μ : W → W → ℕ) (a b x y : W) : ℕ := μ x y + if x = a ∧ y = b ∨ x = b ∧ y = a then 1 else 0

theorem deg_addLink (hab : a ≠ b) (x : W) :
    deg (addLink μ a b) X x = deg μ X x + (if x = a ∧ b ∈ X then 1 else 0) + if x = b ∧ a ∈ X then 1 else 0 := by
  have h : ∀ y ∈ X, addLink μ a b x y = μ x y + ((if y = b then (if x = a then 1 else 0) else 0) +
      if y = a then (if x = b then 1 else 0) else 0) := fun y _ => by
    unfold addLink
    by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : y = a <;> by_cases h4 : y = b <;> simp_all
  unfold deg
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', ← add_assoc]
  congr 1
  · congr 1
    by_cases h1 : x = a <;> by_cases h2 : b ∈ X <;> simp [h1, h2]
  · by_cases h1 : x = b <;> by_cases h2 : a ∈ X <;> simp [h1, h2]

namespace Obstructed

/-- There is no double link. -/
theorem no_double (T : Obstructed μ L S) {u v : W} (hu : u ∈ S) (hv : v ∈ S) : μ u v ≤ 1 := by
  by_contra h2
  push Not at h2
  have huv : u ≠ v := by rintro rfl; rw [T.loop] at h2; omega
  have hsub : ({u, v} : Finset W) ⊆ S := by simp [insert_subset_iff, hu, hv]
  have c : IsCore μ {u, v} := by
    refine ⟨⟨u, by simp⟩, fun w hw => ?_⟩
    simp only [mem_insert, mem_singleton] at hw
    unfold deg
    rw [sum_insert (by simpa using huv), sum_singleton]
    rcases hw with rfl | rfl
    · omega
    · rw [T.symm w u]; omega
  have key : ∀ X ⊆ S, IsCore μ X → u ∉ X → v ∉ X → False := fun X hX cX h1 h3 =>
    T.meet _ hsub X hX c cX (disjoint_left.2 fun w hw => by
      simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
  -- a point of degree at most three with a double link to an avoided point is avoided
  have low : ∀ p ∈ S, ∀ q ∈ S, 2 ≤ μ p q → deg μ S p ≤ 3 → ∀ X ⊆ S, IsCore μ X → q ∉ X → p ∉ X := by
    intro p _ q hq h h3 X hX cX hqX hpX
    have := cX.two p hpX
    have := deg_mono (μ := μ) (subset_erase.2 ⟨hX, hqX⟩) p
    have := deg_erase (μ := μ) hq p
    omega
  by_cases u4 : deg μ S u ≤ 3
  · obtain ⟨X, hX, cX, h⟩ := T.one v hv
    exact key X hX cX (low u hu v hv h2 u4 X hX cX h) h
  by_cases v4 : deg μ S v ≤ 3
  · obtain ⟨X, hX, cX, h⟩ := T.one u hu
    exact key X hX cX h (low v hv u hu (by rw [T.symm]; exact h2) v4 X hX cX h)
  obtain ⟨X, hX, cX, h, h'⟩ := T.avoid u hu v hv huv (by omega) (.inl (by omega))
  exact key X hX cX h h'

/-- **Suppressing a point of degree two.** -/
theorem suppress (T : Obstructed μ L S) {v : W} (hv : v ∈ S) (h2 : deg μ S v = 2) :
    ∃ μ' : W → W → ℕ, Obstructed μ' L (S.erase v) := by
  obtain ⟨a, haS, va⟩ := exists_of_deg (μ := μ) (X := S) (v := v) (by omega)
  have e1 := deg_erase (μ := μ) haS v
  have va1 := T.no_double hv haS
  obtain ⟨b, hb, vb⟩ := exists_of_deg (μ := μ) (X := S.erase a) (v := v) (by omega)
  have hbS := mem_of_mem_erase hb
  have hab : a ≠ b := (ne_of_mem_erase hb).symm
  have vb1 := T.no_double hv hbS
  have e2 := deg_erase (μ := μ) hb v
  have av : a ≠ v := by rintro rfl; rw [T.loop] at va; omega
  have bv : b ≠ v := by rintro rfl; rw [T.loop] at vb; omega
  have ha' : a ∈ S.erase v := mem_erase.2 ⟨av, haS⟩
  have hb' : b ∈ S.erase v := mem_erase.2 ⟨bv, hbS⟩
  have other : ∀ x ∈ S, x ≠ a → x ≠ b → μ v x = 0 := fun x hx h1 h3 => by
    have := le_deg (μ := μ) (mem_erase.2 ⟨h3, mem_erase.2 ⟨h1, hx⟩⟩) v
    omega
  have dv : ∀ x ∈ S, μ x v = (if x = a then 1 else 0) + if x = b then 1 else 0 := fun x hx => by
    rw [T.symm]
    by_cases h1 : x = a
    · subst h1; simp [hab]; omega
    · by_cases h3 : x = b
      · subst h3; simp [h1]; omega
      · simp [h1, h3, other x hx h1 h3]
  -- degrees do not change
  have dg : ∀ x ∈ S, deg (addLink μ a b) (S.erase v) x = deg μ S x := fun x hx => by
    rw [deg_addLink hab, ← deg_erase (μ := μ) hv x, dv x hx]
    simp only [ha', hb', and_true]; ring
  -- cores of the new graph give cores of the old one, with `v` only if `a` is in them
  have up : ∀ X ⊆ S.erase v, IsCore (addLink μ a b) X → ∃ Y ⊆ S, IsCore μ Y ∧ (∀ w ∈ Y, w ∈ X ∨ w = v ∧ a ∈ X) := by
    intro X hX cX
    have vX : v ∉ X := fun h => (mem_erase.1 (hX h)).1 rfl
    have XS := hX.trans (erase_subset _ _)
    by_cases h : a ∈ X ∧ b ∈ X
    · refine ⟨insert v X, insert_subset hv XS, ⟨⟨v, mem_insert_self _ _⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
      · rcases mem_insert.1 hw with rfl | hw
        · exact two_le_deg (mem_insert_of_mem h.1) (mem_insert_of_mem h.2) hab va vb
        · have := cX.two w hw
          rw [deg_addLink hab] at this
          rw [deg_insert vX, dv w (XS hw)]
          simp only [h.1, h.2, and_true] at this
          omega
      · rcases mem_insert.1 hw with rfl | hw
        exacts [.inr ⟨rfl, h.1⟩, .inl hw]
    · refine ⟨X, XS, ⟨cX.nonempty, fun w hw => ?_⟩, fun w hw => .inl hw⟩
      have := cX.two w hw
      rw [deg_addLink hab] at this
      have n1 : ¬(w = a ∧ b ∈ X) := fun k => h ⟨k.1 ▸ hw, k.2⟩
      have n2 : ¬(w = b ∧ a ∈ X) := fun k => h ⟨k.2, k.1 ▸ hw⟩
      simpa only [n1, n2, ite_false, add_zero] using this
  -- and the other way round
  have down : ∀ X ⊆ S, IsCore μ X → ∃ Y ⊆ S.erase v, IsCore (addLink μ a b) Y ∧ Y ⊆ X := by
    intro X hX cX
    by_cases vX : v ∈ X
    · have dX := cX.two v vX
      have hin : ∀ p q, p ∈ S → q ∈ S → p ≠ q → 1 ≤ μ v p → 1 ≤ μ v q → p ∈ X := fun p q hp hq hpq h1 h3 => by
        by_contra hn
        have := deg_mono (μ := μ) (subset_erase.2 ⟨hX, hn⟩) v
        have := deg_erase (μ := μ) hp v
        omega
      have aX := hin a b haS hbS hab va vb
      have bX := hin b a hbS haS hab.symm vb va
      refine ⟨X.erase v, erase_subset_erase _ hX, ⟨⟨a, mem_erase.2 ⟨av, aX⟩⟩, fun w hw => ?_⟩, erase_subset _ _⟩
      have hwX := mem_of_mem_erase hw
      rw [deg_addLink hab]
      have := cX.two w hwX
      rw [← deg_erase vX w, dv w (hX hwX)] at this
      simp only [mem_erase.2 ⟨av, aX⟩, mem_erase.2 ⟨bv, bX⟩, and_true]
      omega
    · refine ⟨X, subset_erase.2 ⟨hX, vX⟩, ⟨cX.nonempty, fun w hw => ?_⟩, Subset.rfl⟩
      have := cX.two w hw
      rw [deg_addLink hab]
      omega
  have mS : ∀ {x}, x ∈ S.erase v → x ∈ S := fun h => mem_of_mem_erase h
  refine ⟨addLink μ a b, ⟨fun x y => ?_, fun x => ?_, fun x hx => ?_, ?_, fun X hX Y hY cX cY hd => ?_, fun y hy => ?_,
    fun y hy z hz hyz h4 h => ?_, fun y hy z hz h => ?_, fun y hy w hw z hz h => ?_⟩⟩
  · unfold addLink; rw [T.symm x y]; simp only [show (x = a ∧ y = b ∨ x = b ∧ y = a) ↔ (y = a ∧ x = b ∨ y = b ∧ x = a) by tauto]
  · unfold addLink; rw [T.loop, ite_eq_right]; rintro (h | h)
    · exact hab (h.1.symm.trans h.2)
    · exact hab (h.2.symm.trans h.1)
  · rw [dg x (mS hx)]; exact T.two x (mS hx)
  · refine T.seven.trans (card_le_card fun x hx => ?_)
    rw [mem_filter] at hx
    refine mem_filter.2 ⟨mem_erase.2 ⟨?_, hx.1⟩, by rw [dg x hx.1]; exact hx.2⟩
    rintro rfl; omega
  · obtain ⟨X', hX', cX', k1⟩ := up X hX cX
    obtain ⟨Y', hY', cY', k2⟩ := up Y hY cY
    refine T.meet X' hX' Y' hY' cX' cY' (disjoint_left.2 fun w h1 h3 => ?_)
    have nv : ∀ {Z : Finset W}, Z ⊆ S.erase v → v ∉ Z := fun hZ h => (mem_erase.1 (hZ h)).1 rfl
    rcases k1 w h1 with h1 | ⟨rfl, h1⟩
    · rcases k2 w h3 with h3 | ⟨rfl, -⟩
      exacts [disjoint_left.1 hd h1 h3, nv hX h1]
    · rcases k2 w h3 with h3 | ⟨-, h3⟩
      exacts [nv hY h3, disjoint_left.1 hd h1 h3]
  · obtain ⟨X, hX, cX, h⟩ := T.one y (mS hy)
    obtain ⟨Y, hY, cY, hYX⟩ := down X hX cX
    exact ⟨Y, hY, cY, fun k => h (hYX k)⟩
  · rw [dg z (mS hz)] at h4
    rw [dg y (mS hy)] at h
    obtain ⟨X, hX, cX, h, h'⟩ := T.avoid y (mS hy) z (mS hz) hyz h4 h
    obtain ⟨Y, hY, cY, hYX⟩ := down X hX cX
    exact ⟨Y, hY, cY, fun k => h (hYX k), fun k => h' (hYX k)⟩
  · by_cases h0 : 1 ≤ μ y z
    · exact T.link y (mS hy) z (mS hz) h0
    · unfold addLink at h
      have : y = a ∧ z = b ∨ y = b ∧ z = a := by
        by_contra hn; rw [ite_eq_right hn] at h; omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact T.chain _ haS v hv _ hbS h2 (T.link _ haS v hv (by rw [T.symm]; exact va)) (T.link v hv _ hbS vb)
      · exact T.chain _ hbS v hv _ haS h2 (T.link _ hbS v hv (by rw [T.symm]; exact vb)) (T.link v hv _ haS va)
  · rw [dg w (mS hw)] at h
    exact T.chain y (mS hy) w (mS hw) z (mS hz) h

/-- **There is no such multigraph.** -/
theorem absurd {μ : W → W → ℕ} {S : Finset W} (T : Obstructed μ L S) : False := by
  induction hn : S.card using Nat.strong_induction_on generalizing S μ with
  | _ n ih =>
    by_cases h : ∃ v ∈ S, deg μ S v = 2
    · obtain ⟨v, hv, h2⟩ := h
      obtain ⟨μ', T'⟩ := T.suppress hv h2
      exact ih _ (by rw [← hn]; exact card_lt_card (erase_ssubset hv)) T' rfl
    · push Not at h
      have h3 : ∀ v ∈ S, 3 ≤ deg μ S v := fun v hv => by have := T.two v hv; have := h v hv; omega
      -- outside `S` the table is without meaning: make it 0
      let μ₀ : W → W → ℕ := fun a b => if a ∈ S ∧ b ∈ S then μ a b else 0
      have e : ∀ X ⊆ S, ∀ v ∈ S, deg μ₀ X v = deg μ X v := fun X hX v hv =>
        sum_congr rfl fun u hu => by simp only [μ₀]; rw [ite_eq_left ⟨hv, hX hu⟩]
      have ce : ∀ X ⊆ S, (IsCore μ₀ X ↔ IsCore μ X) := fun X hX =>
        ⟨fun c => ⟨c.nonempty, fun v hv => by rw [← e X hX v (hX hv)]; exact c.two v hv⟩,
          fun c => ⟨c.nonempty, fun v hv => by rw [e X hX v (hX hv)]; exact c.two v hv⟩⟩
      refine Tight.absurd (μ := μ₀) (S := S) ⟨fun a b => ?_, fun a => ?_, fun a b => ?_, fun v hv => ?_, ?_, fun X hX Y hY cX cY => ?_,
        fun y hy z hz hyz h4 h => ?_⟩
      · simp only [μ₀]; rw [T.symm a b]; simp only [and_comm]
      · simp [μ₀, T.loop]
      · simp only [μ₀]; split_ifs with k
        exacts [T.no_double k.1 k.2, Nat.zero_le _]
      · rw [e S Subset.rfl v hv]; exact h3 v hv
      · exact T.seven.trans (card_filter_le _ _)
      · exact T.meet X hX Y hY ((ce X hX).1 cX) ((ce Y hY).1 cY)
      · rw [e S Subset.rfl z hz] at h4
        rw [e S Subset.rfl y hy] at h
        obtain ⟨X, hX, cX, k⟩ := T.avoid y hy z hz hyz h4 (h.imp_right fun k => T.link y hy z hz (by
          simpa only [μ₀, hy, hz, and_self, ite_true] using k))
        exact ⟨X, hX, (ce X hX).2 cX, k⟩

end Obstructed

end TwoRings
