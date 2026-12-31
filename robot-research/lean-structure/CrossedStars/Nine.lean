import CrossedStars.Equality

/-!
# Nine of the twelve bases: at most 24 pairs in contact (056bp47, end of section 1)

READ THIS.  No hypothesis from a computer.  `nine_of_twelve`: at most 24 pairs of disjoint bases in contact among any nine of the twelve; `nine_sub`: the same for nine bases in any order.  With `a, b, c, d` wings
and `h, j` of the first two bases, the number is at most `ab + cd + h(c+d) + j(a+b) + P(a,c) + P(a,d) + P(b,c) + P(b,d)` (`count`), and `best` is a check of all 576 cases.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

variable {V : Type} {x : V → E} {e : Fin 12 → Fin 3 → V}

/-- The six kinds of bases: `H X Y`, `H C D`, and the wings at `X`, `Y`, `C`, `D`. -/
def ty : Fin 12 → Fin 6 := ![0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5]

/-- The largest number of contacts of `a` wings at `X` or `Y` with `b` at `C` or `D`: this is `min (2a) (2b) (a+b-1)` for `a ≤ 3`, `b ≤ 2`, `a, b > 0`. -/
def cap (a b : ℕ) : ℕ := if a = 2 ∧ b = 2 then 3 else min (a * b) (2 * b)
theorem cap_eq : ∀ a : Fin 4, ∀ b : Fin 3, cap a b = if a.1 = 0 ∨ b.1 = 0 then 0 else min (2 * a.1) (min (2 * b.1) (a.1 + b.1 - 1)) := by decide

/-- The bound for two kinds. -/
def bnd (n : Fin 6 → ℕ) (u v : Fin 6) : ℕ :=
  if v ≤ u ∨ (u, v) ∈ ({(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)} : Finset (Fin 6 × Fin 6)) then 0 else if (2 ≤ u ∧ u < 4) ∧ 4 ≤ v then cap (n u) (n v) else n u * n v

set_option maxRecDepth 10000 in
/-- **The maximum is 24.** -/
theorem best : ∀ (h j : Fin 2) (a b : Fin 4) (c d : Fin 3), h.1 + j.1 + a.1 + b.1 + c.1 + d.1 = 9 → ∑ u, ∑ v, bnd ![h.1, j.1, a.1, b.1, c.1, d.1] u v ≤ 24 := by decide +kernel

/-- Bases of these kinds have a common ray. -/
theorem shared (h : Crossed x e) {i j : Fin 12} (ij : i < j) (t : ty j ≤ ty i ∨ (ty i, ty j) ∈ ({(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)} : Finset (Fin 6 × Fin 6))) : Share e i j := by
  have c : ∀ i j : Fin 12, i < j → (ty j ≤ ty i ∨ (ty i, ty j) ∈ ({(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)} : Finset (Fin 6 × Fin 6))) →
      (i = 0 ∧ j = 1) ∨ (∃ k, j = wing k ∧ i = home (star k)) ∨ ∃ k l, i = wing k ∧ j = wing l ∧ star k = star l := by decide
  rcases c i j ij t with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, l, rfl, rfl, s⟩
  · exact ⟨0, 0, h.hub.symm⟩
  · exact ⟨spot (star k), 0, by rw [h.mid, centre_eq]⟩
  · exact ⟨0, 0, by rw [h.mid, h.mid, s]⟩

/-- **Two wings on different sides are in contact through their leaves only.** -/
theorem touch_of (h : Crossed x e) {i j : Fin 10} (k : home (star i) ≠ home (star j)) (t : ¬Marked x e (wing i) (wing j)) : Touch x e i j := by
  have far : ∀ (j : Fin 10) (k : Fin 4) (b : Fin 2), home k ≠ home (star j) → ⟪x (centre e k), x (leaf e j b)⟫_ℝ ≠ 0 := fun j k b kj z => by
    refine h.leaf_ne_hub j b (normal h.bases.rays (p := centre e k) (q := centre e (star j)) (fun t => kj (by rw [h.centre_inj t])) z (h.centre_leaf j b) ?_ ?_) <;>
    · rw [real_inner_comm]; exact h.hub_centre _
  unfold Marked at t; push Not at t
  obtain ⟨-, a, b, z⟩ := t
  revert z
  refine Fin.cases (Fin.cases (fun z => ?_) (fun b z => ?_) b) (fun a => Fin.cases (fun z => ?_) (fun b z => ⟨a, b, z⟩) b) a
  · rw [h.mid, h.mid] at z; exact absurd z (h.not_across k)
  · rw [h.mid] at z; exact absurd z (far _ _ _ k)
  · rw [h.mid, real_inner_comm] at z; exact absurd z (far _ _ _ k.symm)

/-- The contacts of a block, for any wings. -/
theorem Frame.block_le {U : E ≃ₗᵢ[ℝ] E} {c d : ℝ} {z : Fin 10 → ℝ} {s : Fin 10 → Fin 2} (h : Crossed x e) (F : Frame x e U c d z s) {k l : Fin 4} (hk : k < 2) (hl : 2 ≤ l) {A B : Finset (Fin 10)} (hA : A ⊆ at_ k)
    (hB : B ⊆ at_ l) [DecidablePred fun p : Fin 10 × Fin 10 => Touch x e p.1 p.2] : ((A ×ˢ B).filter fun p => Touch x e p.1 p.2).card ≤ cap A.card B.card := by
  have e0 : eps k l ≠ 0 := by unfold eps; split_ifs <;> norm_num
  have p := (F.step_pos k l).2
  have a1 : (A.image z).card = A.card := card_image_of_injOn fun i hi j hj t => F.log_inj h ((mem_at.1 (hA hi)).trans (mem_at.1 (hA hj)).symm) t
  have b1 : (B.image fun j => eps k l * z j).card = B.card := card_image_of_injOn fun i hi j hj t => F.log_inj h ((mem_at.1 (hB hi)).trans (mem_at.1 (hB hj)).symm) (mul_left_cancel₀ e0 t)
  rw [F.block h hk hl hA hB, ← a1, ← b1]
  have w := count_le (A.image z) (B.image fun j => eps k l * z j) p
  unfold cap
  split_ifs with t
  · exact two_two p t.1.le t.2
  · exact le_min w.2 w.1

/-- **The count for any set of the twelve bases.** -/
theorem count (h : Crossed x e) (I : Finset (Fin 12)) : ((touching x e).filter fun p => p.1 ∈ I ∧ p.2 ∈ I).card ≤ ∑ u, ∑ v, bnd (fun u => (I.filter fun i => ty i = u).card) u v := by
  classical
  obtain ⟨U, c, d, z, s, F⟩ := exists_frame h
  rw [card_eq_sum_card_fiberwise (f := fun p => (ty p.1, ty p.2)) (t := univ) fun _ _ => mem_univ _, ← univ_product_univ, sum_product]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have mem : ∀ p, p ∈ (((touching x e).filter fun p => p.1 ∈ I ∧ p.2 ∈ I).filter fun p => (ty p.1, ty p.2) = (u, v)) → p.1 < p.2 ∧ ¬Marked x e p.1 p.2 ∧ (p.1 ∈ I ∧ ty p.1 = u) ∧ p.2 ∈ I ∧ ty p.2 = v := fun p hp => by
    obtain ⟨hp, t⟩ := mem_filter.1 hp; obtain ⟨hp, a, b⟩ := mem_filter.1 hp; obtain ⟨-, l, m⟩ := mem_filter.1 hp
    exact ⟨l, m, ⟨a, (Prod.ext_iff.1 t).1⟩, b, (Prod.ext_iff.1 t).2⟩
  unfold bnd
  split_ifs with h1 h2
  · rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨l, m, ⟨-, rfl⟩, -, rfl⟩ := mem p hp
    exact m (.inl (shared h l h1))
  · -- a block
    have split : ∀ u : Fin 6, 2 ≤ u → ∃ k : Fin 4, (∀ i, ty i = u → ∃ j, wing j = i ∧ star j = k) ∧ (∀ j, star j = k → ty (wing j) = u) ∧ (u < 4 → k < 2) ∧ (4 ≤ u → 2 ≤ k) := by decide
    obtain ⟨k, k1, k2, k3, -⟩ := split u h2.1.1; obtain ⟨l, l1, l2, -, l4⟩ := split v (le_trans (by decide) h2.2)
    have num : ∀ {u : Fin 6} {k : Fin 4}, (∀ i, ty i = u → ∃ j, wing j = i ∧ star j = k) → (∀ j, star j = k → ty (wing j) = u) → ((at_ k).filter fun j => wing j ∈ I).card = (I.filter fun i => ty i = u).card := fun {u k} g g' => by
      rw [← card_image_of_injective _ wing_inj]; congr 1; ext i
      simp only [mem_image, mem_filter, mem_at]
      constructor
      · rintro ⟨j, ⟨a, b⟩, rfl⟩; exact ⟨b, g' j a⟩
      · rintro ⟨a, b⟩; obtain ⟨j, rfl, c⟩ := g i b; exact ⟨j, ⟨c, a⟩, rfl⟩
    have kl : ∀ k l : Fin 4, k < 2 → 2 ≤ l → home k ≠ home l := by decide
    show _ ≤ cap (I.filter fun i => ty i = u).card (I.filter fun i => ty i = v).card
    rw [← num k1 k2, ← num l1 l2]
    refine le_trans ?_ (F.block_le h (k3 h2.1.2) (l4 h2.2) (filter_subset _ _) (filter_subset _ _))
    rw [← card_image_of_injective (((at_ k).filter fun j => wing j ∈ I) ×ˢ ((at_ l).filter fun j => wing j ∈ I) |>.filter fun p => Touch x e p.1 p.2) (Prod.map_injective.2 ⟨wing_inj, wing_inj⟩)]
    refine card_le_card fun p hp => ?_
    obtain ⟨p1, p2⟩ := p
    obtain ⟨-, m, ⟨a, a'⟩, b, b'⟩ := mem _ hp
    dsimp only at m a a' b b'
    obtain ⟨i, rfl, hi⟩ := k1 p1 a'; obtain ⟨j, rfl, hj⟩ := l1 p2 b'
    refine mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_at.2 hi, a⟩, mem_filter.2 ⟨mem_at.2 hj, b⟩⟩, touch_of h ?_ m⟩, rfl⟩
    rw [hi, hj]; exact kl k l (k3 h2.1.2) (l4 h2.2)
  · rw [← card_product]
    refine card_le_card fun p hp => ?_
    obtain ⟨-, -, a, b⟩ := mem p hp
    exact mem_product.2 ⟨mem_filter.2 a, mem_filter.2 b⟩

/-- **At most 24 pairs in contact among nine of the twelve bases.** -/
theorem nine_of_twelve (h : Crossed x e) {I : Finset (Fin 12)} (hI : I.card = 9) : ((touching x e).filter fun p => p.1 ∈ I ∧ p.2 ∈ I).card ≤ 24 := by
  refine (count h I).trans ?_
  set n : Fin 6 → ℕ := fun u => (I.filter fun i => ty i = u).card with hn
  have le : ∀ u, n u ≤ ![1, 1, 3, 3, 2, 2] u := fun u => (card_le_card (filter_subset_filter _ (subset_univ I))).trans (by revert u; decide)
  have sum : ∑ u, n u = 9 := by rw [← hI]; exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  rw [Fin.sum_univ_six] at sum
  have b := best ⟨n 0, Nat.lt_succ_iff.2 (le 0)⟩ ⟨n 1, Nat.lt_succ_iff.2 (le 1)⟩ ⟨n 2, Nat.lt_succ_iff.2 (le 2)⟩ ⟨n 3, Nat.lt_succ_iff.2 (le 3)⟩ ⟨n 4, Nat.lt_succ_iff.2 (le 4)⟩ ⟨n 5, Nat.lt_succ_iff.2 (le 5)⟩ sum
  have : n = ![n 0, n 1, n 2, n 3, n 4, n 5] := by ext i; fin_cases i <;> rfl
  rw [this]; exact b

theorem marked_comm {n : ℕ} {e : Fin n → Fin 3 → V} {i j : Fin n} (h : Marked x e i j) : Marked x e j i :=
  h.imp (fun ⟨a, b, t⟩ => ⟨b, a, t.symm⟩) fun t a b => by rw [real_inner_comm]; exact t b a

/-- **The same for nine of the bases in any order.** -/
theorem nine_sub (h : Crossed x e) {f : Fin 9 → Fin 12} (hf : Function.Injective f) : (touching x fun i => e (f i)).card ≤ 24 := by
  classical
  refine le_trans ?_ (nine_of_twelve h (I := univ.image f) (by rw [card_image_of_injective _ hf]; rfl))
  refine card_le_card_of_injOn (fun p => if f p.1 < f p.2 then (f p.1, f p.2) else (f p.2, f p.1)) (fun p hp => ?_) fun p hp q hq t => ?_
  · obtain ⟨-, l, m⟩ := mem_filter.1 hp
    have ne : f p.1 ≠ f p.2 := fun k => l.ne (hf k)
    have i1 : f p.1 ∈ univ.image f := mem_image_of_mem _ (mem_univ _); have i2 : f p.2 ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    show (if f p.1 < f p.2 then (f p.1, f p.2) else (f p.2, f p.1)) ∈ _
    split_ifs with k
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, k, m⟩, i1, i2⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 k) ne.symm, fun t => m (marked_comm t)⟩, i2, i1⟩
  · have hp := (mem_filter.1 hp).2.1; have hq := (mem_filter.1 hq).2.1
    dsimp only at t
    split_ifs at t <;> injection t with t1 t2 <;> have t1 := hf t1 <;> have t2 := hf t2
    · exact Prod.ext t1 t2
    · rw [t1, t2] at hp; exact absurd hq hp.asymm
    · rw [t1, t2] at hp; exact absurd hq hp.asymm
    · exact Prod.ext t2 t1

end CrossedStars
