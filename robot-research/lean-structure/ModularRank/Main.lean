import ModularRank.Ternary
import ModularRank.Lifts

/-!
# The main theorems (057zzav, 057zzaw)

Nothing is assumed in `densityInequality`, `densityTwo`, `fiveLess`, `twoChoices`, `sparseIdentities`, `signedStructure` (its last part has the hypothesis in the statement).
`primeBound`, `primeDependence` use `EqualAbs` (057zzau, section 1); `ternaryRank` uses `EqualAbs` and `SearchResult` (the search of 057zzav).
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ModularRank

open EvenBases

/-! ### 057zzav, section 2 -/

theorem densityInequality : DensityInequality := by
  intro V _ x T μ hx hT one lo
  obtain ⟨y, h1, h2, h3, -⟩ := exists_unit_pr hx
  have h := unit_of' h1 h2 h3 hT
  exact ⟨fun v hv => (row_bound h lo one hv).1.trans (row_bound h lo one hv).2, density h lo one⟩

theorem densityTwo : DensityTwo := by
  intro V _ x T hx hT lo
  obtain ⟨y, h1, h2, h3, -⟩ := exists_unit_pr hx
  have h := unit_of' h1 h2 h3 hT
  exact ⟨by have := total_eq (μ := 2) h lo; exact_mod_cast this, density_two h lo, fun v hv => ⟨card_ge h lo hv, card_eq_imp h lo hv⟩⟩

theorem fiveLess : FiveLess := by
  intro V _ x T hx hT ne lo ind
  obtain ⟨y, h1, h2, h3, -⟩ := exists_unit_pr hx
  exact card_add_five (unit_of' h1 h2 h3 hT) lo ne ind

/-! ### 057zzav, section 4 -/

theorem twoChoices : TwoChoices := by
  intro V x p q r a b c hx h
  have fl : ∀ {v w}, (orthGraph x).Adj v w → ⟪x w, x v⟫_ℝ = 0 := fun k => k.symm.2
  exact two_choices (hx.1 p) (hx.1 q) (hx.1 r) (hx.2 p q h.pq) (hx.2 p r h.pr) (fun i => x (a i)) (fun i => hx.1 _) (fun i j ij => hx.2 _ _ fun k => ij (h.inj k)) (fun i => (h.orth i).1.2)
    fun i => quadric (hx.1 (a i)) (hx.1 (b i)) (hx.1 (c i)) (h.base i).1.2 (h.base i).2.1.2 (h.base i).2.2.2 (fl (h.orth i).2.1) (fl (h.orth i).2.2)

/-! ### 057zzav, section 1, and the theorem -/

theorem signedStructure : SignedStructure := by
  intro V _ x T hx hT n31 ind dep
  obtain ⟨S, sub, ne, c, c0, hc⟩ := reduce dep
  have s := exists_signs c0 hc
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_unit_pr hx
  have hS : Bases x S := fun t ht => hT t (sub ht)
  have h := unit_of' h1 h2 h3 hS
  have n31' := (card_le_card (used_mono sub)).trans n31
  have hy : Bases y S := h.base
  obtain ⟨f, hf⟩ : ∃ f : V → ℤ, ∀ v, rel S (fun t => (c t).valMinAbs) v = 3 * f v := ⟨fun v => (s.div v).choose, fun v => (s.div v).choose_spec⟩
  refine ⟨S, sub, ne, _, s, fun v hv => ⟨pattern_of h n31' s hv, star_two h (fun v hv => two_le_signs s hv) hv⟩, ⟨f, hf, fun v hv => ?_, fun w w' => ?_⟩,
    fun eq => four_odd eq h2 h n31' ne (ind.mono sub) s⟩
  · have p := pattern_of h n31' s hv; have e := rel_plus s.unit v; rw [hf] at e
    unfold Pattern at p
    split_ifs with o
    · rw [Nat.odd_iff] at o; have : f v = 1 ∨ f v = -1 := by omega
      rcases this with k | k <;> rw [k] <;> rfl
    · rw [Nat.odd_iff] at o; have : f v = 0 := by omega
      rw [this]; rfl
  · have := identity h (by norm_num : (3 : ℤ) ≠ 0) hf w w'
    simp only [h4] at this
    rw [this]
    have t := three_sum h (by norm_num : (3 : ℤ) ≠ 0) hf
    have : ∑ v ∈ used S, f v = ∑ t ∈ S, (c t).valMinAbs := by omega
    rw [this]; push_cast; rfl

/-- **Rank over F₃ = rank over ℝ through 31 rays**, from the two search results. -/
theorem ternaryRank (eq : EqualAbs) (search : SearchResult) : TernaryRank := by
  intro V _ x T hx hT n31
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, sub, i, e⟩ := exists_basis (ZMod 3) T
    rw [← e]; exact card_le_rank sub i.real
  · obtain ⟨S, sub, i, e⟩ := exists_basis ℝ T
    rw [← e]; refine card_le_rank sub ?_
    by_contra dep
    have hS : Bases x S := fun t ht => hT t (sub ht)
    have n31' := (card_le_card (used_mono sub)).trans n31
    obtain ⟨R, sub', ne, c, s, loc, -, odd⟩ := signedStructure V x S hx hS n31' i dep
    have hR : Bases x R := fun t ht => hS t (sub' ht)
    have n31'' := (card_le_card (used_mono sub')).trans n31'
    have lo : ∀ v ∈ used R, 2 ≤ mult R v := fun v hv => by have := (loc v hv).1; unfold Pattern at this; omega
    have d := densityTwo V x R hx hR lo
    obtain ⟨p, q, r, a, b, c, l⟩ := search V x R c hx hR n31'' ne s (i.mono sub')
      (fun v hv => ⟨lo v hv, by have := (loc v hv).1; unfold Pattern at this; omega, (loc v hv).2, (d.2.2 v hv).1⟩) (odd eq) d.2.1 (fiveLess V x R hx hR ne lo (i.mono sub'))
    exact twoChoices V x p q r a b c hx l

/-! ### 057zzaw -/

theorem sparseIdentities : SparseIdentities := by
  intro V _ x T v a hx hT n31 lo supp id small
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_unit_pr hx
  have := sparse_unit (unit_of' h1 h2 h3 hT) lo n31 v supp a (fun w w' => by simp only [h4]; exact id w w') small
  unfold SignedSum at this ⊢; rwa [h3] at this

section
variable {V : Type} [DecidableEq V] {T : Finset (Finset V)}

open Lifts in
/-- The sum over all scalars, at one ray. -/
theorem local_bound {p N : ℕ} [Fact p.Prime] (pN : p = 2 * N + 1) (N2 : 2 ≤ N) {c : Finset V → ZMod p} (c0 : ∀ t ∈ T, c t ≠ 0) (hc : ∀ v, rel T c v = 0) {u : ZMod p → V → ℤ}
    (hu : ∀ l v, rel T (fun t => X (l * c t)) v = p * u l v) (v : V) :
    (mult T v = 2 → ∀ l, u l v = 0) ∧ (mult T v = 3 → 3 * ∑ l, |u l v| ≤ 4 * N ∧ (3 * ∑ l, |u l v| = 4 * N → N = 3)) ∧
    (mult T v = 4 → ∑ l, |u l v| ≤ 2 * N ∧ (N = 3 → ∑ l, |u l v| ≤ 4)) ∧ (mult T v = 5 → ∑ l, |u l v| ≤ 3 * N) := by
  have zero := hc v
  have hu := fun l => hu l v
  have nz : ∀ t ∈ T.filter (fun t => v ∈ t), c t ≠ 0 := fun t ht => c0 t (mem_filter.1 ht).1
  unfold rel at zero hu; unfold mult
  refine ⟨fun k l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨a, b, ab, e⟩ := card_eq_two.1 k
    have := hu l
    rw [e, sum_insert (by simp [ab]), sum_singleton] at this
    have b1 := bound pN (l * c a); have b2 := bound pN (l * c b)
    have p0 : (0 : ℤ) < p := by omega
    have hi : u l v < 1 := lt_of_mul_lt_mul_left (by omega : (p : ℤ) * u l v < p * 1) p0.le
    have lo : -1 < u l v := lt_of_mul_lt_mul_left (by omega : (p : ℤ) * (-1) < p * u l v) p0.le
    omega
  · obtain ⟨a, b, d, ab, ad, bd, e⟩ := card_eq_three.1 k
    rw [e] at zero nz; simp only [e] at hu
    simp only [sum_insert (show a ∉ ({b, d} : Finset (Finset V)) by simp [ab, ad]), sum_insert (show b ∉ ({d} : Finset (Finset V)) by simp [bd]), sum_singleton, ← add_assoc] at zero hu
    exact avg_three pN N2 (nz a (by simp)) zero hu
  · obtain ⟨a, b, d, f, ab, ad, af, bd, bf, df, e⟩ := card_eq_four' k
    rw [e] at zero nz; simp only [e] at hu
    simp only [sum_insert (show a ∉ ({b, d, f} : Finset (Finset V)) by simp [ab, ad, af]), sum_insert (show b ∉ ({d, f} : Finset (Finset V)) by simp [bd, bf]),
      sum_insert (show d ∉ ({f} : Finset (Finset V)) by simp [df]), sum_singleton, ← add_assoc] at zero hu
    refine ⟨avg_four pN hu, fun N3 => ?_⟩
    have p7 : p = 7 := by omega
    subst p7
    exact seven_four (nz a (by simp)) (nz b (by simp)) (nz d (by simp)) (nz f (by simp)) zero hu
  · obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (T.filter fun t => v ∈ t).card)
    have k' : ((T.filter fun t => v ∈ t).erase a).card = 4 := by rw [card_erase_of_mem ha, k]
    obtain ⟨b, d, f, g, bd, bf, bg, df, dg, fg, e'⟩ := card_eq_four' k'
    have na : a ∉ ({b, d, f, g} : Finset (Finset V)) := e' ▸ notMem_erase a _
    have e : (T.filter fun t => v ∈ t) = insert a {b, d, f, g} := by rw [← e', insert_erase ha]
    rw [e] at nz; simp only [e] at hu
    simp only [sum_insert na, sum_insert (show b ∉ ({d, f, g} : Finset (Finset V)) by simp [bd, bf, bg]), sum_insert (show d ∉ ({f, g} : Finset (Finset V)) by simp [df, dg]),
      sum_insert (show f ∉ ({g} : Finset (Finset V)) by simp [fg]), sum_singleton, ← add_assoc] at hu
    exact avg_five pN N2 (nz a (by simp)) (nz b (by simp)) (nz d (by simp)) (nz f (by simp)) (nz g (by simp)) hu
where
  card_eq_four' {α : Type} [DecidableEq α] {s : Finset α} (h : s.card = 4) : ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < s.card)
    obtain ⟨b, c, d, bc, bd, cd, e⟩ := card_eq_three.1 (by rw [card_erase_of_mem ha, h] : (s.erase a).card = 3)
    have na : a ∉ ({b, c, d} : Finset α) := e ▸ notMem_erase a s
    simp only [mem_insert, mem_singleton, not_or] at na
    exact ⟨a, b, c, d, na.1, na.2.1, na.2.2, bc, bd, cd, by rw [← e, insert_erase ha]⟩

end

open Lifts in
/-- **(4) of 057zzaw.** -/
theorem primeBound (eq : EqualAbs) : PrimeBound := by
  intro V _ x T p hp p5 hx hT n31 ind c ne c0 hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, pN⟩ : ∃ N, p = 2 * N + 1 := by
    rcases hp.eq_two_or_odd with k | k
    · omega
    · exact ⟨p / 2, by omega⟩
  have N2 : 2 ≤ N := by omega
  have p0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨y, h1, h2, h3, -⟩ := exists_unit_pr hx
  have h := unit_of' h1 h2 h3 hT
  have lo := two_le c0 hc
  have ran : ∀ v ∈ used T, 2 ≤ mult T v ∧ mult T v ≤ 5 := fun v hv => ⟨lo v hv, by have := star_two h lo hv; omega⟩
  refine ⟨ran, ?_⟩
  -- the lifted relations
  have dv : ∀ l v, (p : ℤ) ∣ rel T (fun t => X (l * c t)) v := fun l v => by
    refine (CharP.intCast_eq_zero_iff (ZMod p) p _).1 ?_
    have : ((rel T (fun t => X (l * c t)) v : ℤ) : ZMod p) = l * rel T c v := by
      unfold rel; rw [mul_sum, Int.cast_sum]; exact sum_congr rfl fun t _ => ZMod.coe_valMinAbs _
    rw [this, hc, mul_zero]
  choose u hu using dv
  have L := fun v => local_bound pN N2 c0 hc hu v
  -- (3): every scalar gives at least six
  have six : ∀ l : ZMod p, l ≠ 0 → 6 ≤ ∑ v ∈ used T, |u l v| := fun l l0 => by
    by_contra k
    have sm : ∑ v ∈ used T, |u l v| ≤ 5 := by omega
    have id := identity h p0 (hu l)
    have tr := three_sum h p0 (hu l)
    have p3 : p ≠ 3 := by omega
    have cop : IsCoprime (p : ℤ) 3 := by exact_mod_cast Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Nat.prime_three).2 p3)
    obtain ⟨a, ha⟩ := cop.dvd_of_dvd_mul_left (Dvd.intro _ tr)
    refine descent eq h2 h.base n31 ne ind (fun t ht d => ?_) (hu l) (sparse_unit h lo n31 (u l) (fun w hw => ?_) a (fun w w' => ?_) sm)
    · have := (CharP.intCast_eq_zero_iff (ZMod p) p _).2 d
      rw [ZMod.coe_valMinAbs] at this
      exact mul_ne_zero l0 (c0 t ht) this
    · by_cases k : w ∈ used T
      · have := (ran w k).1
        by_contra n; exact hw ((L w).1 (by omega) l)
      · have := hu l w; rw [rel_unused _ k] at this
        exact absurd ((mul_eq_zero.1 this.symm).resolve_left p0) hw
    · rw [id, ha]; push_cast
      have : (p : ℝ) ≠ 0 := by exact_mod_cast p0
      field_simp
  -- the sum over all scalars
  have low : (6 : ℤ) * (2 * N) ≤ ∑ v ∈ used T, ∑ l, |u l v| := by
    rw [sum_comm]
    have : ∑ l ∈ univ.erase (0 : ZMod p), (6 : ℤ) ≤ ∑ l ∈ univ.erase (0 : ZMod p), ∑ v ∈ used T, |u l v| := sum_le_sum fun l hl => six l (mem_erase.1 hl).1
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
    refine le_trans (le_of_eq ?_) (this.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => sum_nonneg fun v _ => abs_nonneg _))
    rw [pN]; simp; ring
  have g : ∀ m, ((numOf m T : ℕ) : ℤ) = ∑ v ∈ used T, if mult T v = m then 1 else 0 := fun m => by rw [numOf, card_filter]; push_cast; rfl
  have wt : ∀ v ∈ used T, 3 * ∑ l, |u l v| ≤ N * (4 * (if mult T v = 3 then 1 else 0) + 6 * (if mult T v = 4 then 1 else 0) + 9 * (if mult T v = 5 then 1 else 0)) := fun v hv => by
    obtain ⟨l2, l3, l4, l5⟩ := L v
    have := ran v hv
    have : mult T v = 2 ∨ mult T v = 3 ∨ mult T v = 4 ∨ mult T v = 5 := by omega
    rcases this with k | k | k | k <;> rw [k]
    · simp [l2 k]
    · have := (l3 k).1; simp; linarith
    · have := (l4 k).1; simp; linarith
    · have := l5 k; simp; linarith
  have tot : ∑ v ∈ used T, (N : ℤ) * (4 * (if mult T v = 3 then 1 else 0) + 6 * (if mult T v = 4 then 1 else 0) + 9 * (if mult T v = 5 then 1 else 0)) =
      N * (4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T) := by
    rw [g, g, g, ← mul_sum, sum_add_distrib, sum_add_distrib, mul_sum, mul_sum, mul_sum]
  have up := sum_le_sum wt
  rw [tot, ← mul_sum] at up
  have N0 : (0 : ℤ) < N := by omega
  have main : (36 : ℤ) ≤ 4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T := le_of_mul_le_mul_left (by linarith : (N : ℤ) * 36 ≤ N * _) N0
  refine ⟨by exact_mod_cast main, fun e => ?_⟩
  -- equality at every ray
  have e' : (4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T : ℤ) = 36 := by exact_mod_cast e
  have all := (sum_eq_sum_iff_of_le wt).1 (by rw [tot, ← mul_sum, e']; rw [e'] at up; linarith)
  by_cases h0 : numOf 3 T = 0
  · exact Or.inl h0
  obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
  rw [mem_filter] at hv
  have ev := all v hv.1
  have N3 := ((L v).2.1 hv.2).2 (by rw [ev, hv.2]; simp; ring)
  refine Or.inr ⟨?_, by omega⟩
  by_contra k0
  obtain ⟨w, hw⟩ := card_pos.1 (Nat.pos_of_ne_zero k0)
  rw [mem_filter] at hw
  have ew := all w hw.1
  have := ((L w).2.2.1 hw.2).2 N3
  rw [hw.2, N3] at ew; simp at ew; omega

theorem primeDependence (eq : EqualAbs) : PrimeDependence := by
  intro V _ x T p hp p5 hx hT n31 ind dep
  obtain ⟨S, sub, ne, c, c0, hc⟩ := reduce dep
  obtain ⟨a, b, -⟩ := primeBound eq V x S p hp p5 hx (fun t ht => hT t (sub ht)) ((card_le_card (used_mono sub)).trans n31) (ind.mono sub) c ne c0 hc
  exact ⟨S, sub, ne, a, b⟩

end ModularRank
