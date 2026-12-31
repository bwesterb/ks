import ThreeTerminals.Reduce
import ThreeTerminals.Rigid
import ThreeTerminals.Quadratic
import ThreeTerminals.Search

/-! # Three marked rays: the main theorems (math-model 054)

`x : V → E` are different rays (`IsRays`), `V` finite; `m` are three marked ones; `typ x m` is the set of the strings that extend to a
colouring; `FullPairs x m`: every two marks have all four strings.  All right angles and all bases count.

The search through 14 vertices is a theorem (`search14`, kernel computation).  `Search16`, the search on 15 and 16 vertices with the
sign test, is a hypothesis; only `nae_tradeoff` and `nae_unique` have it. -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

variable {V : Type} [Fintype V] {x : V → E} {m : Fin 3 → V}

/-! ### The first three rows: no hypothesis -/

/-- For a missing string with `k` ones, `k = 3, 2, 1, 0`: the least number of rays. -/
def raysNeeded : ℕ → ℕ
  | 3 => 6
  | 2 => 5
  | 1 => 7
  | _ => 14

/-- For a missing string with `k` ones: the least number of bases. -/
def basesNeeded : ℕ → ℕ
  | 3 => 1
  | 2 => 1
  | 1 => 2
  | _ => 5

/-- Every string is one of 000, 100, 110, 111 after a permutation of the marks. -/
theorem sorted (s : Fin 3 → Bool) : ∃ σ : Equiv.Perm (Fin 3), s ∘ σ = s000 ∧ wt s = 0 ∨ s ∘ σ = s100 ∧ wt s = 1 ∨
    s ∘ σ = s110 ∧ wt s = 2 ∨ s ∘ σ = s111 ∧ wt s = 3 := by revert s; decide +kernel

/-- **Three short clauses** (section 1).  A missing string with 3, 2, 1 ones needs 6, 5, 7 rays and 1, 1, 2 bases.  Other strings
may be missing too, as long as the pair projections are full. -/
theorem short_clauses (hx : IsRays x) (h : FullPairs x m) {s : Fin 3 → Bool} (hs : s ∉ typ x m) (hw : wt s ≠ 0) :
    raysNeeded (wt s) ≤ Fintype.card V ∧ basesNeeded (wt s) ≤ (bases x).card := by
  obtain ⟨σ, e⟩ := sorted s
  rw [← typ_perm σ] at hs
  have h' := h.perm σ
  rcases e with ⟨e, w⟩ | ⟨e, w⟩ | ⟨e, w⟩ | ⟨e, w⟩ <;> rw [e] at hs <;> rw [w]
  · exact absurd w hw
  · exact (lower100 hx h' hs).symm
  · exact (lower110 h' hs).symm
  · exact (lower111 h' hs).symm

/-- **The bases of all four single clauses.**  No hypothesis. -/
theorem clause_bases (hx : IsRays x) (h : FullPairs x m) {s : Fin 3 → Bool} (hs : s ∉ typ x m) :
    basesNeeded (wt s) ≤ (bases x).card := by
  by_cases hw : wt s = 0
  · obtain ⟨σ, e⟩ := sorted s
    have hs' := hs
    rw [← typ_perm σ] at hs'
    rcases e with ⟨e, w⟩ | ⟨-, w⟩ | ⟨-, w⟩ | ⟨-, w⟩ <;> try omega
    rw [e] at hs'
    rw [w]; exact lower000_bases hx (h.perm σ) hs'
  · exact (short_clauses hx h hs hw).2

/-! ### 000 -/

/-- **To exclude 000 one needs fourteen rays.**  No hypothesis: the search is done in the kernel. -/
theorem lower000_rays (hx : IsRays x) (h : FullPairs x m) (h0 : s000 ∉ typ x m) : 14 ≤ Fintype.card V := by
  obtain ⟨n, f, k, hn, -, hr, hcov, ht, -⟩ := reduce hx h h0
  by_contra hc
  have hf : PairFull (graphTyp (orthGraph (x ∘ f)) k) := by rw [← typ_eq, ht]; exact h
  rcases search14 n (by omega) _ k (SevenApart.noSquare hr) hcov hf (by rwa [← typ_eq, ht]) with g | g | g | g
  · obtain ⟨y, hy⟩ := g.fits hr; exact no13a y hy
  · obtain ⟨y, hy⟩ := g.fits hr; exact no13b y hy
  · obtain ⟨y, hy⟩ := g.fits hr; exact no13c y hy
  · omega

/-- **The first four rows of the table, lower bounds.** -/
theorem one_missing (hx : IsRays x) (h : FullPairs x m) {s : Fin 3 → Bool} (hs : s ∉ typ x m) :
    raysNeeded (wt s) ≤ Fintype.card V ∧ basesNeeded (wt s) ≤ (bases x).card := by
  by_cases hw : wt s = 0
  · refine ⟨?_, clause_bases hx h hs⟩
    obtain ⟨σ, e⟩ := sorted s
    have hs' := hs
    rw [← typ_perm σ] at hs'
    rcases e with ⟨e, w⟩ | ⟨-, w⟩ | ⟨-, w⟩ | ⟨-, w⟩ <;> try omega
    rw [e] at hs'
    rw [w]; exact lower000_rays hx (h.perm σ) hs'
  · exact short_clauses hx h hs hw

/-- **The first four rows, attained**: for every string there are rays with whole-number coordinates whose type lacks exactly this
string, with both minima at once.  No hypothesis. -/
theorem one_missing_sharp (s : Fin 3 → Bool) : ∃ (n : ℕ) (c : Fin n → Fin 3 → ℤ) (k : Fin 3 → Fin n),
    IsRays (fun i => ofInt (c i)) ∧ typ (fun i => ofInt (c i)) k = {s' | s' ≠ s} ∧ n = raysNeeded (wt s) ∧
      (bases fun i => ofInt (c i)).card = basesNeeded (wt s) := by
  obtain ⟨σ, e⟩ := sorted s
  have key : ∀ {n : ℕ} {c : Fin n → Fin 3 → ℤ} {k : Fin 3 → Fin n} {q : Fin 3 → Bool}, s ∘ σ = q →
      typ (fun i => ofInt (c i)) k = {s' | s' ≠ q} → typ (fun i => ofInt (c i)) (k ∘ σ.symm) = {s' | s' ≠ s} := by
    intro n c k q hq h
    ext s'
    rw [← typ_perm σ, show (k ∘ σ.symm) ∘ σ = k by ext; simp, h, ← hq]
    simp only [Set.mem_ofPred_eq, ne_eq, not_iff_not]
    exact ⟨fun e => funext fun i => by simpa using congrFun e (σ.symm i), fun e => by rw [e]⟩
  rcases e with ⟨e, w⟩ | ⟨e, w⟩ | ⟨e, w⟩ | ⟨e, w⟩
  · exact ⟨14, c000, _, ex000.1, key e ex000.2.1, by rw [w]; rfl, by rw [w]; exact ex000.2.2.2.2.1⟩
  · exact ⟨7, c100, _, ex100.1, key e ex100.2.1, by rw [w]; rfl, by rw [w]; exact ex100.2.2.2.2.1⟩
  · exact ⟨5, c110, _, ex110.1, key e ex110.2.1, by rw [w]; rfl, by rw [w]; exact ex110.2.2.2.2.1⟩
  · exact ⟨6, c111, _, ex111.1, key e ex111.2.1, by rw [w]; rfl, by rw [w]; exact ex111.2.2.2.2.1⟩

/-! ### Not all equal -/

theorem two_bits : ∀ s : Fin 3 → Bool, (s ≠ s000 ∧ s ≠ s111) → ∃ i j : Fin 3, i ≠ j ∧ ∀ s' : Fin 3 → Bool,
    (s' i = s i ∧ s' j = s j ∧ s' ≠ s000 ∧ s' ≠ s111) → s' = s := by decide +kernel

/-- Full pair projections without 000 and 111 are exactly the six other strings. -/
theorem nae_of {S : Set (Fin 3 → Bool)} (h : PairFull S) (h0 : s000 ∉ S) (h1 : s111 ∉ S) : S = {s | s ≠ s000 ∧ s ≠ s111} := by
  ext s
  constructor
  · intro hs; exact ⟨fun e => h0 (e ▸ hs), fun e => h1 (e ▸ hs)⟩
  · rintro ⟨n0, n1⟩
    -- two equal bits determine the third
    obtain ⟨i, j, hij, hu⟩ := two_bits s ⟨n0, n1⟩
    obtain ⟨s', hs', e1, e2⟩ := h i j hij (s i) (s j)
    rw [← hu s' ⟨e1, e2, fun e => h0 (e ▸ hs'), fun e => h1 (e ▸ hs')⟩]
    exact hs'

theorem nae_pairFull : PairFull {s | s ≠ s000 ∧ s ≠ s111} := by unfold PairFull; decide +kernel

/-- **Not-all-equal needs fifteen rays, all of them in bases.** -/
theorem covered_ge {n : ℕ} {y : Fin n → E} {k : Fin 3 → Fin n} (hy : IsRays y) (hc : Covered (orthGraph y))
    (h : typ y k = {s | s ≠ s000 ∧ s ≠ s111}) : 15 ≤ n := by
  have sq := SevenApart.noSquare hy
  rw [typ_eq] at h
  by_contra hn
  rcases search14 n (by omega) _ k sq hc (by rw [h]; exact nae_pairFull) (by rw [h]; simp) with g | g | g | ⟨-, g | g⟩
  · obtain ⟨y, hy⟩ := g.fits hy; exact no13a y hy
  · obtain ⟨y, hy⟩ := g.fits hy; exact no13b y hy
  · obtain ⟨y, hy⟩ := g.fits hy; exact no13c y hy
  · rw [h] at g; exact g.2 rfl
  · obtain ⟨y, hy⟩ := g.fits hy; exact no14 y hy

/-- What `Search16` says about rays all of which lie in bases. -/
theorem covered_nae (T : Search16) {n : ℕ} {y : Fin n → E} {k : Fin 3 → Fin n} (hy : IsRays y)
    (hc : Covered (orthGraph y)) (h : typ y k = {s | s ≠ s000 ∧ s ≠ s111}) :
    15 ≤ n ∧ (n = 15 → ∃ (f : Fin 15 ≃ Fin n) (σ : Equiv.Perm (Fin 3)), Fits r15 (y ∘ f) ∧
      (∀ i j : Fin 15, (orthGraph y).Adj (f i) (f j) ↔ bit r15 i j = true) ∧ ∀ i, k (σ i) = f (![3, 5, 7] i)) ∧
      (n = 16 → 8 ≤ (bases y).card) := by
  classical
  have h15 := covered_ge hy hc h
  have sq := SevenApart.noSquare hy
  rw [typ_eq] at h
  refine ⟨h15, fun hn => ?_, fun hn => ?_⟩
  · rcases T n (Or.inl hn) _ k sq hc h (signsPossible hy) with ⟨f, h1, σ, h2⟩ | h'
    · exact ⟨f, σ, ⟨⟨fun i => hy.ne_zero _, fun i j hij => hy.not_parallel _ _ (f.injective.ne hij)⟩,
        fun i j hb => ((h1 i j).2 hb).2⟩, h1, h2⟩
    · omega
  · rcases T n (Or.inr hn) _ k sq hc h (signsPossible hy) with ⟨f, -⟩ | ⟨-, h'⟩
    · have := Fintype.card_congr f; simp at this; omega
    · refine h'.trans (Finset.card_le_card fun t ht => mem_bases.2 ?_)
      exact (SimpleGraph.mem_cliqueFinset_iff.1 ht)

/-- Rays with the graph `r15` have eight bases. -/
theorem fits15_bases {y : Fin 15 → E} (h : Fits r15 y) : (bases y).card = 8 := by
  classical
  obtain ⟨r, hr, L, hL⟩ := rigid15 h
  have e : bases y = bases (x15 r) := by
    ext t
    rw [mem_bases, mem_bases, isBase_iff, isBase_iff]
    refine and_congr_right fun _ => forall₂_congr fun a _ => forall₂_congr fun b _ => imp_congr_right fun _ => ?_
    obtain ⟨p, hp, e⟩ := hL a
    obtain ⟨q, hq, e'⟩ := hL b
    rw [e, e', real_inner_smul_left, real_inner_smul_right, L.inner_map_map]; simp [hp, hq]
  rw [e]; exact (ex15 hr).2.2.2.2.1

/-- **The last row**: at least 15 rays and at least 6 bases.  No hypothesis. -/
theorem nae_bounds (hx : IsRays x) (h : typ x m = {s | s ≠ s000 ∧ s ≠ s111}) : 15 ≤ Fintype.card V ∧ 6 ≤ (bases x).card := by
  classical
  have hf : FullPairs x m := fullPairs_iff.2 (by rw [h]; exact nae_pairFull)
  have h0 : s000 ∉ typ x m := by rw [h]; simp
  obtain ⟨n, f, k, hn, -, hr, hc, ht, hb⟩ := reduce hx hf h0
  have h15 := covered_ge hr hc (ht.trans h)
  have h5 := lower000_bases hx hf h0
  have h3 := card_le_bases hc
  simp only [Fintype.card_fin] at h3
  refine ⟨h15.trans hn, ?_⟩
  by_contra h6
  obtain rfl : n = 15 := by omega
  have e := ht.trans h
  rw [typ_eq] at e
  have := search15 _ (SevenApart.noSquare hr) hc (by
    refine le_trans (Finset.card_le_card fun t ht => mem_bases.2 ?_) (show (bases (x ∘ f)).card ≤ 5 by omega)
    exact SimpleGraph.mem_cliqueFinset_iff.1 ht) k (by rw [e]; exact nae_pairFull) (by rw [e]; simp)
  rw [e] at this
  exact this.2 rfl

/-- **The exact trade-off for not-all-equal** (given `Search16`): at least 15 rays and 8 bases, or at least 17 rays and 6
bases. -/
theorem nae_tradeoff (T : Search16) (hx : IsRays x) (h : typ x m = {s | s ≠ s000 ∧ s ≠ s111}) :
    (15 ≤ Fintype.card V ∧ 8 ≤ (bases x).card) ∨ (17 ≤ Fintype.card V ∧ 6 ≤ (bases x).card) := by
  have hf : FullPairs x m := fullPairs_iff.2 (by rw [h]; exact nae_pairFull)
  have h0 : s000 ∉ typ x m := by rw [h]; simp
  obtain ⟨n, f, k, hn, -, hr, hc, ht, hb⟩ := reduce hx hf h0
  obtain ⟨h15, c15, c16⟩ := covered_nae T hr hc (ht.trans h)
  have h6 := (nae_bounds hx h).2
  rcases Nat.lt_or_ge n 17 with h17 | h17
  · left
    refine ⟨h15.trans hn, ?_⟩
    rw [← hb]
    rcases Nat.lt_or_ge n 16 with h16 | h16
    · obtain rfl : n = 15 := by omega
      obtain ⟨g, σ, hF, -⟩ := c15 rfl
      have e8 := fits15_bases hF
      -- relabelling does not change the number of bases
      rw [← e8]
      classical
      refine Finset.card_le_card_of_injOn (fun t => t.map g.toEmbedding) (fun t ht => ?_)
        fun t _ u _ e => Finset.map_injective _ e
      rw [Finset.mem_coe, mem_bases, isBase_iff] at ht ⊢
      refine ⟨by rw [Finset.card_map]; exact ht.1, fun a ha b hb hab => ?_⟩
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
      exact ht.2 a ha' b hb' fun e => hab (by rw [e])
    · exact c16 (by omega)
  · right
    exact ⟨h17.trans hn, h6⟩

/-- **Both corners are attained**: (15 rays, 8 bases) for the root of the cubic, (17 rays, 6 bases) over the quadratic field.  No
hypothesis. -/
theorem nae_sharp : (∃ (y : Fin 15 → E) (k : Fin 3 → Fin 15), IsRays y ∧ typ y k = {s | s ≠ s000 ∧ s ≠ s111} ∧ (bases y).card = 8) ∧
    ∃ (y : Fin 17 → E) (k : Fin 3 → Fin 17), IsRays y ∧ typ y k = {s | s ≠ s000 ∧ s ≠ s111} ∧ (bases y).card = 6 := by
  obtain ⟨r, hr, -⟩ := root_unique
  exact ⟨⟨x15 r, _, (ex15 hr).1, (ex15 hr).2.1, (ex15 hr).2.2.2.2.1⟩, ⟨x17, _, ex17.1, ex17.2.1, ex17.2.2.2.2.1⟩⟩

/-- **At fifteen rays the configuration is unique** (given `Search16`): up to relabelling, an orthogonal map and the lengths it
is `x15 r`, `r` the real root of the cubic, and the marks are 3, 5, 7 in some order. -/
theorem nae_unique (T : Search16) (hx : IsRays x) (h : typ x m = {s | s ≠ s000 ∧ s ≠ s111})
    (hV : Fintype.card V = 15) : ∃ (r : ℝ) (e : V ≃ Fin 15) (σ : Equiv.Perm (Fin 3)), IsRoot r ∧ IsCopy (x15 r) x e ∧
      ∀ i, e (m (σ i)) = ![3, 5, 7] i := by
  have hf : FullPairs x m := fullPairs_iff.2 (by rw [h]; exact nae_pairFull)
  have h0 : s000 ∉ typ x m := by rw [h]; simp
  obtain ⟨n, f, k, hn, hm, hr, hc, ht, -⟩ := reduce hx hf h0
  obtain ⟨h15, c15, -⟩ := covered_nae T hr hc (ht.trans h)
  obtain rfl : n = 15 := by omega
  obtain ⟨g, σ, hF, -, hk⟩ := c15 rfl
  obtain ⟨r, hroot, L, hL⟩ := rigid15 hF
  let F : Fin 15 ≃ V := g.trans (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp [hV]⟩))
  have hF' : ∀ i, F i = f (g i) := fun _ => rfl
  refine ⟨r, F.symm, σ, hroot, ⟨L, fun w => ?_⟩, fun i => ?_⟩
  · obtain ⟨s, hs, e⟩ := hL (F.symm w)
    refine ⟨s, hs, ?_⟩
    rw [← e]; change x w = x (F (F.symm w)); rw [F.apply_symm_apply]
  · rw [Equiv.symm_apply_eq, hF', ← hk, hm]; rfl

end ThreeTerminals
