import ManyMisses.Exceptional
import TwoInteriors.Statement

/-!
# Many choices of the missing base (math-model 107zze)

READ THIS.  `many_misses` and its consequence `many_generating`; `protect` (section 1), `no_contact`, `no_common`, `private_contact` (section 2).
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open GeneratingMinimum (Exc rg mem_rg no_ks)
open TwoInteriors (TwelveBases)

namespace ManyMisses

/-- **One value of the table of 104f**: fifteen rays have at most 28 pairs at a right angle (`ord` counts ordered pairs). -/
def PairsAtFifteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ X : Finset V, #X = 15 → FifteenOff.ord x X ≤ 2 * 28

variable {V : Type} [Fintype V] {x : V → E}

theorem exists_normal (a b : E) : ∃ u : E, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0 := by
  have h : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) < Module.finrank ℝ E := by
    refine lt_of_le_of_lt (finrank_span_le_card _) ?_
    have : Module.finrank ℝ E = 3 := by simp [E]
    rw [this]; exact lt_of_le_of_lt (Finset.card_le_card (by intro y hy; simpa using hy : (({a, b} : Set E).toFinset) ⊆ {a, b})) (lt_of_le_of_lt (card_insert_le _ _) (by simp))
  have n : (Submodule.span ℝ ({a, b} : Set E))ᗮ ≠ ⊥ := fun e => by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({a, b} : Set E)); rw [e, finrank_bot] at this; omega
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨u, u0, by rw [real_inner_comm]; exact hu a (Submodule.subset_span (by simp)), by rw [real_inner_comm]; exact hu b (Submodule.subset_span (by simp))⟩

/-- Two different bases have at most one ray in common. -/
theorem two_bases (ks : IsKS x) {t s : Finset V} (ht : t ∈ bases (orthGraph x)) (hs : s ∈ bases (orthGraph x)) {p q : V} (pq : p ≠ q) (pt : p ∈ t) (qt : q ∈ t) (ps : p ∈ s) (qs : q ∈ s) : t = s := by
  have sub : ∀ {t s : Finset V}, t ∈ bases (orthGraph x) → s ∈ bases (orthGraph x) → p ∈ t → q ∈ t → p ∈ s → q ∈ s → t ⊆ s := fun {t s} ht hs pt qt ps qs r hr => by
    by_contra rs
    have rp : r ≠ p := fun e => rs (e ▸ ps)
    have rq : r ≠ q := fun e => rs (e ▸ qs)
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #((s.erase p).erase q) by rw [card_erase_of_mem (mem_erase.2 ⟨pq.symm, qs⟩), card_erase_of_mem ps, (mem_bases.1 hs).2]; omega)
    obtain ⟨zq, hz⟩ := mem_erase.1 hz; obtain ⟨zp, zs⟩ := mem_erase.1 hz
    have a := (mem_bases.1 ht).1; have b := (mem_bases.1 hs).1
    exact EndPrices.noSquare_of (G := orthGraph x) (x := x) ⟨ks.ne_zero, ks.not_parallel, fun _ _ h => h.2⟩ r z p q (fun e => rs (by rw [e]; exact zs)) pq (a r hr p pt rp) (a r hr q qt rq) (b z zs p ps zp) (b z zs q qs zq)
  exact Subset.antisymm (sub ht hs pt qt ps qs) (sub hs ht ps qs pt qt)

/-- No set of at most fifteen rays carries a list of bases in which every ray occurs exactly twice. -/
theorem no_double (ks : IsKS x) (P : PairsAtFifteen) {X : Finset V} (ne : X.Nonempty) (c15 : #X ≤ 15) {L : Finset (Finset V)} (hL : ∀ t ∈ L, t ∈ bases (orthGraph x) ∧ t ⊆ X) (two : ∀ v ∈ X, #{t ∈ L | v ∈ t} = 2) : False := by
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have low : 4 * #X ≤ FifteenOff.ord x X := by
    rw [FifteenOff.ord, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨t, s, ts, e⟩ := card_eq_two.1 (two v hv)
    obtain ⟨tL, vt⟩ := mem_filter.1 (show t ∈ L.filter fun t => v ∈ t by rw [e]; simp)
    obtain ⟨sL, vs⟩ := mem_filter.1 (show s ∈ L.filter fun t => v ∈ t by rw [e]; simp)
    obtain ⟨tB, tX⟩ := hL t tL; obtain ⟨sB, sX⟩ := hL s sL
    have dis : Disjoint (t.erase v) (s.erase v) := disjoint_left.2 fun w a b => ts (two_bases ks tB sB (ne_of_mem_erase a).symm vt (mem_of_mem_erase a) vs (mem_of_mem_erase b))
    have c : #(t.erase v ∪ s.erase v) = 4 := by rw [card_union_of_disjoint dis, card_erase_of_mem vt, card_erase_of_mem vs, (mem_bases.1 tB).2, (mem_bases.1 sB).2]
    rw [← c]; refine card_le_card fun w hw => ?_
    rcases mem_union.1 hw with h | h <;> obtain ⟨wv, h⟩ := mem_erase.1 h
    · exact mem_filter.2 ⟨tX h, wv.symm, ((mem_bases.1 tB).1 v vt w h wv.symm).2⟩
    · exact mem_filter.2 ⟨sX h, wv.symm, ((mem_bases.1 sB).1 v vs w h wv.symm).2⟩
  by_cases f : #X = 15
  · have := P V x hx X f; omega
  · have up := FifteenOff.ord_le hx X ne
    have pos := card_pos.2 ne
    have lt : #X ≤ 14 := by omega
    generalize #X = n at *
    interval_cases n <;> omega

/-- **The theorem of 107zze.** -/
theorem many_misses (Z : ForcedOne.OneNeeds 25) (T12 : TwelveBases) (P : PairsAtFifteen) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (T15 : #(bases (orthGraph x)) ≤ 15) :
    16 ≤ #(bases (orthGraph x)) + #{t ∈ bases (orthGraph x) | Missable x t ∧ ¬Exceptional x t} := by
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  set B := bases (orthGraph x) with hB
  set Go : Finset (Finset V) := {t ∈ B | Missable x t ∧ ¬Exceptional x t} with hGo
  set Ex : Finset (Finset V) := {t ∈ B | Missable x t ∧ Exceptional x t} with hEx
  by_contra few
  have few : #B + #Go ≤ 15 := by omega
  have data : ∀ t, ∃ F u : Fin 3 → V, t ∈ Ex → rg F = t ∧ Exc x F u ∧ ∀ i, u i ∉ t := fun t => by
    by_cases h : t ∈ Ex
    · obtain ⟨F, u, a⟩ := exc_data (mem_filter.1 h).2.2; exact ⟨F, u, fun _ => a⟩
    · obtain ⟨t', -⟩ := card_pos.1 (show 0 < #B by have := T12 V x ks n30; rw [hB]; omega)
      obtain ⟨v, -⟩ := card_pos.1 (show 0 < #(univ : Finset V) by
        by_contra z
        have e : Fintype.card V = 0 := by rw [card_univ] at z; omega
        haveI := Fintype.card_eq_zero_iff.1 e
        exact no_ks ks (c := ∅) (by simp) fun t ht => by
          obtain ⟨a, -⟩ := card_pos.1 (show 0 < #t by rw [(mem_bases.1 ht).2]; omega); exact isEmptyElim a)
      exact ⟨fun _ => v, fun _ => v, fun k => absurd k h⟩
  choose F u data using data
  have exB : ∀ {t}, t ∈ Ex → t ∈ B := fun h => (mem_filter.1 h).1
  have ms : ∀ {t}, t ∈ Ex → Missable x (rg (F t)) := fun {t} h => by rw [(data t h).1]; exact (mem_filter.1 h).2.1
  -- the inequality for every direction
  have K : ∀ d : E, d ≠ 0 → #{t ∈ Ex | ∃ i, ⟪d, x (u t i)⟫_ℝ = 0} + #{t ∈ B | On x d t} + #{t ∈ Go | On x d t} < #Ex := fun d d0 => by
    by_contra big
    have big := not_lt.1 big
    let hot : Finset V → Prop := fun t => t ∈ Go ∨ t ∈ Ex ∧ ¬∃ i, ⟪d, x (u t i)⟫_ℝ = 0
    have tot : ∑ t ∈ B with ¬On x d t, (if hot t then 2 else 1) ≤ 15 := by
      have e : ∀ t, (if hot t then 2 else 1) = 1 + if hot t then 1 else 0 := fun t => by split_ifs <;> rfl
      rw [sum_congr rfl fun t _ => e t, sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
      have a := card_filter_add_card_filter_not (s := B) fun t => On x d t
      have b := card_filter_add_card_filter_not (s := Go) fun t => On x d t
      have c := card_filter_add_card_filter_not (s := Ex) fun t => ∃ i, ⟪d, x (u t i)⟫_ℝ = 0
      have sub : ({t ∈ {t ∈ B | ¬On x d t} | hot t} : Finset (Finset V)) ⊆ {t ∈ Go | ¬On x d t} ∪ {t ∈ Ex | ¬∃ i, ⟪d, x (u t i)⟫_ℝ = 0} := fun t ht => by
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        rcases h2 with h2 | h2
        · exact mem_union_left _ (mem_filter.2 ⟨h2, (mem_filter.1 h1).2⟩)
        · exact mem_union_right _ (mem_filter.2 h2)
      have := (card_le_card sub).trans (card_union_le _ _)
      omega
    obtain ⟨S, ind, perp, onS, small⟩ := protect hx d0 (fun t => if hot t then 2 else 1) (fun t => by beta_reduce; split_ifs <;> norm_num) tot
    obtain ⟨t₀, tB, tS⟩ : ∃ t ∈ B, ∀ v ∈ t, v ∉ S := by
      by_contra k; push Not at k
      exact no_ks ks (c := S) (fun a ha b hb => not_adj ind ha hb) k
    have tOn : ¬On x d t₀ := fun o => by obtain ⟨v, a, b⟩ := onS t₀ tB o; exact tS v a b
    have t0m : t₀ ∈ ({t ∈ B | ¬On x d t ∧ ∀ v ∈ t, v ∉ S} : Finset (Finset V)) := mem_filter.2 ⟨tB, tOn, tS⟩
    have cold : ¬hot t₀ := fun h => by
      have := (single_le_sum (f := fun t => if hot t then 2 else 1) (fun _ _ => Nat.zero_le _) t0m).trans small
      rw [ite_eq_left h] at this; omega
    have mis : ∀ s ∈ B, s ≠ t₀ → ∃ a ∈ s, a ∈ S := fun s sB st => by
      by_contra k; push Not at k
      have sOn : ¬On x d s := fun o => by obtain ⟨v, a, b⟩ := onS s sB o; exact k v a b
      have sub : ({s, t₀} : Finset (Finset V)) ⊆ {t ∈ B | ¬On x d t ∧ ∀ v ∈ t, v ∉ S} := by
        intro r hr; rcases mem_insert.1 hr with rfl | hr
        · exact mem_filter.2 ⟨sB, sOn, k⟩
        · rw [mem_singleton.1 hr]; exact t0m
      have := (sum_le_sum_of_subset (f := fun t => if hot t then 2 else 1) sub).trans small
      rw [sum_pair st] at this
      split_ifs at this <;> omega
    have M : Missable x t₀ := ⟨tB, S, ind, mis⟩
    by_cases e : Exceptional x t₀
    · have tE : t₀ ∈ Ex := mem_filter.2 ⟨tB, M, e⟩
      obtain ⟨d1, d2, -⟩ := data t₀ tE
      refine cold (Or.inr ⟨tE, fun ⟨i, hi⟩ => perp _ ((contacts_in ks d2 ind (by rw [d1]; exact mis)).2 i) hi⟩)
    · exact cold (Or.inl (mem_filter.2 ⟨tB, M, e⟩))
  -- contacts
  have exc : ∀ {t}, t ∈ Ex → Exc x (F t) (u t) := fun h => (data _ h).2.1
  have rgF : ∀ {t}, t ∈ Ex → rg (F t) = t := fun h => (data _ h).1
  let C : Finset V → Finset V := fun t => univ.image (u t)
  have cC : ∀ {t}, t ∈ Ex → #(C t) = 3 := fun h => by simp only [C]; rw [card_image_of_injective _ (exc h).inj]; rfl
  have dC : ∀ {t s}, t ∈ Ex → s ∈ Ex → t ≠ s → ∀ i j, u t i ≠ u s j := fun h k n i j => no_common Z ks n30 (exc h) (exc k) (by rw [rgF h, rgF k]; exact n) i j
  have offE : ∀ {t s}, t ∈ Ex → s ∈ Ex → ∀ i, u t i ∉ s := fun {t s} h k i m => by
    by_cases n : t = s
    · subst n; exact (data t h).2.2 i m
    · rw [← rgF k] at m; obtain ⟨j, -, hj⟩ := mem_image.1 m
      refine no_contact Z ks n30 (exc h) (exc k) (by rw [rgF h, rgF k]; exact n) i j ?_
      rw [hj]; exact ((exc h).nbr i _).2 (Or.inl rfl)
  have apart : ∀ {t}, t ∈ Ex → ∀ i j, ¬(orthGraph x).Adj (u t i) (u t j) := fun {t} h i j => by
    obtain ⟨-, S, ind, hit⟩ := ms h
    have := (contacts_in ks (exc h) ind hit).2
    exact not_adj ind (this i) (this j)
  have blocked2 : ∀ {d : E} {t s : Finset V} {i j : Fin 3}, t ∈ Ex → s ∈ Ex → t ≠ s → ⟪d, x (u t i)⟫_ℝ = 0 → ⟪d, x (u s j)⟫_ℝ = 0 → 2 ≤ #{t ∈ Ex | ∃ i, ⟪d, x (u t i)⟫_ℝ = 0} := fun {d t s i j} h k n a b => by
    rw [← card_pair n]; refine card_le_card fun r hr => ?_
    rcases mem_insert.1 hr with rfl | hr
    · exact mem_filter.2 ⟨h, i, a⟩
    · rw [mem_singleton.1 hr]; exact mem_filter.2 ⟨k, j, b⟩
  let A : Finset V := Ex.biUnion C
  have mA : ∀ {p}, p ∈ A ↔ ∃ t ∈ Ex, ∃ i, u t i = p := fun {p} => by simp [A, C]
  have cA : #A = 3 * #Ex := by
    rw [card_biUnion fun t h s k n => disjoint_left.2 fun p hp hq => by
      obtain ⟨i, -, e⟩ := mem_image.1 hp; obtain ⟨j, -, e'⟩ := mem_image.1 hq; exact dC h k n i j (e.trans e'.symm), sum_congr rfl fun t h => cC h]
    rw [sum_const, smul_eq_mul, mul_comm]
  have cR : #(Ex.biUnion id) = 3 * #Ex := by
    rw [card_biUnion fun t h s k n => by have := (exc h).disj (exc k) (by rw [rgF h, rgF k]; exact n); rwa [rgF h, rgF k] at this, (sum_congr rfl fun t h => (mem_bases.1 (exB h)).2 : ∑ t ∈ Ex, #(id t) = ∑ t ∈ Ex, 3)]
    rw [sum_const, smul_eq_mul, mul_comm]
  have cAR : #(Ex.biUnion id ∪ A) = 6 * #Ex := by
    rw [card_union_of_disjoint (disjoint_left.2 fun p hp hq => by
      obtain ⟨s, k, ps⟩ := mem_biUnion.1 hp; obtain ⟨t, h, i, rfl⟩ := mA.1 hq; exact offE h k i ps), cA, cR]; ring
  have e5 : #Ex ≤ 5 := by have := card_le_univ (Ex.biUnion id ∪ A); omega
  -- a contact `p` in a base with two or more contacts
  have meet2 : ∀ {d : E} {p q : V}, p ∈ A → q ∈ A → (orthGraph x).Adj p q → ⟪d, x p⟫_ℝ = 0 → ⟪d, x q⟫_ℝ = 0 → 2 ≤ #{t ∈ Ex | ∃ i, ⟪d, x (u t i)⟫_ℝ = 0} := fun {d p q} hp hq pq a b => by
    obtain ⟨t, h, i, rfl⟩ := mA.1 hp; obtain ⟨s, k, j, rfl⟩ := mA.1 hq
    exact blocked2 h k (fun n => by subst n; exact apart h i j pq) a b
  have onself : ∀ {p : V} {t}, p ∈ t → On x (x p) t := fun h => ⟨_, h, 1, by rw [one_smul]⟩
  have rj : ∀ {p : V}, mul (orthGraph x) p ≤ #{t ∈ B | On x (x p) t} := fun {p} => card_le_card fun t ht => by
    obtain ⟨a, b⟩ := mem_filter.1 ht; exact mem_filter.2 ⟨a, onself b⟩
  have privG : ∀ {p}, p ∈ A → ∀ t ∈ B, p ∈ t → mul (orthGraph x) p = 1 → t ∈ Go := fun {p} hp t tB pt one => by
    obtain ⟨s, k, i, rfl⟩ := mA.1 hp
    exact mem_filter.2 ⟨tB, (private_contact Z ks n30 (exc k) (ms k) i).2 t tB pt one⟩
  have mul1 : ∀ {p}, p ∈ A → 1 ≤ mul (orthGraph x) p := fun {p} hp => by
    obtain ⟨s, k, i, rfl⟩ := mA.1 hp; exact (private_contact Z ks n30 (exc k) (ms k) i).1
  have rj2 : ∀ {p}, p ∈ A → 2 ≤ #{t ∈ B | On x (x p) t} + #{t ∈ Go | On x (x p) t} := fun {p} hp => by
    by_cases one : mul (orthGraph x) p = 1
    · obtain ⟨t, ht⟩ := card_pos.1 (show 0 < mul (orthGraph x) p by omega)
      obtain ⟨tB, pt⟩ := mem_filter.1 ht
      have : 0 < #{t ∈ Go | On x (x p) t} := card_pos.2 ⟨t, mem_filter.2 ⟨privG hp t tB pt one, onself pt⟩⟩
      have := rj (p := p); omega
    · have := mul1 hp; have := rj (p := p); omega
  have others : ∀ {t p}, t ∈ B → p ∈ t → ∃ q s, q ≠ p ∧ s ≠ p ∧ q ≠ s ∧ t = {p, q, s} := fun {t p} tB pt => by
    obtain ⟨q, s, qs, e⟩ := card_eq_two.1 (show #(t.erase p) = 2 by rw [card_erase_of_mem pt, (mem_bases.1 tB).2])
    have hq : q ∈ t.erase p := by rw [e]; simp
    have hs : s ∈ t.erase p := by rw [e]; simp
    exact ⟨q, s, ne_of_mem_erase hq, ne_of_mem_erase hs, qs, by rw [← insert_erase pt, e]⟩
  have ad : ∀ {t p q}, t ∈ B → p ∈ t → q ∈ t → p ≠ q → (orthGraph x).Adj p q := fun tB a b n => (mem_bases.1 tB).1 _ a _ b n
  have big3 : 3 ≤ #Ex := by
    by_contra lt
    have h3 : #Ex = 0 ∨ #Ex = 1 ∨ #Ex = 2 := by omega
    rcases h3 with h | h | h
    · obtain ⟨d, d0, -⟩ := exists_normal (0 : E) 0; have := K d d0; omega
    · obtain ⟨t, e⟩ := card_eq_one.1 h
      have tE : t ∈ Ex := by rw [e]; simp
      obtain ⟨d, d0, a, -⟩ := exists_normal (x (u t 0)) 0
      have := K d d0
      have : 0 < #{t ∈ Ex | ∃ i, ⟪d, x (u t i)⟫_ℝ = 0} := card_pos.2 ⟨t, mem_filter.2 ⟨tE, 0, a⟩⟩
      omega
    · obtain ⟨t, s, n, e⟩ := card_eq_two.1 h
      have tE : t ∈ Ex := by rw [e]; simp
      have sE : s ∈ Ex := by rw [e]; simp
      obtain ⟨d, d0, a, b⟩ := exists_normal (x (u t 0)) (x (u s 0))
      have := K d d0; have := blocked2 tE sE n a b; omega
  have cases5 : #Ex = 5 ∨ #Ex ≤ 4 := by omega
  have incid : ∑ p ∈ A, mul (orthGraph x) p = ∑ t ∈ B, #(A.filter fun p => p ∈ t) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : V) (t : Finset V) => p ∈ t) (s := A) (t := B)
    exact this
  rcases cases5 with five | four
  · -- five groups: every ray is an axis or a contact
    have all : ∀ w, w ∈ Ex.biUnion id ∪ A := fun w => by
      rw [eq_univ_of_card (Ex.biUnion id ∪ A) (le_antisymm (card_le_univ _) (by rw [cAR, five]; exact n30))]; exact mem_univ w
    have sA : ∀ t ∈ B, t ∉ Ex → t ⊆ A := fun t tB tE w hw => by
      rcases mem_union.1 (all w) with h | h
      · obtain ⟨s, k, ws⟩ := mem_biUnion.1 h
        have ws : w ∈ s := ws
        rw [← rgF k] at ws
        exact absurd k (by rw [← rgF k, ← (exc k).only tB hw ws]; exact tE)
      · exact h
    have nE : ∀ {p t}, p ∈ A → p ∈ t → t ∉ Ex := fun {p t} hp pt k => by
      obtain ⟨s, h, i, rfl⟩ := mA.1 hp; exact offE h k i pt
    have le2 : ∀ {p}, p ∈ A → #{t ∈ B | On x (x p) t} + #{t ∈ Go | On x (x p) t} ≤ 2 := fun {p} hp => by
      obtain ⟨t, ht⟩ := card_pos.1 (show 0 < mul (orthGraph x) p by have := mul1 hp; omega)
      obtain ⟨tB, pt⟩ := mem_filter.1 ht
      obtain ⟨q, s, qp, sp, qs, e⟩ := others tB pt
      have qt : q ∈ t := by rw [e]; simp
      have st : s ∈ t := by rw [e]; simp
      have sub := sA t tB (nE hp pt)
      have := K (x p) (ks.ne_zero p)
      have := meet2 (sub qt) (sub st) (ad tB qt st qs) (ad tB pt qt qp.symm).2 (ad tB pt st sp.symm).2
      omega
    have m12 : ∀ {p}, p ∈ A → mul (orthGraph x) p = 1 ∨ mul (orthGraph x) p = 2 := fun {p} hp => by
      have := mul1 hp; have := rj (p := p); have := le2 hp; omega
    let X : Finset V := A.filter fun p => mul (orthGraph x) p = 2
    have ne : X.Nonempty := by
      by_contra z
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at z
      have sub : B \ Ex ⊆ Go := fun t ht => by
        obtain ⟨tB, tE⟩ := mem_sdiff.1 ht
        obtain ⟨p, pt⟩ := card_pos.1 (show 0 < #t by rw [(mem_bases.1 tB).2]; omega)
        have pA := sA t tB tE pt
        exact privG pA t tB pt ((m12 pA).resolve_right (z pA))
      have a := card_le_card sub
      rw [card_sdiff_of_subset fun t h => exB h] at a
      have b : 12 ≤ #B := T12 V x ks n30
      omega
    refine no_double ks P (X := X) ne ((card_filter_le _ _).trans (by omega)) (L := B.filter fun t => ∃ p ∈ X, p ∈ t) (fun t ht => ?_) fun p hp => ?_
    · obtain ⟨tB, p, pX, pt⟩ := mem_filter.1 ht
      obtain ⟨pA, p2⟩ := mem_filter.1 pX
      refine ⟨tB, fun q qt => ?_⟩
      have qA := sA t tB (nE pA pt) qt
      refine mem_filter.2 ⟨qA, (m12 qA).resolve_left fun one => ?_⟩
      have g := privG qA t tB qt one
      have : 0 < #{t ∈ Go | On x (x p) t} := card_pos.2 ⟨t, mem_filter.2 ⟨g, onself pt⟩⟩
      have := rj (p := p); have := le2 pA; omega
    · obtain ⟨pA, p2⟩ := mem_filter.1 hp
      rw [← p2, filter_filter]
      refine congrArg card (filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨⟨p, hp, h⟩, h⟩⟩)
  · obtain ⟨t, tB, many⟩ : ∃ t ∈ B, #Ex - 1 ≤ #(A.filter fun p => p ∈ t) := by
      by_contra no; push Not at no
      have pr : #(A.filter fun p => mul (orthGraph x) p = 1) ≤ (#Ex - 2) * #Go := by
        have sub : (A.filter fun p => mul (orthGraph x) p = 1) ⊆ Go.biUnion fun t => A.filter fun p => p ∈ t := fun p hp => by
          obtain ⟨pA, one⟩ := mem_filter.1 hp
          obtain ⟨t, ht⟩ := card_pos.1 (show 0 < mul (orthGraph x) p by omega)
          obtain ⟨tB, pt⟩ := mem_filter.1 ht
          exact mem_biUnion.2 ⟨t, privG pA t tB pt one, mem_filter.2 ⟨pA, pt⟩⟩
        refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (#Ex - 2) fun t ht => ?_).trans (by rw [mul_comm]))
        have := no t (mem_filter.1 ht).1; omega
      have low : 6 * #Ex ≤ ∑ p ∈ A, mul (orthGraph x) p + #(A.filter fun p => mul (orthGraph x) p = 1) := by
        rw [card_filter _ A, ← sum_add_distrib, show 6 * #Ex = ∑ p ∈ A, 2 by rw [sum_const, cA, smul_eq_mul]; ring]
        refine sum_le_sum fun p hp => ?_
        have := mul1 hp; split_ifs <;> omega
      have up : ∑ t ∈ B, #(A.filter fun p => p ∈ t) ≤ (#B - #Ex) * (#Ex - 2) := by
        rw [← sum_subset (sdiff_subset : B \ Ex ⊆ B) fun t tB tE => by
          have tE : t ∈ Ex := by by_contra k; exact tE (mem_sdiff.2 ⟨tB, k⟩)
          rw [card_eq_zero, filter_eq_empty_iff]; intro p hp pt
          obtain ⟨s, k, i, rfl⟩ := mA.1 hp; exact offE k tE i pt]
        refine (sum_le_card_nsmul _ _ (#Ex - 2) fun t ht => by have := no t (mem_sdiff.1 ht).1; omega).trans ?_
        rw [card_sdiff_of_subset fun t h => exB h, smul_eq_mul]
      rw [incid] at low
      have eB : #Ex ≤ #B := card_le_card fun t h => exB h
      have h34 : #Ex = 3 ∨ #Ex = 4 := by omega
      rcases h34 with h | h <;> rw [h] at pr low up eB <;> omega
    have h34 : #Ex = 3 ∨ #Ex = 4 := by omega
    rcases h34 with h | h
    · -- three groups: the third ray of a base with two contacts
      obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 (show 1 < #(A.filter fun p => p ∈ t) by omega)
      obtain ⟨pA, pt⟩ := mem_filter.1 hp; obtain ⟨qA, qt⟩ := mem_filter.1 hq
      obtain ⟨d, d0, a, b⟩ : ∃ d ∈ t, (orthGraph x).Adj d p ∧ (orthGraph x).Adj d q := by
        obtain ⟨d, hd⟩ := card_pos.1 (show 0 < #((t.erase p).erase q) by rw [card_erase_of_mem (mem_erase.2 ⟨pq.symm, qt⟩), card_erase_of_mem pt, (mem_bases.1 tB).2]; omega)
        obtain ⟨d1, d2⟩ := mem_erase.1 hd; obtain ⟨d2, d3⟩ := mem_erase.1 d2
        exact ⟨d, d3, ad tB d3 pt d2, ad tB d3 qt d1⟩
      have := K (x d) (ks.ne_zero d)
      have := meet2 pA qA (ad tB pt qt pq) a.2 b.2
      have : 0 < #{t ∈ B | On x (x d) t} := card_pos.2 ⟨t, mem_filter.2 ⟨tB, onself d0⟩⟩
      omega
    · -- four groups: a base of contacts
      have full : A.filter (fun p => p ∈ t) = t := eq_of_subset_of_card_le (fun p hp => (mem_filter.1 hp).2) (by rw [(mem_bases.1 tB).2]; omega)
      have inA : ∀ p ∈ t, p ∈ A := fun p hp => by rw [← full] at hp; exact (mem_filter.1 hp).1
      obtain ⟨p, pt⟩ := card_pos.1 (show 0 < #t by rw [(mem_bases.1 tB).2]; omega)
      obtain ⟨q, s, qp, sp, qs, e⟩ := others tB pt
      have qt : q ∈ t := by rw [e]; simp
      have st : s ∈ t := by rw [e]; simp
      have := K (x p) (ks.ne_zero p)
      have := meet2 (inA q qt) (inA s st) (ad tB qt st qs) (ad tB pt qt qp.symm).2 (ad tB pt st sp.symm).2
      have := rj2 (inA p pt); omega
end ManyMisses
