import GenerationFifteen.Main

/-!
# Generation through a prescribed ray (math-model 107zzi, sections 1 and 2)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open OneCut (RayCritical)
open SevenPairs (reached)
open GeneratingMinimum (Exc rg mem_rg no_ks)
open GenerationFifteen (Theorem107zzf)
open ManyMisses

namespace PrescribedRay

/-! ### Graphs without triangles and squares -/

theorem ball {W : Type} [Fintype W] (G : SimpleGraph W) (no3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False) (no4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) (t : W) :
    1 + ∑ s ∈ G.neighborFinset t, G.degree s ≤ Fintype.card W := by
  let N : W → Finset W := fun s => insert s ((G.neighborFinset s).erase t)
  have cN : ∀ s ∈ G.neighborFinset t, #(N s) = G.degree s := fun s hs => by
    have a : G.Adj t s := (G.mem_neighborFinset _ _).1 hs
    have m : t ∈ G.neighborFinset s := (G.mem_neighborFinset _ _).2 a.symm
    have p := card_pos.2 ⟨t, m⟩
    rw [card_insert_of_notMem (fun k => G.loopless.irrefl s ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase k))), card_erase_of_mem m, G.card_neighborFinset_eq_degree] at *
    omega
  have dis : ∀ s ∈ G.neighborFinset t, ∀ s' ∈ G.neighborFinset t, s ≠ s' → Disjoint (N s) (N s') := fun s hs s' hs' ss => disjoint_left.2 fun w hw hw' => by
    have a : G.Adj t s := (G.mem_neighborFinset _ _).1 hs
    have a' : G.Adj t s' := (G.mem_neighborFinset _ _).1 hs'
    rcases mem_insert.1 hw with e | k <;> rcases mem_insert.1 hw' with e' | k'
    · exact ss (e.symm.trans e')
    · rw [e] at k'; exact no3 t s' s a' ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase k')) a
    · rw [e'] at k; exact no3 t s s' a ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase k)) a'
    · exact no4 t s w s' (mem_erase.1 k).1.symm ss a ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase k)) ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase k')).symm a'.symm
  have sub : (G.neighborFinset t).biUnion N ⊆ univ.erase t := fun w hw => by
    obtain ⟨s, hs, k⟩ := mem_biUnion.1 hw
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    rcases mem_insert.1 k with e | k
    · rw [e]; exact ((G.mem_neighborFinset _ _).1 hs).ne.symm
    · exact (mem_erase.1 k).1
  have c := card_le_card sub
  rw [card_biUnion dis, sum_congr rfl cN, card_erase_of_mem (mem_univ _), card_univ] at c
  have := Fintype.card_pos_iff.2 ⟨t⟩
  omega

/-- **`4 m² ≤ K² (K - 1)`** for a graph with `K` vertices and `m` edges without triangles and squares. -/
theorem girth_five {W : Type} [Fintype W] (G : SimpleGraph W) (no3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False) (no4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) :
    4 * #G.edgeFinset ^ 2 + Fintype.card W ^ 2 ≤ Fintype.card W ^ 3 := by
  have s1 : ∑ t, (1 + ∑ s ∈ G.neighborFinset t, G.degree s) ≤ ∑ _t : W, Fintype.card W := sum_le_sum fun t _ => ball G no3 no4 t
  have s2 : ∑ t, ∑ s ∈ G.neighborFinset t, G.degree s = ∑ s, G.degree s ^ 2 := by
    have : ∀ t, ∑ s ∈ G.neighborFinset t, G.degree s = ∑ s, if G.Adj t s then G.degree s else 0 := fun t => by
      rw [← sum_filter]; congr 1; ext; simp
    rw [sum_congr rfl fun t _ => this t, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, sq]; congr 1
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext; simp [G.adj_comm]
  have s3 := G.sum_degrees_eq_twice_card_edges
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset W)) (f := fun t => G.degree t)
  rw [sum_add_distrib, s2, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, mul_one] at s1
  rw [s3, card_univ] at cs
  have := Nat.mul_le_mul_left (Fintype.card W) s1
  nlinarith

/-! ### Active bases -/

variable {V : Type} [Fintype V] {x : V → E} {v : V}

/-- **Active** for the ray `v`: some independent selection with `v` in it meets every base except this one. -/
def Active (x : V → E) (v : V) (t : Finset V) : Prop := t ∈ bases (orthGraph x) ∧ ∃ S : Finset V, Indep x S ∧ v ∈ S ∧ ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S
noncomputable def actives (x : V → E) (v : V) : Finset (Finset V) := {t ∈ bases (orthGraph x) | Active x v t}

/-- The statement to be proved for `v`: an independent selection with `v` in it that misses exactly one base and generates all rays. -/
def Generated (x : V → E) (v : V) : Prop := ∃ S : Finset V, Indep x S ∧ v ∈ S ∧ (∃ t ∈ bases (orthGraph x), (∀ a ∈ t, a ∉ S) ∧ ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S) ∧ reached x (S : Set V) = Set.univ

theorem Active.missable {t : Finset V} (h : Active x v t) : Missable x t := ⟨h.1, h.2.imp fun _ k => ⟨k.1, k.2.2⟩⟩
theorem missed (ks : IsKS x) {t S : Finset V} (ind : Indep x S) (hit : ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S) : ∀ a ∈ t, a ∉ S := fun a at' aS => no_ks ks (c := S) (fun a ha b hb => not_adj ind ha hb) fun s hs => by
  by_cases e : s = t
  · exact ⟨a, e ▸ at', aS⟩
  · exact hit s hs e
theorem Active.notMem (ks : IsKS x) {t : Finset V} (h : Active x v t) : v ∉ t := fun k => by
  obtain ⟨-, S, ind, vS, hit⟩ := h; exact missed ks ind hit v k vS
theorem mem_bases_of {v : V} {t : Finset V} (h : t ∈ actives x v) : t ∈ bases (orthGraph x) := (mem_filter.1 h).1

/-- **The first step of section 1**: if the statement fails for `v`, every active base is exceptional. -/
theorem exceptional (O : Theorem107zzf) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (T15 : #(bases (orthGraph x)) ≤ 15) (fail : ¬Generated x v) : ∀ t, Active x v t → Exceptional x t := fun t h => by
  by_contra nex
  obtain ⟨tB, S, ind, vS, hit⟩ := h
  have miss := missed rc.ks ind hit
  refine fail ⟨S, ind, vS, ⟨t, tB, miss, hit⟩, ?_⟩
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 (mem_bases.1 tB).2
  have d := (mem_bases.1 tB).1
  have f : OneFailure.IsOneFailure (orthGraph x) (S : Set V) ![a, b, c] := by
    refine ⟨fun i j ij => ?_, fun p hp q hq => not_adj ind hp hq, fun i => ?_, fun p q r h => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (refine d _ ?_ _ ?_ ?_ <;> simp [ab, ac, bc, ab.symm, ac.symm, bc.symm])
    · fin_cases i
      exacts [miss a (by simp), miss b (by simp), miss c (by simp)]
    · have B := base_mk h.1 h.2.1 h.2.2
      by_cases e : ({p, q, r} : Finset V) = {a, b, c}
      · refine Or.inr (Or.inr (Or.inr fun i => ?_))
        have : (![a, b, c] : Fin 3 → V) i ∈ ({p, q, r} : Finset V) := by rw [e]; fin_cases i <;> simp
        simpa using this
      · obtain ⟨z, h1, h2⟩ := hit _ B e
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        exacts [Or.inl h2, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl h2))]
  refine (O V x (S : Set V) _ rc n30 (by rw [cutting_bases]; exact T15) f).resolve_right fun k => ?_
  obtain ⟨-, one, three, -⟩ := k
  refine nex ⟨tB, fun z hz => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, (![a, b, c] : Fin 3 → V) i = z := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨?_, ?_⟩
  · have h : mul (orthGraph x) ((![a, b, c] : Fin 3 → V) i) = OneFailure.mult (orthGraph x) ((![a, b, c] : Fin 3 → V) i) := by
      unfold OneFailure.mult mul SixResidual.times
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext t; simp [TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff])
    rw [h]; exact one i
  · have h := three i
    rw [← h, ← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext w; simp)

/-- **Doubling the active bases**: `e ≥ 16 - T + r`. -/
theorem count (ks : IsKS x) (T15 : #(bases (orthGraph x)) ≤ 15) : 16 + mul (orthGraph x) v ≤ #(bases (orthGraph x)) + #(actives x v) := by
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  set B := bases (orthGraph x) with hB
  have on : ∀ t, On x (x v) t ↔ v ∈ t := fun t => by
    constructor
    · rintro ⟨w, wt, k, e⟩
      by_contra n
      exact ks.not_parallel w v (fun q => n (q ▸ wt)) k e
    · exact fun h => ⟨v, h, 1, (one_smul _ _).symm⟩
  by_contra few
  have tot : ∑ t ∈ B with ¬On x (x v) t, (if Active x v t then 2 else 1) ≤ 15 := by
    have e : ∀ t, (if Active x v t then 2 else 1) = 1 + if Active x v t then 1 else 0 := fun t => by split_ifs <;> rfl
    rw [sum_congr rfl fun t _ => e t, sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
    have a := card_filter_add_card_filter_not (s := B) fun t => On x (x v) t
    have b : #{t ∈ B | On x (x v) t} = mul (orthGraph x) v := by unfold mul; congr 1; ext t; simp only [mem_filter, on]; rfl
    have c : #{t ∈ {t ∈ B | ¬On x (x v) t} | Active x v t} ≤ #(actives x v) := card_le_card fun t ht => by
      obtain ⟨h1, h2⟩ := mem_filter.1 ht; exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
    omega
  obtain ⟨S, ind, perp, onS, small⟩ := protect hx (ks.ne_zero v) (fun t => if Active x v t then 2 else 1) (fun t => by beta_reduce; split_ifs <;> norm_num) tot
  obtain ⟨t₀, tB, tS⟩ : ∃ t ∈ B, ∀ a ∈ t, a ∉ S := by
    by_contra k; push Not at k
    exact no_ks ks (c := S) (fun a ha b hb => not_adj ind ha hb) k
  have tOn : ¬On x (x v) t₀ := fun o => by obtain ⟨v, a, b⟩ := onS t₀ tB o; exact tS v a b
  have t0m : t₀ ∈ ({t ∈ B | ¬On x (x v) t ∧ ∀ v ∈ t, v ∉ S} : Finset (Finset V)) := mem_filter.2 ⟨tB, tOn, tS⟩
  have mis : ∀ s ∈ B, s ≠ t₀ → ∃ a ∈ s, a ∈ S := fun s sB st => by
    by_contra k; push Not at k
    have sOn : ¬On x (x v) s := fun o => by obtain ⟨v, a, b⟩ := onS s sB o; exact k v a b
    have sub : ({s, t₀} : Finset (Finset V)) ⊆ {t ∈ B | ¬On x (x v) t ∧ ∀ v ∈ t, v ∉ S} := by
      intro r hr; rcases mem_insert.1 hr with rfl | hr
      · exact mem_filter.2 ⟨sB, sOn, k⟩
      · rw [mem_singleton.1 hr]; exact t0m
    have := (sum_le_sum_of_subset (f := fun t => if Active x v t then 2 else 1) sub).trans small
    rw [sum_pair st] at this
    split_ifs at this <;> omega
  have act : Active x v t₀ := by
    refine ⟨tB, insert v S, fun a ha b hb ab => ?_, mem_insert_self _ _, fun s sB st => (mis s sB st).imp fun a k => ⟨k.1, mem_insert_of_mem k.2⟩⟩
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    exacts [absurd rfl ab, perp b hb, by rw [real_inner_comm]; exact perp a (by assumption), ind a ha b hb ab]
  have := (single_le_sum (f := fun t => if Active x v t then 2 else 1) (fun _ _ => Nat.zero_le _) t0m).trans small
  rw [ite_eq_left act] at this; omega

/-! ### The groups of contacts -/

/-- The exceptional bases that are active, with their contacts. -/
structure Groups (x : V → E) (v : V) (F u : Finset V → Fin 3 → V) : Prop where
  rg_eq : ∀ t, Active x v t → rg (F t) = t
  exc : ∀ t, Active x v t → Exc x (F t) (u t)
  off : ∀ t, Active x v t → ∀ i, u t i ∉ t

theorem groups (h : ∀ t, Active x v t → Exceptional x t) : ∃ F u, Groups x v F u := by
  have data : ∀ t, ∃ F u : Fin 3 → V, Active x v t → rg F = t ∧ Exc x F u ∧ ∀ i, u i ∉ t := fun t => by
    by_cases k : Active x v t
    · obtain ⟨F, u, a⟩ := exc_data (h t k); exact ⟨F, u, fun _ => a⟩
    · exact ⟨fun _ => v, fun _ => v, fun q => absurd q k⟩
  choose F u data using data
  exact ⟨F, u, fun t k => (data t k).1, fun t k => (data t k).2.1, fun t k => (data t k).2.2⟩

section
variable {F u : Finset V → Fin 3 → V} (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (g : Groups x v F u)
include Z ks n30 g

theorem Groups.contact_off {t s : Finset V} (ht : Active x v t) (hs : Active x v s) (i : Fin 3) : u t i ∉ s := fun k => by
  by_cases e : t = s
  · exact g.off t ht i (e ▸ k)
  · have q := k; rw [← g.rg_eq s hs] at q
    obtain ⟨j, -, hj⟩ := mem_image.1 q
    refine no_contact Z ks n30 (g.exc t ht) (g.exc s hs) (by rw [g.rg_eq t ht, g.rg_eq s hs]; exact e) i j ?_
    rw [hj]; exact ((g.exc t ht).nbr i _).2 (Or.inl rfl)

/-- The contacts of different active bases are different. -/
theorem Groups.inj {t s : Finset V} (ht : Active x v t) (hs : Active x v s) {i j : Fin 3} (e : u t i = u s j) : t = s ∧ i = j := by
  by_cases q : t = s
  · subst q; exact ⟨rfl, (g.exc t ht).inj e⟩
  · exact absurd e (no_common Z ks n30 (g.exc t ht) (g.exc s hs) (by rw [g.rg_eq t ht, g.rg_eq s hs]; exact q) i j)

/-- **Contacts other than `v` are shared**, by bases that are not active and do not contain `v`. -/
theorem Groups.shared {t : Finset V} (ht : Active x v t) (i : Fin 3) (ne : u t i ≠ v) : 2 ≤ #{s ∈ bases (orthGraph x) | (¬Active x v s ∧ v ∉ s) ∧ u t i ∈ s} := by
  obtain ⟨tB, S, ind, vS, hit⟩ := id ht
  have h := g.exc t ht
  obtain ⟨out, inS⟩ := contacts_in ks h ind (by rw [g.rg_eq t ht]; exact hit)
  let S' : Finset V := insert (F t i) (S.erase (u t i))
  have f : ∀ w ∈ S.erase (u t i), ¬(orthGraph x).Adj (F t i) w := fun w hw q => by
    obtain ⟨w1, w2⟩ := mem_erase.1 hw
    rcases (h.nbr i w).1 q with e | ⟨j, -, e⟩; exacts [w1 e, out j (e ▸ w2)]
  have adj' : ∀ a ∈ S', ∀ b ∈ S', ¬(orthGraph x).Adj a b := by
    intro a ha b hb r
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    exacts [r.ne rfl, f b hb r, f a ha r.symm, not_adj ind (mem_of_mem_erase ha) (mem_of_mem_erase hb) r]
  have ind' : Indep x S' := fun a ha b hb ab o => adj' a ha b hb ⟨ab, o⟩
  have vS' : v ∈ S' := mem_insert_of_mem (mem_erase.2 ⟨ne.symm, vS⟩)
  have hit' : ∀ s ∈ bases (orthGraph x), u t i ∉ s → ∃ a ∈ s, a ∈ S' := fun s hs n => by
    by_cases e : s = t
    · exact ⟨F t i, by rw [e]; have k := mem_rg (F t) i; rwa [g.rg_eq t ht] at k, mem_insert_self _ _⟩
    · obtain ⟨a, as, aS⟩ := hit s hs e
      exact ⟨a, as, mem_insert_of_mem (mem_erase.2 ⟨fun e => n (e ▸ as), aS⟩)⟩
  have clean : ∀ s ∈ bases (orthGraph x), u t i ∈ s → ¬Active x v s ∧ v ∉ s := fun s hs us => ⟨fun k => g.contact_off Z ks n30 ht k i us, fun vs => not_adj ind (inS i) vS ((mem_bases.1 hs).1 _ us _ vs ne)⟩
  by_contra few
  have one : ∀ s ∈ bases (orthGraph x), ∀ s' ∈ bases (orthGraph x), u t i ∈ s → u t i ∈ s' → s = s' := fun s hs s' hs' us us' => by
    refine card_le_one.1 (show #{s ∈ bases (orthGraph x) | (¬Active x v s ∧ v ∉ s) ∧ u t i ∈ s} ≤ 1 by omega) s ?_ s' ?_
    exacts [mem_filter.2 ⟨hs, clean s hs us, us⟩, mem_filter.2 ⟨hs', clean s' hs' us', us'⟩]
  by_cases any : ∃ s ∈ bases (orthGraph x), u t i ∈ s
  · obtain ⟨s, hs, us⟩ := any
    exact (clean s hs us).1 ⟨hs, S', ind', vS', fun s' hs' n => hit' s' hs' fun us' => n (one s' hs' s hs us' us)⟩
  · push Not at any
    exact no_ks ks (c := S') (fun a ha b hb => adj' a ha b hb) fun s hs => hit' s hs (any s hs)

/-- **The count of section 1**: with `K = T - e - r`, `4 (3e - 1)² ≤ K² (K - 1)`; written without subtraction. -/
theorem Groups.edges : ∃ K m : ℕ, K + #(actives x v) + mul (orthGraph x) v = #(bases (orthGraph x)) ∧ 3 * #(actives x v) ≤ m + 1 ∧ 4 * m ^ 2 + K ^ 2 ≤ K ^ 3 := by
  set B := bases (orthGraph x) with hB
  let L : Finset (Finset V) := {s ∈ B | ¬Active x v s ∧ v ∉ s}
  let P : Finset V := ((actives x v ×ˢ (univ : Finset (Fin 3))).image fun q => u q.1 q.2).erase v
  have hP : ∀ p ∈ P, ∃ t i, Active x v t ∧ u t i = p ∧ p ≠ v := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hp
    obtain ⟨⟨t, i⟩, h3, h4⟩ := mem_image.1 h2
    exact ⟨t, i, (mem_filter.1 (mem_product.1 h3).1).2, h4, h1⟩
  have cP : 3 * #(actives x v) ≤ #P + 1 := by
    have a : #((actives x v ×ˢ (univ : Finset (Fin 3))).image fun q => u q.1 q.2) = 3 * #(actives x v) := by
      rw [card_image_of_injOn, card_product, card_univ, Fintype.card_fin, mul_comm]
      rintro ⟨t, i⟩ h1 ⟨s, j⟩ h2 e
      obtain ⟨e1, e2⟩ := g.inj Z ks n30 (mem_filter.1 (mem_product.1 (mem_coe.1 h1)).1).2 (mem_filter.1 (mem_product.1 (mem_coe.1 h2)).1).2 e
      exact Prod.ext e1 e2
    have := pred_card_le_card_erase (s := (actives x v ×ˢ (univ : Finset (Fin 3))).image fun q => u q.1 q.2) (a := v)
    simp only [P]; omega
  have two : ∀ p : P, ∃ a b : L, a ≠ b ∧ p.1 ∈ a.1 ∧ p.1 ∈ b.1 := fun p => by
    obtain ⟨t, i, ht, e, ne⟩ := hP p.1 p.2
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (g.shared Z ks n30 ht i (by rw [e]; exact ne))
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 ha; obtain ⟨b1, b2, b3⟩ := mem_filter.1 hb
    exact ⟨⟨a, mem_filter.2 ⟨a1, a2⟩⟩, ⟨b, mem_filter.2 ⟨b1, b2⟩⟩, fun k => ab (congrArg Subtype.val k), e ▸ a3, e ▸ b3⟩
  choose a b ab pa pb using two
  have LB : ∀ s : L, s.1 ∈ B := fun s => (mem_filter.1 s.2).1
  let G : SimpleGraph L := ⟨fun s t => ∃ p, s(a p, b p) = s(s, t), ⟨fun s t ⟨p, h⟩ => ⟨p, by rw [h, Sym2.eq_swap]⟩⟩, ⟨fun s ⟨p, h⟩ => ab p (by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm)⟩⟩
  -- an edge carries a ray in both bases, and the ray determines the edge
  have ray : ∀ {s t : L}, G.Adj s t → ∃ p : P, p.1 ∈ s.1 ∧ p.1 ∈ t.1 ∧ s(a p, b p) = s(s, t) := fun {s t} ⟨p, h⟩ => ⟨p, by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [h1 ▸ pa p, h2 ▸ pb p], by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [h2 ▸ pb p, h1 ▸ pa p], h⟩
  have sq := FrameForest.noSquare (x := x) ⟨ks.ne_zero, ks.not_parallel⟩
  have orth : ∀ {s : L} {p q : V}, p ∈ s.1 → q ∈ s.1 → p ≠ q → (orthGraph x).Adj p q := fun {s p q} hp hq n => (mem_bases.1 (LB s)).1 p hp q hq n
  have same : ∀ {s t : L} {p q : V}, p ≠ q → p ∈ s.1 → q ∈ s.1 → p ∈ t.1 → q ∈ t.1 → s = t := fun {s t p q} n h1 h2 h3 h4 => Subtype.ext (two_bases ks (LB s) (LB t) n h1 h2 h3 h4)
  have turn : ∀ {r s t : L} {p q : P}, r ≠ t → s(a p, b p) = s(r, s) → s(a q, b q) = s(s, t) → p.1 ≠ q.1 := fun {r s t p q} rt h1 h2 e => by
    have e : p = q := Subtype.ext e
    rw [e, h2] at h1
    rcases Sym2.eq_iff.1 h1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    exacts [rt (k1.symm.trans k2.symm), rt k2.symm]
  have no3 : ∀ r s t, G.Adj r s → G.Adj s t → G.Adj r t → False := fun r s t h1 h2 h3 => by
    obtain ⟨p, p1, p2, ep⟩ := ray h1; obtain ⟨q, q1, q2, eq⟩ := ray h2; obtain ⟨w, w1, w2, ew⟩ := ray h3
    have pq := turn h3.ne ep eq
    have qw : q.1 ≠ w.1 := turn (r := s) (s := t) (t := r) h1.ne.symm eq (ew.trans Sym2.eq_swap)
    have pw : p.1 ≠ w.1 := turn (r := s) (s := r) (t := t) h2.ne (ep.trans Sym2.eq_swap) ew
    have bas := base_mk (orth p2 q1 pq) (orth p1 w1 pw) (orth q2 w2 qw)
    have e1 := two_bases ks (LB s) bas pq p2 q1 (by simp) (by simp)
    have e2 := two_bases ks (LB t) bas qw q2 w2 (by simp) (by simp)
    exact h2.ne (Subtype.ext (e1.trans e2.symm))
  have no4 : ∀ r s t w, r ≠ t → s ≠ w → G.Adj r s → G.Adj s t → G.Adj t w → G.Adj w r → False := fun r s t w rt sw h1 h2 h3 h4 => by
    obtain ⟨p1, a1, b1, e1⟩ := ray h1; obtain ⟨p2, a2, b2, e2⟩ := ray h2; obtain ⟨p3, a3, b3, e3⟩ := ray h3; obtain ⟨p4, a4, b4, e4⟩ := ray h4
    have n12 := turn rt e1 e2; have n23 := turn sw e2 e3; have n34 := turn rt.symm e3 e4; have n41 := turn sw.symm e4 e1
    have n13 : p1.1 ≠ p3.1 := fun k => h2.ne (same n12 b1 a2 (k ▸ a3) b2)
    have n24 : p2.1 ≠ p4.1 := fun k => h3.ne (same n23 b2 a3 (k ▸ a4) b3)
    exact sq p1 p3 p2 p4 n13 n24 (orth b1 a2 n12) (orth a1 b4 n41.symm) (orth a3 b2 n23.symm) (orth b3 a4 n34)
  have key := girth_five G no3 no4
  have cE : #P = #G.edgeFinset := by
    rw [← Fintype.card_coe P, ← card_univ]
    refine card_bij (fun p _ => s(a p, b p)) (fun p _ => SimpleGraph.mem_edgeFinset.2 ⟨p, rfl⟩) (fun p _ q _ e => ?_) fun z hz => ?_
    · by_contra n
      have n' : p.1 ≠ q.1 := fun k => n (Subtype.ext k)
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ab p (same n' (pa p) (h1 ▸ pa q) (pb p) (h2 ▸ pb q))
      · exact ab p (same n' (pa p) (h1 ▸ pb q) (pb p) (h2 ▸ pa q))
    · induction z with
      | _ s t => obtain ⟨p, h⟩ := SimpleGraph.mem_edgeFinset.1 hz; exact ⟨p, mem_univ _, h⟩
  have key : 4 * #P ^ 2 + #L ^ 2 ≤ #L ^ 3 := by rw [Fintype.card_coe] at key; rw [cE]; convert key
  refine ⟨#L, #P, ?_, cP, key⟩
  have c1 := card_filter_add_card_filter_not (s := B) fun s => v ∈ s
  have c2 := card_filter_add_card_filter_not (s := ({s ∈ B | v ∉ s} : Finset (Finset V))) fun s => Active x v s
  have e1 : ({s ∈ ({s ∈ B | v ∉ s} : Finset (Finset V)) | Active x v s} : Finset (Finset V)) = actives x v := by
    ext s; simp only [actives, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.notMem ks⟩, h.2⟩⟩
  have e2 : ({s ∈ ({s ∈ B | v ∉ s} : Finset (Finset V)) | ¬Active x v s} : Finset (Finset V)) = L := by
    ext s; simp only [L, mem_filter]; tauto
  have e3 : #{s ∈ B | v ∈ s} = mul (orthGraph x) v := rfl
  rw [e1, e2] at c2
  omega

/-! ### Section 2 -/

/-- Selections on the smaller family `Y`, without the active bases: independent, no ray of an active base. -/
def Small (x : V → E) (v : V) (S : Finset V) : Prop := Indep x S ∧ ∀ t, Active x v t → ∀ a ∈ t, a ∉ S

/-- Restoring every active base at a contact that is not selected. -/
theorem Groups.restore {S : Finset V} (h : Small x v S) (free : ∀ t, Active x v t → ∃ i, u t i ∉ S) : ∃ S' : Finset V, Indep x S' ∧ S ⊆ S' ∧ ∀ t, Active x v t → ∃ a ∈ t, a ∈ S' := by
  choose! i hi using free
  let R : Finset V := (actives x v).image fun t => F t (i t)
  have hR : ∀ {a}, a ∈ R → ∃ t, Active x v t ∧ F t (i t) = a := fun h => by
    obtain ⟨t, ht, e⟩ := mem_image.1 h; exact ⟨t, (mem_filter.1 ht).2, e⟩
  have one : ∀ {t}, Active x v t → ∀ w ∈ S, ¬(orthGraph x).Adj (F t (i t)) w := fun {t} ht w hw k => by
    rcases ((g.exc t ht).nbr _ w).1 k with e | ⟨j, -, e⟩
    · exact hi t ht (e ▸ hw)
    · exact h.2 t ht w (by rw [← g.rg_eq t ht, ← e]; exact mem_rg (F t) j) hw
  refine ⟨S ∪ R, fun a ha b hb ab o => ?_, subset_union_left, fun t ht => ⟨F t (i t), by have k := mem_rg (F t) (i t); rwa [g.rg_eq t ht] at k, mem_union_right _ (mem_image.2 ⟨t, mem_filter.2 ⟨ht.1, ht⟩, rfl⟩)⟩⟩
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact h.1 a ha b hb ab o
  · obtain ⟨t, ht, rfl⟩ := hR hb; exact one ht a ha ⟨ab.symm, by rw [real_inner_comm]; exact o⟩
  · obtain ⟨t, ht, rfl⟩ := hR ha; exact one ht b hb ⟨ab, o⟩
  · obtain ⟨t, ht, rfl⟩ := hR ha; obtain ⟨s, hs, rfl⟩ := hR hb
    have ts : t ≠ s := fun k => ab (by rw [k])
    exact no_contact Z ks n30 (g.exc t ht) (g.exc s hs) (by rw [g.rg_eq t ht, g.rg_eq s hs]; exact ts) _ _ ⟨ab, o⟩

/-- **Choices of the first kind**: a selection on `Y` that meets every base of `Y` contains a whole group of contacts. -/
theorem Groups.full {S : Finset V} (h : Small x v S) (hit : ∀ s ∈ bases (orthGraph x), ¬Active x v s → ∃ a ∈ s, a ∈ S) : ∃ t, Active x v t ∧ ∀ i, u t i ∈ S := by
  by_contra k; push Not at k
  obtain ⟨S', ind, sub, all⟩ := g.restore Z ks n30 h k
  exact no_ks ks (c := S') (fun a ha b hb => not_adj ind ha hb) fun s hs => by
    by_cases e : Active x v s
    · exact all s e
    · exact (hit s hs e).imp fun a q => ⟨q.1, sub q.2⟩

/-- **Choices of the second kind**: a selection on `Y` with `v` in it that meets every base of `Y` but one contains a whole group of contacts. -/
theorem Groups.but_one {S : Finset V} (h : Small x v S) (vS : v ∈ S) {t₀ : Finset V} (h0 : t₀ ∈ bases (orthGraph x)) (n0 : ¬Active x v t₀) (hit : ∀ s ∈ bases (orthGraph x), ¬Active x v s → s ≠ t₀ → ∃ a ∈ s, a ∈ S) : ∃ t, Active x v t ∧ ∀ i, u t i ∈ S := by
  by_contra k; push Not at k
  obtain ⟨S', ind, sub, all⟩ := g.restore Z ks n30 h k
  refine n0 ⟨h0, S', ind, sub vS, fun s hs st => ?_⟩
  by_cases e : Active x v s
  · exact all s e
  · exact (hit s hs e st).imp fun a q => ⟨q.1, sub q.2⟩

/-- **Conversely** every group occurs in a full selection on `Y` that contains `v`. -/
theorem Groups.occurs {t : Finset V} (ht : Active x v t) : ∃ S, Small x v S ∧ v ∈ S ∧ (∀ s ∈ bases (orthGraph x), ¬Active x v s → ∃ a ∈ s, a ∈ S) ∧ ∀ i, u t i ∈ S := by
  obtain ⟨-, S, ind, vS, hit⟩ := id ht
  obtain ⟨-, inS⟩ := contacts_in ks (g.exc t ht) ind (by rw [g.rg_eq t ht]; exact hit)
  have keep : ∀ {a}, a ∈ S → (∀ s, Active x v s → a ∉ s) → a ∈ S.filter fun a => ∀ s, Active x v s → a ∉ s := fun h k => mem_filter.2 ⟨h, k⟩
  refine ⟨S.filter fun a => ∀ s, Active x v s → a ∉ s, ⟨fun a ha b hb => ind a (mem_filter.1 ha).1 b (mem_filter.1 hb).1, fun s hs a as k => (mem_filter.1 k).2 s hs as⟩,
    keep vS fun s hs => hs.notMem ks, fun s hs n => ?_, fun i => keep (inS i) fun s hs => g.contact_off Z ks n30 ht hs i⟩
  obtain ⟨a, as, aS⟩ := hit s hs fun e => n (e ▸ ht)
  refine ⟨a, as, keep aS fun r hr ar => n ?_⟩
  have : s = r := by rw [← g.rg_eq r hr]; exact (g.exc r hr).only hs as (by rw [g.rg_eq r hr]; exact ar)
  rw [this]; exact hr
end

/-! ### The result -/

theorem numbers {T r e K m : ℕ} (T15 : T ≤ 15) (r1 : 1 ≤ r) (h1 : 16 + r ≤ T + e) (h2 : K + e + r = T) (h3 : 3 * e ≤ m + 1) (h4 : 4 * m ^ 2 + K ^ 2 ≤ K ^ 3) :
    (T = 14 ∧ r = 1 ∧ (e = 4 ∨ e = 3)) ∨ (T = 15 ∧ r = 2 ∧ (e = 4 ∨ e = 3)) ∨ (T = 15 ∧ r = 1 ∧ (e = 4 ∨ e = 3 ∨ e = 2)) := by
  have hm : 4 * (3 * e - 1) ^ 2 + K ^ 2 ≤ K ^ 3 := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _) h4
  have e13 : e ≤ 14 := by omega
  have K13 : K ≤ 14 := by omega
  have : e ≤ 4 ∧ (e = 4 → 9 ≤ K) := by
    have Ke : K ≤ 14 - e := by omega
    clear h1 h2 h3 h4
    interval_cases e <;> interval_cases K <;> simp at hm ⊢
  omega

/-- **Section 1 of 107zzi.**  A ray-critical system of at most 30 rays and 15 bases, and a ray `v` in no generating selection with exactly one miss: the numbers of bases, of bases through `v` and
of active bases are in the table, and sections 1 and 2 hold for the contacts of the active bases. -/
theorem table (O : Theorem107zzf) (Z : ForcedOne.OneNeeds 25) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (T15 : #(bases (orthGraph x)) ≤ 15) (fail : ¬Generated x v) :
    (#(bases (orthGraph x)) = 14 ∧ mul (orthGraph x) v = 1 ∧ (#(actives x v) = 4 ∨ #(actives x v) = 3)) ∨ (#(bases (orthGraph x)) = 15 ∧ mul (orthGraph x) v = 2 ∧ (#(actives x v) = 4 ∨ #(actives x v) = 3)) ∨
    (#(bases (orthGraph x)) = 15 ∧ mul (orthGraph x) v = 1 ∧ (#(actives x v) = 4 ∨ #(actives x v) = 3 ∨ #(actives x v) = 2)) := by
  obtain ⟨F, u, g⟩ := groups (exceptional O rc n30 T15 fail)
  obtain ⟨K, m, h2, h3, h4⟩ := g.edges Z rc.ks n30
  have r1 : 1 ≤ mul (orthGraph x) v := by
    obtain ⟨t, ht, vt⟩ := SixUntouched.covered_of rc v
    exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩
  exact numbers T15 r1 (count rc.ks T15) h2 h3 h4

/-- **Without any search of 107zzi**: every ray is in a generating selection with exactly one miss through thirteen bases, every shared ray at fourteen, and every ray in three or more bases at fifteen. -/
theorem prescribed (O : Theorem107zzf) (Z : ForcedOne.OneNeeds 25) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30)
    (h : #(bases (orthGraph x)) ≤ 13 ∨ #(bases (orthGraph x)) = 14 ∧ 2 ≤ mul (orthGraph x) v ∨ #(bases (orthGraph x)) = 15 ∧ 3 ≤ mul (orthGraph x) v) : Generated x v := by
  by_contra fail
  have := table O Z rc n30 (by omega) fail
  omega
end PrescribedRay
