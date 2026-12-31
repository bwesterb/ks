import FourTrees.Walks

/-! # Section 1: the groups and their number -/

open SimpleGraph IntegralTurns
open Classical

namespace FourTrees

variable {V Φ : Type} [Fintype Φ] {mem : V → Φ → Prop} {S : Φ → Φ → Prop} {K : V → Φ → Prop} {I : V → Φ → Φ → Prop}

/-- Frames of one group are in one class. -/
theorem group_class (he : Equivalence S) {F G : Φ} (h : groupOf mem S F = groupOf mem S G) : S F G := by
  obtain ⟨p⟩ := ConnectedComponent.eq.1 h
  induction p with
  | nil => exact he.refl _
  | cons e p ih => exact he.trans e.2.1 (ih (ConnectedComponent.eq.2 p.reachable))

/-- Two frames of one class with a common ray are in one group. -/
theorem group_of_common (he : Equivalence S) {F G : Φ} {v : V} (h : S F G) (h1 : mem v F) (h2 : mem v G) : groupOf mem S F = groupOf mem S G := by
  by_cases e : F = G
  · rw [e]
  · exact ConnectedComponent.eq.2 (Adj.reachable (show (linkGraph mem S).Adj F G from ⟨e, h, he.symm h, v, h1, h2⟩))

/-- In a group of two or more frames every frame has a ray in common with another frame of its class. -/
theorem exists_link {F : Φ} (h : size mem S (groupOf mem S F) ≠ 1) : ∃ G, F ≠ G ∧ S F G ∧ ∃ v, mem v F ∧ mem v G := by
  by_contra hn
  push Not at hn
  refine h (Finset.card_eq_one.2 ⟨F, Finset.ext fun G => ?_⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  obtain ⟨p⟩ := ConnectedComponent.eq.1 e.symm
  cases p with
  | nil => rfl
  | cons a p => obtain ⟨v, a1, a2⟩ := a.2.2.2; exact absurd a2 (hn _ a.1 a.2.1 v a1)

theorem size_pos (F : Φ) : 0 < size mem S (groupOf mem S F) := Finset.card_pos.2 ⟨F, by simp⟩

/-- Three different frames of one group of at most three make it full. -/
theorem full_of_three {F A B C : Φ} (h : size mem S (groupOf mem S F) ≤ 3) (hA : groupOf mem S A = groupOf mem S F) (hB : groupOf mem S B = groupOf mem S F)
    (hC : groupOf mem S C = groupOf mem S F) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) : Full mem S F := by
  refine le_antisymm h ?_
  rw [← Finset.card_eq_three.2 ⟨A, B, C, ab, ac, bc, rfl⟩]
  refine Finset.card_le_card fun D hD => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rcases hD with rfl | rfl | rfl <;> assumption

/-- **A class has at most one frame in each tree**, so a group has at most `t` frames. -/
theorem size_le (hr : Rigid mem S) (hK : Thin mem S K) [Finite (keptGraph K).ConnectedComponent] (c : Group mem S) : size mem S c ≤ trees K := by
  have := Fintype.ofFinite (keptGraph K).ConnectedComponent
  rw [trees, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun F => (keptGraph K).connectedComponentMk (.inr F)) (fun _ _ => Finset.mem_univ _) fun F hF G hG e => ?_
  have hF := (Finset.mem_filter.1 (Finset.mem_coe.1 hF)).2
  have hG := (Finset.mem_filter.1 (Finset.mem_coe.1 hG)).2
  exact hK.same_tree hr (ConnectedComponent.eq.1 e) (group_class hr.equiv (hF.trans hG.symm))

/-- **A full group has a frame in each of the three trees.** -/
theorem meets (hr : Rigid mem S) (hK : Thin mem S K) [Finite (keptGraph K).ConnectedComponent] (h3 : trees K = 3) {G : Φ} (hG : Full mem S G) (u : V ⊕ Φ) :
    ∃ G', groupOf mem S G' = groupOf mem S G ∧ (keptGraph K).Reachable u (.inr G') := by
  have := Fintype.ofFinite (keptGraph K).ConnectedComponent
  let A : Finset Φ := {F | groupOf mem S F = groupOf mem S G}
  have inj : Set.InjOn (fun F => (keptGraph K).connectedComponentMk (.inr F)) (A : Set Φ) := fun F hF H hH e => by
    have hF := (Finset.mem_filter.1 (Finset.mem_coe.1 hF)).2
    have hH := (Finset.mem_filter.1 (Finset.mem_coe.1 hH)).2
    exact hK.same_tree hr (ConnectedComponent.eq.1 e) (group_class hr.equiv (hF.trans hH.symm))
  have all : A.image (fun F => (keptGraph K).connectedComponentMk (.inr F)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn inj, ← Nat.card_eq_fintype_card]
    exact hG.trans h3.symm
  obtain ⟨G', h1, h2⟩ := Finset.mem_image.1 (all ▸ Finset.mem_univ ((keptGraph K).connectedComponentMk u))
  exact ⟨G', (Finset.mem_filter.1 h1).2, ConnectedComponent.eq.1 h2.symm⟩

variable [Fintype V]

theorem left_card (he : Equivalence S) (hI : Agrees mem S I) (hK : Selection mem I K) : (left mem K).card = ∑ v, delta mem I v := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(delta_eq he hI hK v).1]
  refine Finset.card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q hq q' hq' e => ?_) fun F hF => ?_
  · obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hq
    simpa [left, mem_framesAt] using h1
  · exact Prod.ext ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm) e
  · simp only [Finset.mem_sdiff, mem_framesAt] at hF
    exact ⟨(v, F), by simpa [left] using hF, rfl⟩

/-- **A group of `g ≤ 3` frames has at most `g - 1` incidences that are left out.**  `tri`: no ring of three frames. -/
theorem group_left (hr : Rigid mem S) (hI : Agrees mem S I) (hK : Selection mem I K)
    (tri : ∀ F G H a b c, F ≠ G → G ≠ H → F ≠ H → mem a F → mem a G → mem b G → mem b H → mem c H → mem c F → mem a H)
    (c : Group mem S) (hc : size mem S c ≤ 3) (h1 : 0 < size mem S c) : {q ∈ left mem K | groupOf mem S q.2 = c}.card + 1 ≤ size mem S c := by
  have he := hr.equiv
  have hT := hK.thin hI
  -- the kept partner of an incidence that is left out
  have prt : ∀ q ∈ (left mem K).filter fun q => groupOf mem S q.2 = c, mem q.1 q.2 ∧ ¬K q.1 q.2 ∧ groupOf mem S q.2 = c ∧
      ∃ G, K q.1 G ∧ mem q.1 G ∧ groupOf mem S G = c ∧ G ≠ q.2 := fun q hq => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hq
    simp only [left, Finset.mem_filter, Finset.mem_univ, true_and] at a1
    obtain ⟨G, b1, b2⟩ := hK.one _ _ a1.1
    have b3 := hK.sub _ _ b1
    exact ⟨a1.1, a1.2, a2, G, b1, b3, (group_of_common he ((hI _ _ _ a1.1 b3).1 b2) a1.1 b3).symm.trans a2, fun e => a1.2 (e ▸ b1)⟩
  have only : ∀ v F G, K v F → K v G → groupOf mem S F = c → groupOf mem S G = c → F = G := fun v F G a b d e =>
    hT.only v F G a b (group_class he (d.trans e.symm))
  have mm : ∀ F, groupOf mem S F = c ↔ F ∈ (Finset.univ.filter fun F => groupOf mem S F = c) := fun F => by simp
  generalize (left mem K).filter (fun q => groupOf mem S q.2 = c) = L at prt ⊢
  unfold size at hc h1 ⊢
  generalize hA : (Finset.univ.filter fun F => groupOf mem S F = c) = A at hc h1 mm ⊢
  simp only [mm] at prt only
  clear mm hA
  have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases this with e | e | e <;> rw [e]
  · -- one frame
    obtain ⟨F, rfl⟩ := Finset.card_eq_one.1 e
    have : L = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨-, -, a, G, -, -, b, d⟩ := prt q hq
      rw [Finset.mem_singleton] at a b
      exact d (b.trans a.symm)
    simp [this]
  · -- two frames
    obtain ⟨F, G, hne, rfl⟩ := Finset.card_eq_two.1 e
    have : L.card ≤ 1 := Finset.card_le_one.2 fun q hq q' hq' => by
      obtain ⟨a1, a2, a3, H, a4, a5, a6, a7⟩ := prt q hq
      obtain ⟨b1, b2, b3, H', b4, b5, b6, b7⟩ := prt q' hq'
      obtain ⟨v, X⟩ := q
      obtain ⟨w, X'⟩ := q'
      simp only [Finset.mem_insert, Finset.mem_singleton] at a3 a6 b3 b6
      dsimp only at *
      have vw : v = w := by
        rcases a3 with rfl | rfl <;> rcases a6 with rfl | rfl <;> rcases b3 with rfl | rfl <;> rcases b6 with rfl | rfl <;>
          first | exact absurd rfl a7 | exact absurd rfl b7 | exact hr.once _ _ a7 v w a5 a1 b5 b1 | exact hr.once _ _ a7 v w a5 a1 b1 b5
      subst vw
      rcases a3 with rfl | rfl <;> rcases b3 with rfl | rfl
      · rfl
      · rcases a6 with rfl | rfl
        exacts [absurd rfl a7, absurd a4 b2]
      · rcases a6 with rfl | rfl
        exacts [absurd a4 b2, absurd rfl a7]
      · rfl
    omega
  · -- three frames
    -- the frame of the group that is neither in the incidence nor its partner
    have third : ∀ q : V × Φ, ∃ T, q ∈ L → T ∈ A ∧ T ≠ q.2 ∧ ∃ G, K q.1 G ∧ mem q.1 G ∧ G ∈ A ∧ G ≠ q.2 ∧ G ≠ T ∧ ∀ X ∈ A, X = T ∨ X = q.2 ∨ X = G := fun q => by
      by_cases hq : q ∈ L
      · obtain ⟨a1, a2, a3, H, a4, a5, a6, a7⟩ := prt q hq
        have : ((A.erase q.2).erase H).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨a7, a6⟩), Finset.card_erase_of_mem a3, e]
        obtain ⟨T, hT⟩ := Finset.card_eq_one.1 this
        have t := Finset.mem_erase.1 (hT ▸ Finset.mem_singleton_self T : T ∈ (A.erase q.2).erase H)
        have t' := Finset.mem_erase.1 t.2
        refine ⟨T, fun _ => ⟨t'.2, t'.1, H, a4, a5, a6, a7, t.1.symm, fun X hX => ?_⟩⟩
        by_contra hn
        push Not at hn
        exact hn.1 (Finset.mem_singleton.1 (hT ▸ Finset.mem_erase.2 ⟨hn.2.2, Finset.mem_erase.2 ⟨hn.2.1, hX⟩⟩))
      · exact ⟨q.2, fun h => absurd h hq⟩
    choose T hT' using third
    have inj : Set.InjOn T (L : Set (V × Φ)) := by
      intro q hq q' hq' h
      obtain ⟨a1, a2, a3, -⟩ := prt q hq
      obtain ⟨b1, b2, b3, -⟩ := prt q' hq'
      obtain ⟨-, c2, G, c3, c4, c5, c6, c7, c8⟩ := hT' q hq
      obtain ⟨-, d2, G', d3, d4, d5, d6, d7, d8⟩ := hT' q' hq'
      rw [← h] at d2 d7
      have x1 := (c8 _ b3).resolve_left d2.symm
      have x2 := (c8 _ d5).resolve_left d7
      obtain ⟨v, X⟩ := q
      obtain ⟨w, X'⟩ := q'
      dsimp only at *
      have vw : v = w := by
        rcases x1 with rfl | rfl <;> rcases x2 with rfl | rfl
        · exact absurd rfl d6
        · exact hr.once _ _ c6 v w c4 a1 d4 b1
        · exact hr.once _ _ c6 v w c4 a1 b1 d4
        · exact absurd rfl d6
      subst vw
      rcases x1 with rfl | rfl
      · rfl
      · exact absurd c3 b2
    have le : L.card ≤ A.card := Finset.card_le_card_of_injOn T (fun q hq => (hT' q hq).1) inj
    rcases Nat.lt_or_ge L.card A.card with lt | ge
    · omega
    exfalso
    have sur : ∀ X ∈ A, ∃ q ∈ L, T q = X := fun X hX => by
      have := Finset.eq_of_subset_of_card_le (s := L.image T) (t := A) (Finset.image_subset_iff.2 fun q hq => (hT' q hq).1)
        (by rw [Finset.card_image_of_injOn inj]; exact ge)
      exact Finset.mem_image.1 (this ▸ hX)
    -- each pair of frames has a ray in common, and one of the two frames is kept there and the other not
    have pair : ∀ X ∈ A, ∃ v F G, F ∈ A ∧ G ∈ A ∧ F ≠ X ∧ G ≠ X ∧ F ≠ G ∧ mem v F ∧ mem v G ∧ K v G ∧ ¬K v F ∧ ∀ Z ∈ A, Z ≠ X → Z = F ∨ Z = G := by
      intro X hX
      obtain ⟨q, hq, rfl⟩ := sur X hX
      obtain ⟨a1, a2, a3, -⟩ := prt q hq
      obtain ⟨-, c2, G, c3, c4, c5, c6, c7, c8⟩ := hT' q hq
      exact ⟨q.1, q.2, G, a3, c5, c2.symm, c7, c6.symm, a1, c4, c3, a2, fun Z hZ h => (c8 Z hZ).resolve_left h⟩
    obtain ⟨P, Q, R, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 e
    have both : ∀ X ∈ ({P, Q, R} : Finset Φ), ∀ Y ∈ ({P, Q, R} : Finset Φ), ∀ Z ∈ ({P, Q, R} : Finset Φ), X ≠ Y → X ≠ Z → Y ≠ Z →
        ∃ v, mem v Y ∧ mem v Z ∧ (K v Y ∧ ¬K v Z ∨ K v Z ∧ ¬K v Y) := by
      intro X hX Y hY Z hZ xy xz yz
      obtain ⟨v, F, G, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := pair X hX
      rcases a10 Y hY xy.symm with rfl | rfl <;> rcases a10 Z hZ xz.symm with rfl | rfl
      · exact absurd rfl yz
      · exact ⟨v, a6, a7, Or.inr ⟨a8, a9⟩⟩
      · exact ⟨v, a7, a6, Or.inl ⟨a8, a9⟩⟩
      · exact absurd rfl yz
    have hP : P ∈ ({P, Q, R} : Finset Φ) := by simp
    have hQ : Q ∈ ({P, Q, R} : Finset Φ) := by simp
    have hR : R ∈ ({P, Q, R} : Finset Φ) := by simp
    obtain ⟨u, u1, u2, u3⟩ := both R hR P hP Q hQ pr.symm qr.symm pq
    obtain ⟨v, v1, v2, v3⟩ := both P hP Q hQ R hR pq pr qr
    obtain ⟨w, w1, w2, w3⟩ := both Q hQ P hP R hR pq.symm qr pr
    have u4 := tri P Q R u v w pq qr pr u1 u2 v1 v2 w2 w1
    have e1 := hr.once Q R qr v u v1 v2 u2 u4
    have e2 := hr.once P R pr w u w1 w2 u1 u4
    subst e1; subst e2
    have o1 := fun a b => only w P Q a b hP hQ
    have o2 := fun a b => only w Q R a b hQ hR
    have o3 := fun a b => only w P R a b hP hR
    tauto

/-- **The count of section 1**: with `a` full groups and `s` groups of one frame, `a + F ≥ s + 2 D`; the full groups have `3 a` frames. -/
theorem count_groups (hr : Rigid mem S) (hI : Agrees mem S I) (hK : Selection mem I K)
    (tri : ∀ F G H a b c, F ≠ G → G ≠ H → F ≠ H → mem a F → mem a G → mem b G → mem b H → mem c H → mem c F → mem a H)
    (h3 : ∀ c, size mem S c ≤ 3) : ∃ a : ℕ, ({F | Full mem S F} : Finset Φ).card = 3 * a ∧
    ({F | size mem S (groupOf mem S F) = 1} : Finset Φ).card + 2 * ∑ v, delta mem I v ≤ a + Fintype.card Φ ∧
    3 * a + ({F | size mem S (groupOf mem S F) = 1} : Finset Φ).card ≤ Fintype.card Φ := by
  have := Fintype.ofFinite (Group mem S)
  have fib : ∀ n : ℕ, ({F | size mem S (groupOf mem S F) = n} : Finset Φ).card = n * ({c | size mem S c = n} : Finset (Group mem S)).card := fun n => by
    rw [Finset.card_eq_sum_card_fiberwise (f := groupOf mem S) (t := ({c | size mem S c = n} : Finset (Group mem S)))
      fun F hF => by simpa using hF, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := (Finset.mem_filter.1 hc).2
    rw [Finset.filter_filter]
    refine Eq.trans ?_ hc
    unfold size
    congr 1; ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hc, h⟩⟩
  have e1 := fib 1
  have e3 : ({F | Full mem S F} : Finset Φ).card = 3 * ({c | size mem S c = 3} : Finset (Group mem S)).card := by
    convert fib 3; exact Iff.rfl
  rw [one_mul] at e1
  refine ⟨_, e3, ?_, ?_⟩
  · have a1 : Fintype.card Φ = ∑ c : Group mem S, size mem S c := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := groupOf mem S) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
      rfl
    have a2 : ∑ v, delta mem I v = ∑ c : Group mem S, {q ∈ left mem K | groupOf mem S q.2 = c}.card := by
      rw [← left_card hr.equiv hI hK,
        Finset.card_eq_sum_card_fiberwise (f := fun q : V × Φ => groupOf mem S q.2) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    rw [e1, a1, a2, Finset.mul_sum, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have p : 0 < size mem S c := by
      induction c using ConnectedComponent.ind with
      | _ F => exact size_pos F
    have g := group_left hr hI hK tri c (h3 c) p
    have := h3 c
    split_ifs <;> omega
  · rw [← e3, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · rw [Finset.disjoint_left]
      intro F h h'
      have h : size mem S (groupOf mem S F) = 3 := (Finset.mem_filter.1 h).2
      have h' := (Finset.mem_filter.1 h').2
      omega

end FourTrees
