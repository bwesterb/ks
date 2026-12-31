import FiveMoreRays.Leaf
import FiveMoreRays.Reduce2
import FiveMoreRays.Chunk

/-! # The search finds every counterexample -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays.Machine

variable {Y : Type} {y : Y → E} {S : Sy} {l : ℕ → Y} {H : Geo S y l}

/-- The list `L` holds every remaining ray that can be constructed. -/
def Covers (H : Geo S y l) (p : ℕ → Y) (k : ℕ) (M : Set Y) (L : List En) : Prop :=
  ∀ r ∈ M \ TS p k, Constructible y (TS p k) r → ∃ e ∈ L, EnOK H p k e r

variable {adj : ℕ → ℕ → Bool} (h : SyOK S adj) (ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ adj i j = true) {M : Set Y} {u : Y}
include h ha

/-- **Soundness of the search.** -/
theorem search_false (O : List En) (h2 : TwoPairs y (TS l S.n)) : ∀ (d : ℕ) (p : ℕ → Y) (T : St) (m : ℕ) (L : List En), m + d = 3 →
    Inv H p T m → Least y (TS p S.n) M 5 u → TS p (S.n + m) ⊆ M → (M \ TS p (S.n + m)).Finite → (M \ TS p (S.n + m)).ncard + m ≤ 5 →
    (d = 0 → 1 ≤ (M \ TS p (S.n + m)).ncard) → Comp H p (S.n + m) (app T.qs O) → Covers H p (S.n + m) M L →
    search S O d T L = true → False := by
  intro d
  induction d with
  | zero =>
    intro p T m L hd I hL hTM hfin hcard h1 hc hN hf
    have := h1 rfl
    exact leaf_false h ha I hL hN hc (by omega) (by omega) hTM hf
  | succ d ih =>
    intro p T m L hd I hL hTM hfin hcard _ hc hN hf
    have hn3 := h.n3
    have hSM : TS p S.n ⊆ TS p (S.n + m) := fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
    obtain ⟨f1, f2⟩ := c6 (show and (allPartners S T) (and (allR (app T.qs O) (last S T)) (walk (search S O d) S T L)) = true from hf)
    obtain ⟨f2, f3⟩ := c6 f2
    have hz := allPartners_zero h I f1
    have hne : (TS p S.n).Nonempty := ⟨p 0, mem_TS (by omega)⟩
    by_cases c0 : (M \ TS p (S.n + m)).ncard = 0
    · rw [Set.ncard_eq_zero hfin, Set.sdiff_eq_empty] at c0
      have e : TS p (S.n + m) = M := hTM.antisymm c0
      obtain ⟨c, hc, huc⟩ := hz u (e ▸ hL.mem)
      exact huc (hL.stuck c (e ▸ hc))
    by_cases c1 : (M \ TS p (S.n + m)).ncard = 1
    · obtain ⟨r, hR⟩ := Set.ncard_eq_one.1 c1
      have hrm : r ∈ M \ TS p (S.n + m) := by rw [hR]; rfl
      exact one_false h ha I hL hc (by omega) hrm.2 (by rw [Set.insert_eq, ← hR, Set.sdiff_union_of_subset hTM]) fun e he _ =>
        (allR_iff _ _).1 f2 e he
    -- a ray that can be constructed
    have hex : ∃ r ∈ M \ TS p (S.n + m), Constructible y (TS p (S.n + m)) r := by
      by_contra hno
      push Not at hno
      have c5 : (M \ TS p (S.n + m)).ncard = 2 ∨ (M \ TS p (S.n + m)).ncard = 3 ∨ (M \ TS p (S.n + m)).ncard = 4 ∨
          (M \ TS p (S.n + m)).ncard = 5 := by omega
      rcases c5 with c | c | c | c
      · obtain ⟨q, r, hqr, hR⟩ := Set.ncard_eq_two.1 c
        obtain ⟨x, hx, hxu⟩ : ∃ x ∈ M \ TS p (S.n + m), x ≠ u := by
          by_cases e : q = u
          · exact ⟨r, by rw [hR]; simp, fun e' => hqr (e.trans e'.symm)⟩
          · exact ⟨q, by rw [hR]; simp, e⟩
        obtain ⟨a, ha', b, hb', ab, o1, o2⟩ := hL.two H.hy hSM hno hx hxu
        rw [hR] at hx ha' hb'
        have e1 := one' H.hy o1
        have e2 := one' H.hy o2
        rcases hx with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first
          | exact ab rfl | exact e1 rfl | exact e2 rfl
      · exact hL.not_three H.hy hSM hTM hno hne c hz (allPartners_few h I f1)
      · exact hL.not_four H.hy hSM hTM hno c hz
      · obtain rfl : m = 0 := by omega
        have e : TS p (S.n + 0) = TS l S.n := by
          ext x; constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (I.base i hi).symm⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, I.base i hi⟩
        refine hL.not_five H.hy hSM hTM hno c hz (e ▸ h2) ?_
        have hsub : (({p 0, p 1, p 2} : Set Y)) ⊆ TS p (S.n + 0) := by
          rintro _ (rfl | rfl | rfl)
          exacts [mem_TS (by omega), mem_TS (by omega), mem_TS (by omega)]
        have hf2 : (TS p (S.n + 0)).Finite := (Set.finite_lt_nat (S.n + 0)).image p |>.subset fun x ⟨i, hi, e⟩ => ⟨i, hi, e⟩
        have h3 : ({p 0, p 1, p 2} : Set Y).ncard = 3 := Set.ncard_eq_three.2
          ⟨_, _, _, fun e => by have := I.inj 0 (by omega) 1 (by omega) e; omega,
            fun e => by have := I.inj 0 (by omega) 2 (by omega) e; omega,
            fun e => by have := I.inj 1 (by omega) 2 (by omega) e; omega, rfl⟩
        rw [← h3]; exact Set.ncard_le_ncard hsub hf2
    have walk_false : ∀ L : List En, Covers H p (S.n + m) M L → walk (search S O d) S T L = true → False := by
      intro L
      induction L with
      | nil =>
        intro hN _
        obtain ⟨r, hr, hr'⟩ := hex
        obtain ⟨e, he, -⟩ := hN r hr hr'
        simp at he
      | cons e es ih2 =>
        intro hN hw
        obtain ⟨hb, hw⟩ := c2 (show cond (search S O d (Machine.push S T e) (app es (news S (Machine.push S T e))))
          (walk (search S O d) S T es) false = true from hw)
        by_cases hr : ∃ r ∈ M \ TS p (S.n + m), EnOK H p (S.n + m) e r
        · obtain ⟨r, hrm, hee⟩ := hr
          have hr' : ∀ i < S.n + m, p i ≠ r := fun i hi e => hrm.2 ⟨i, hi, e⟩
          have I' := I.push h ha (by omega) hee hr'
          have old : ∀ i < S.n + m, Function.update p (S.n + m) r i = p i := fun i hi => Function.update_of_ne (by omega) _ _
          have eT : TS (Function.update p (S.n + m) r) (S.n + (m + 1)) = insert r (TS p (S.n + m)) := by rw [← add_assoc, TS_update]
          have eD : M \ insert r (TS p (S.n + m)) = (M \ TS p (S.n + m)) \ {r} := by
            ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have eN : ((M \ TS p (S.n + m)) \ {r}).ncard = (M \ TS p (S.n + m)).ncard - 1 := Set.ncard_sdiff_singleton_of_mem hrm
          refine ih _ _ (m + 1) _ (by omega) I' ?_ ?_ ?_ ?_ ?_ (hc.push h ha I (by omega) hee hr') ?_ hb
          · rw [TS_update_n (by omega)]; exact hL
          · rw [eT]; exact Set.insert_subset hrm.1 hTM
          · rw [eT, eD]; exact hfin.sdiff
          · rw [eT, eD, eN]; omega
          · intro _; rw [eT, eD, eN]; omega
          · rintro s ⟨hsM, hsT⟩ ⟨a, ha', b, hb', ab, o1, o2⟩
            have hsT' : ∀ i < S.n + (m + 1), Function.update p (S.n + m) r i ≠ s := fun i hi e => hsT ⟨i, hi, e⟩
            have nw : ∀ a ∈ TS p (S.n + m), Orth y s a → Orth y s r → ∃ e' ∈ news S (Machine.push S T e),
                EnOK H (Function.update p (S.n + m) r) (S.n + (m + 1)) e' s := by
              rintro _ ⟨i, hi, rfl⟩ q1 q2
              exact news_spec h I' hsT' hi (by rw [old i hi]; exact q1) (by rw [Function.update_self]; exact q2)
            rw [eT] at ha' hb' hsT
            rcases ha' with rfl | ha' <;> rcases hb' with rfl | hb'
            · exact absurd rfl ab
            · obtain ⟨e', h1, h2⟩ := nw b hb' o2 o1
              exact ⟨e', (mem_app _ _ _).2 (Or.inr h1), h2⟩
            · obtain ⟨e', h1, h2⟩ := nw a ha' o1 o2
              exact ⟨e', (mem_app _ _ _).2 (Or.inr h1), h2⟩
            · obtain ⟨e', h1, h2⟩ := hN s ⟨hsM, fun hh => hsT (Or.inr hh)⟩ ⟨a, ha', b, hb', ab, o1, o2⟩
              rcases List.mem_cons.1 h1 with rfl | h1
              · exact absurd (h2.unique hee) fun e => hsT (Or.inl e)
              · exact ⟨e', (mem_app _ _ _).2 (Or.inl h1), h2.mono (by omega) old⟩
        · refine ih2 (fun r hr1 hr2 => ?_) hw
          obtain ⟨e', h1, h2⟩ := hN r hr1 hr2
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact absurd ⟨r, hr1, h2⟩ hr
          · exact ⟨e', h1, h2⟩
    exact walk_false L hN f3

omit h ha in
/-- A least counterexample exists as soon as there is one. -/
lemma exists_least [Finite Y] {S0 : Set Y} (hcard : ((Set.univ : Set Y) \ S0).ncard ≤ 5) (hno : ¬EveryZero y Set.univ) :
    ∃ M u, Least y S0 M 5 u := by
  classical
  have ex : ∃ k, ∃ M : Set Y, S0 ⊆ M ∧ M.ncard = k ∧ ¬EveryZero y M := ⟨_, Set.univ, Set.subset_univ _, rfl, hno⟩
  obtain ⟨M, h1, h2, h3⟩ := Nat.find_spec ex
  unfold EveryZero at h3
  push Not at h3
  obtain ⟨u, hu, hu'⟩ := h3
  refine ⟨M, u, h1, (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) (Set.toFinite _)).trans hcard, hu, hu', ?_⟩
  intro T hT hTM hne
  by_contra hh
  have := Set.ncard_lt_ncard (hTM.ssubset_of_ne hne) (Set.toFinite _)
  exact Nat.find_min ex (h2 ▸ this) ⟨T, hT, rfl, hh⟩

/-- **The search decides**: no system with at most five more rays forces a one. -/
theorem free_of_search [Finite Y] {T0 : St} {O L : List En} (h2 : TwoPairs y (TS l S.n)) (I : Inv H l T0 0) (hc : Comp H l S.n (app T0.qs O))
    (hN : Covers H l S.n Set.univ L) (hf : search S O 3 T0 L = true) (hcard : ((Set.univ : Set Y) \ TS l S.n).ncard ≤ 5) :
    EveryZero y Set.univ := by
  by_contra hno
  obtain ⟨M, u, hL⟩ := exists_least hcard hno
  refine search_false h ha O h2 3 l T0 0 L rfl I hL hL.sub (Set.toFinite _) hL.small (by simp) hc ?_ hf
  intro r hr
  exact hN r ⟨Set.mem_univ _, hr.2⟩

end FiveMoreRays.Machine
