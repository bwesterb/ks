import DoubleMisses.Statement

/-! # Disjoint edges and odd cycles from a partial matching -/

open Finset

namespace DoubleMisses

variable {α : Type} [Fintype α] [DecidableEq α] {R : α → α → Prop}

/-- A sign that changes along every even cycle. -/
theorem parity (σ : Equiv.Perm α) : ∃ f : α → Bool, ∀ B, Even (Function.minimalPeriod σ B) → f (σ B) = !f B := by
  classical
  let r : α → α := fun B => Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) B)
  have hr : ∀ B, σ.SameCycle (r B) B := fun B => Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) B))
  have rs : ∀ B, r (σ B) = r B := fun B => by
    have : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ B) = Quotient.mk _ B := Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ B))
    simp only [r, this]
  have ex : ∀ B, ∃ k : ℕ, σ^[k] (r B) = B := fun B => by
    obtain ⟨k, -, h⟩ := (hr B).exists_pow_eq'
    exact ⟨k, by rw [← Equiv.Perm.coe_pow]; exact h⟩
  choose k hk using ex
  refine ⟨fun B => decide (Even (k B)), fun B ev => ?_⟩
  have h1 : σ^[k B + 1] (r B) = σ B := by rw [Function.iterate_succ_apply', hk]
  have h2 : σ^[k (σ B)] (r B) = σ B := by have := hk (σ B); rwa [rs] at this
  have per : Function.minimalPeriod σ (r B) = Function.minimalPeriod σ B := by
    have p : ∀ n z, Function.minimalPeriod σ (σ^[n] z) = Function.minimalPeriod σ z := fun n z => Function.minimalPeriod_apply_iterate (Function.Injective.mem_periodicPts σ.injective z) n
    rw [← p (k B) (r B), hk]
  have pp := Function.minimalPeriod_pos_of_mem_periodicPts (Function.Injective.mem_periodicPts σ.injective (r B))
  have md : (k B + 1) ≡ k (σ B) [MOD Function.minimalPeriod σ (r B)] := by
    refine (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ pp) (Nat.mod_lt _ pp)).1 ?_
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq]; exact h1.trans h2.symm
  rw [per] at md
  have e : (k B + 1) % 2 = k (σ B) % 2 := md.of_dvd ev.two_dvd
  have : Even (k (σ B)) ↔ ¬Even (k B) := by rw [Nat.even_iff, Nat.even_iff]; omega
  by_cases q : Even (k B)
  · simp only [this, q]; simp
  · simp only [this, q]; simp

/-- Even cycles split into disjoint edges. -/
theorem split (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a) {U : Finset α} (σ : Equiv.Perm α) (h : ∀ B ∈ U, σ B ∈ U ∧ R B (σ B)) : Covered R U := by
  classical
  obtain ⟨f, hf⟩ := parity σ
  have pa : ∀ z, Function.minimalPeriod σ (σ z) = Function.minimalPeriod σ z := fun z => Function.minimalPeriod_apply (Function.Injective.mem_periodicPts σ.injective z)
  have ps : ∀ z, Function.minimalPeriod σ (σ.symm z) = Function.minimalPeriod σ z := fun z => by rw [← pa (σ.symm z), σ.apply_symm_apply]
  have inv : ∀ B ∈ U, σ.symm B ∈ U := fun B hB => by
    have im : U.image σ = U := eq_of_subset_of_card_le (fun z hz => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hz; exact (h w hw).1) (card_image_of_injective _ σ.injective).ge
    obtain ⟨w, hw, e⟩ := mem_image.1 (by rw [im]; exact hB : B ∈ U.image σ)
    rw [← e, σ.symm_apply_apply]; exact hw
  let g : α → α := fun B => if Even (Function.minimalPeriod σ B) ∧ f B = false then σ.symm B else σ B
  have pg : ∀ B, Function.minimalPeriod σ (g B) = Function.minimalPeriod σ B := fun B => by simp only [g]; split_ifs; exacts [ps B, pa B]
  have gg : ∀ B, Even (Function.minimalPeriod σ B) → g (g B) = B := fun B ev => by
    by_cases q : f B = false
    · have e1 : g B = σ.symm B := ite_eq_left ⟨ev, q⟩
      have := hf (σ.symm B) (by rw [ps]; exact ev); rw [σ.apply_symm_apply, q] at this
      have n : f (σ.symm B) ≠ false := fun k => by rw [k] at this; simp at this
      rw [e1]; simp only [g]; rw [ite_eq_right fun k => n k.2, σ.apply_symm_apply]
    · have e1 : g B = σ B := ite_eq_right fun k => q k.2
      have := hf B ev
      have q' : f (σ B) = false := by rw [this]; simpa using q
      rw [e1]; simp only [g]; rw [ite_eq_left ⟨by rw [pa]; exact ev, q'⟩, σ.symm_apply_apply]
  have od : ∀ B, ¬Even (Function.minimalPeriod σ B) → g B = σ B := fun B n => ite_eq_right fun k => n k.1
  have inj : Function.Injective g := fun a b e => by
    have pe : Function.minimalPeriod σ a = Function.minimalPeriod σ b := by rw [← pg a, ← pg b, e]
    by_cases q : Even (Function.minimalPeriod σ a)
    · rw [← gg a q, ← gg b (pe ▸ q), e]
    · rw [od a q, od b (pe ▸ q)] at e; exact σ.injective e
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 inj), fun B hB => ?_⟩
  have rg : g B ∈ U ∧ R B (g B) := by
    simp only [g]; split_ifs
    · have i := inv B hB; have := (h _ i).2; rw [σ.apply_symm_apply] at this; exact ⟨i, sym _ _ this⟩
    · exact h B hB
  refine ⟨rg.1, rg.2, ?_⟩
  change Function.minimalPeriod g B = 2 ∨ Odd (Function.minimalPeriod g B)
  by_cases q : Even (Function.minimalPeriod σ B)
  · left
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Function.minimalPeriod_eq_prime (gg B q) fun k => irr B (by have := rg.2; rwa [show g B = B from k] at this)
  · right
    have it : ∀ n, g^[n] B = σ^[n] B := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact od _ (by rw [Function.minimalPeriod_apply_iterate (Function.Injective.mem_periodicPts σ.injective B) n]; exact q)
    have : Function.minimalPeriod g B = Function.minimalPeriod σ B := Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by unfold Function.IsPeriodicPt Function.IsFixedPt; rw [it]
    rw [this]; exact Nat.not_even_iff_odd.1 q

/-- A partial injection along `R` with domain `A` gives a permutation along `R` of at least as many elements. -/
theorem paths (sym : ∀ a b, R a b → R b a) (g : α → α) : ∀ n, ∀ A : Finset α, #A = n → Set.InjOn g A → (∀ a ∈ A, R a (g a)) →
    ∃ U ⊆ A ∪ A.image g, n ≤ #U ∧ ∃ f : α → α, (∀ b ∈ U, f b ∈ U ∧ R b (f b)) ∧ Set.InjOn f U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA inj hR
  by_cases all : A ⊆ A.image g
  · have e := eq_of_subset_of_card_le all card_image_le
    exact ⟨A, subset_union_left, hA.ge, g, fun b hb => ⟨e ▸ mem_image_of_mem g hb, hR b hb⟩, inj⟩
  obtain ⟨a, aA, an⟩ := not_subset.1 all
  have ab : a ≠ g a := fun e => an (mem_image.2 ⟨a, aA, e.symm⟩)
  set A' := (A.erase a).erase (g a) with hA'
  have sub : A' ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have c1 : #A' + 2 ≥ n := by have := card_erase_of_mem aA; have := pred_card_le_card_erase (s := A.erase a) (a := g a); rw [← hA'] at this; omega
  have c2 : #A' < n := by rw [← hA]; exact card_lt_card ((ssubset_iff_of_subset sub).2 ⟨a, aA, fun k => (mem_erase.1 (mem_erase.1 k).2).1 rfl⟩)
  obtain ⟨U, hU, cU, f, hf, fi⟩ := ih _ c2 A' rfl (inj.mono (coe_subset.2 sub)) fun b hb => hR b (sub hb)
  have aU : a ∉ U := fun k => by
    rcases mem_union.1 (hU k) with k | k
    · exact (mem_erase.1 (mem_erase.1 k).2).1 rfl
    · exact an (image_subset_image sub k)
  have bU : g a ∉ U := fun k => by
    rcases mem_union.1 (hU k) with k | k
    · exact (mem_erase.1 k).1 rfl
    · obtain ⟨c, hc, e⟩ := mem_image.1 k
      exact (mem_erase.1 (mem_erase.1 hc).2).1 (inj (sub hc) aA e)
  refine ⟨insert a (insert (g a) U), fun z hz => ?_, ?_, fun z => if z = a then g a else if z = g a then a else f z, fun b hb => ?_, fun y hy z hz e => ?_⟩
  · rcases mem_insert.1 hz with k | k
    · rw [k]; exact mem_union_left _ aA
    rcases mem_insert.1 k with k | k
    · rw [k]; exact mem_union_right _ (mem_image_of_mem g aA)
    · exact union_subset_union sub (image_subset_image sub) (hU k)
  · rw [card_insert_of_notMem (by simp [ab, aU]), card_insert_of_notMem bU]; omega
  · by_cases k : b = a
    · subst k; simp only [if_true]; exact ⟨by simp, hR b aA⟩
    by_cases k' : b = g a
    · subst k'; simp only [ite_eq_right k, if_true]; exact ⟨by simp, sym _ _ (hR a aA)⟩
    have bU' : b ∈ U := by simpa [k, k'] using hb
    simp only [ite_eq_right k, ite_eq_right k']
    exact ⟨mem_insert_of_mem (mem_insert_of_mem (hf b bU').1), (hf b bU').2⟩
  · have mU : ∀ z ∈ (insert a (insert (g a) U) : Finset α), z ≠ a → z ≠ g a → z ∈ U := fun z hz h1 h2 => by simpa [h1, h2] using hz
    have y' := mU y hy; have z' := mU z hz
    have nf : ∀ w ∈ U, f w ≠ a ∧ f w ≠ g a := fun w hw => ⟨fun q => aU (q ▸ (hf w hw).1), fun q => bU (q ▸ (hf w hw).1)⟩
    dsimp only at e
    by_cases y1 : y = a <;> by_cases z1 : z = a
    · rw [y1, z1]
    · rw [ite_eq_left y1, ite_eq_right z1] at e
      by_cases z2 : z = g a
      · rw [ite_eq_left z2] at e; exact absurd e.symm ab
      · rw [ite_eq_right z2] at e; exact absurd e.symm (nf z (z' z1 z2)).2
    · rw [ite_eq_right y1, ite_eq_left z1] at e
      by_cases y2 : y = g a
      · rw [ite_eq_left y2] at e; exact absurd e ab
      · rw [ite_eq_right y2] at e; exact absurd e (nf y (y' y1 y2)).2
    · rw [ite_eq_right y1, ite_eq_right z1] at e
      by_cases y2 : y = g a <;> by_cases z2 : z = g a
      · rw [y2, z2]
      · rw [ite_eq_left y2, ite_eq_right z2] at e; exact absurd e.symm (nf z (z' z1 z2)).1
      · rw [ite_eq_right y2, ite_eq_left z2] at e; exact absurd e (nf y (y' y1 y2)).1
      · rw [ite_eq_right y2, ite_eq_right z2] at e; exact fi (y' y1 y2) (z' z1 z2) e

/-- **Hall's theorem with a deficiency `d`**, for a symmetric relation on `T`. -/
theorem cover_of_hall (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬R a a) (T : Finset α) (mem : ∀ a b, R a b → a ∈ T ∧ b ∈ T) (d : ℕ) (N : Finset α → Finset α) (hN : ∀ U z, z ∈ N U ↔ ∃ a ∈ U, R a z) (hall : ∀ U ⊆ T, #U ≤ #(N U) + d) :
    ∃ U ⊆ T, #T ≤ #U + d ∧ Covered R U := by
  classical
  let t : T → Finset (α ⊕ Fin d) := fun a => (N {a.1}).disjSum univ
  have key : ∀ s : Finset T, #s ≤ #(s.biUnion t) := fun s => by
    rcases s.eq_empty_or_nonempty with e | ⟨a0, h0⟩
    · simp [e]
    have e : s.biUnion t = (N (s.map (Function.Embedding.subtype _))).disjSum univ := by
      ext z; rcases z with z | z
      · simp only [mem_biUnion, t, inl_mem_disjSum, hN, mem_singleton, mem_map]
        constructor
        · rintro ⟨a, ha, _, rfl, r⟩; exact ⟨a, ⟨a, ha, rfl⟩, r⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, r⟩; exact ⟨a, ha, _, rfl, r⟩
      · simp only [mem_biUnion, t, inr_mem_disjSum, mem_univ, and_true, iff_true]; exact ⟨a0, h0⟩
    have := hall (s.map (Function.Embedding.subtype _)) fun z hz => by obtain ⟨a, -, rfl⟩ := mem_map.1 hz; exact a.2
    rw [e, card_disjSum, card_univ, Fintype.card_fin]; rwa [card_map] at this
  obtain ⟨f, fi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 key
  let g : α → α := fun a => if h : a ∈ T then (f ⟨a, h⟩).elim id fun _ => a else a
  let A : Finset α := (univ.filter fun a : T => (f a).isLeft).map (Function.Embedding.subtype _)
  have hA : ∀ a ∈ A, ∃ h : a ∈ T, f ⟨a, h⟩ = Sum.inl (g a) := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (mem_filter.1 hb).2
    refine ⟨b.2, ?_⟩
    have : g b = y := by simp only [g]; rw [dite_eq_left b.2]; change Sum.elim id _ (f b) = y; rw [hy]; rfl
    exact hy.trans (by rw [← this]; rfl)
  have cA : #T ≤ #A + d := by
    have c := card_filter_add_card_filter_not (s := (univ : Finset T)) fun a => (f a).isLeft
    have r : #(univ.filter fun a : T => ¬(f a).isLeft) ≤ d := by
      calc _ ≤ #((univ : Finset (Fin d)).map ⟨(Sum.inr : Fin d → α ⊕ Fin d), Sum.inr_injective⟩) := card_le_card_of_injOn f (fun a ha => by
            have h := (mem_filter.1 ha).2
            rcases q : f a with y | y
            · rw [q] at h; simp at h
            · simp) fi.injOn
        _ = d := by simp
    rw [card_univ, Fintype.card_coe] at c
    have : #A = #(univ.filter fun a : T => (f a).isLeft) := card_map _
    omega
  have rA : ∀ a ∈ A, R a (g a) := fun a ha => by
    obtain ⟨h, e⟩ := hA a ha
    have := hf ⟨a, h⟩; rw [e] at this
    obtain ⟨b, hb, r⟩ := (hN _ _).1 (inl_mem_disjSum.1 this)
    rw [mem_singleton] at hb; subst hb; exact r
  have iA : Set.InjOn g A := fun a ha b hb e => by
    obtain ⟨h1, e1⟩ := hA a ha; obtain ⟨h2, e2⟩ := hA b hb
    exact congrArg Subtype.val (fi (e1.trans ((congrArg Sum.inl e).trans e2.symm)))
  obtain ⟨U, hU, cU, f', hf', fi'⟩ := paths sym g _ A rfl iA rA
  have UT : U ⊆ T := fun z hz => (mem _ _ (hf' z hz).2).1
  -- a permutation that agrees with `f'` on `U`
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm α, ∀ z ∈ U, σ z = f' z := by
    let k : α → α := fun z => if z ∈ U then f' z else z
    have ki : Function.Injective k := fun a b e => by
      simp only [k] at e
      by_cases p : a ∈ U <;> by_cases q : b ∈ U
      · rw [ite_eq_left p, ite_eq_left q] at e; exact fi' p q e
      · rw [ite_eq_left p, ite_eq_right q] at e; exact absurd (e ▸ (hf' a p).1) q
      · rw [ite_eq_right p, ite_eq_left q] at e; exact absurd (e ▸ (hf' b q).1) p
      · rwa [ite_eq_right p, ite_eq_right q] at e
    exact ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.1 ki), fun z hz => ite_eq_left hz⟩
  exact ⟨U, UT, by omega, split sym irr σ fun B hB => by rw [hσ B hB]; exact hf' B hB⟩

end DoubleMisses
