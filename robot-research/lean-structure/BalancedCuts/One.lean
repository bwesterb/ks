import BalancedCuts.Two

/-! # One crossing base (084d, section 3) -/

open TriangleRules BowTies
open scoped Classical

namespace BalancedCuts

attribute [-instance] Set.decidableSdiff

variable {V : Type} {x : V → E}

/-- A KS colouring of `S` and one of `S'` with the same value at `p` meet a pair of `X` (`f`, `g`: the ends in `S`, in `S'`). -/
def Meets (x : V → E) (S S' : Finset V) (p : V) (X : Finset (V × V)) (f g : V × V → V) : Prop :=
  ∀ c d, IsColouring x S c → IsColouring x S' d → (p ∈ c ↔ p ∈ d) → ∃ e ∈ X, f e ∈ c ∧ g e ∈ d

theorem Meets.symm {S S' : Finset V} {p : V} {X : Finset (V × V)} {f g : V × V → V} (h : Meets x S S' p X f g) : Meets x S' S p X g f := fun c d hc hd e => by
  obtain ⟨a, ha, h1, h2⟩ := h d c hd hc e.symm
  exact ⟨a, ha, h2, h1⟩

section
variable (h20 : ThreeLoose.ZeroNeeds 20) (h00 : OneCut.ZeroZeroNeeds 20) (hx : IsRays x) {S S' : Finset V} (hS' : S'.card ≤ 19) {p : V} (hp : p ∈ S') {X : Finset (V × V)} {f g : V × V → V}
  (hg : ∀ e ∈ X, g e ∈ S') (h : Meets x S S' p X f g)
include h20 h00 hx hS' hp hg h

/-- A colouring without `p` needs pairs with two different ends on the other side. -/
theorem need_two {c : Set V} (hc : IsColouring x S c) (pc : p ∉ c) : 2 ≤ ((X.filter fun e => f e ∈ c).image g).card := by
  by_contra k
  have k : ((X.filter fun e => f e ∈ c).image g).card ≤ 1 := by omega
  have : ∃ b ∈ S', ∀ e ∈ X, f e ∈ c → g e = b := by
    rcases (X.filter fun e => f e ∈ c).eq_empty_or_nonempty with e0 | ⟨e0, h0⟩
    · exact ⟨p, hp, fun e he hc => absurd (Finset.mem_filter.2 ⟨he, hc⟩) (e0 ▸ Finset.notMem_empty e)⟩
    · exact ⟨g e0, hg e0 (Finset.mem_filter.1 h0).1, fun e he hc => Finset.card_le_one.1 k _ (Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨he, hc⟩)) _ (Finset.mem_image_of_mem g h0)⟩
  obtain ⟨b, hb, k⟩ := this
  obtain ⟨d, hd, d1, d2⟩ := two_zero h20 h00 hx hS' hp hb
  obtain ⟨e, he, e1, e2⟩ := h c d hc hd (iff_of_false pc d1)
  exact d2 (k e he e1 ▸ e2)

omit h00 hg in
theorem need_one {c : Set V} (hc : IsColouring x S c) (pc : p ∈ c) : 1 ≤ (X.filter fun e => f e ∈ c).card := by
  obtain ⟨d, hd, d1⟩ := one h20 hx hS' hp
  obtain ⟨e, he, e1, -⟩ := h c d hc hd (iff_of_true pc d1)
  exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, e1⟩⟩

/-- **The split 2, 2, 1** of at most five pairs over three colourings that select each ray at most once, the first of them selecting `p`. -/
theorem split (h5 : X.card ≤ 5) {c : Fin 3 → Set V} (hc : ∀ i, IsColouring x S (c i)) (p0 : p ∈ c 0) (hd : ∀ v ∈ S, ∀ i j, v ∈ c i → v ∈ c j → i = j) (hf : ∀ e ∈ X, f e ∈ S) :
    (X.filter fun e => f e ∈ c 0).card = 1 ∧ (X.filter fun e => f e ∈ c 1).card = 2 ∧ (X.filter fun e => f e ∈ c 2).card = 2 ∧ ∀ e ∈ X, ∃ i, f e ∈ c i := by
  have pS := (hc 0).subset p0
  have a0 := need_one h20 hx hS' hp h (hc 0) p0
  have a1 := (need_two h20 h00 hx hS' hp hg h (hc 1) fun k => absurd (hd p pS _ _ p0 k) (by decide)).trans Finset.card_image_le
  have a2 := (need_two h20 h00 hx hS' hp hg h (hc 2) fun k => absurd (hd p pS _ _ p0 k) (by decide)).trans Finset.card_image_le
  have dj : ∀ i j, i ≠ j → Disjoint (X.filter fun e => f e ∈ c i) (X.filter fun e => f e ∈ c j) := fun i j ij => Finset.disjoint_left.2 fun e h1 h2 =>
    ij (hd _ (hf e (Finset.mem_filter.1 h1).1) i j (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)
  have c1 := Finset.card_union_of_disjoint (dj 0 1 (by decide))
  have c2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨dj 0 2 (by decide), dj 1 2 (by decide)⟩)
  have sub : (X.filter fun e => f e ∈ c 0) ∪ (X.filter fun e => f e ∈ c 1) ∪ (X.filter fun e => f e ∈ c 2) ⊆ X :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have c3 := Finset.card_le_card sub
  refine ⟨by omega, by omega, by omega, fun e he => ?_⟩
  have := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [← this] at he
  simp only [Finset.mem_union, Finset.mem_filter] at he
  rcases he with (k | k) | k
  exacts [⟨0, k.2⟩, ⟨1, k.2⟩, ⟨2, k.2⟩]

end

/-- Three colourings with `p` in the first. -/
theorem first {S T M : Finset V} {p : V} (h : Thrice x S T M) (hp : p ∈ T) : ∃ c : Fin 3 → Set V, (∀ i, IsColouring x S (c i)) ∧ p ∈ c 0 ∧ (∀ v ∈ T, ∃ i, v ∈ c i) ∧ ∀ v, v ∈ T ∨ v ∈ M → ∀ i j, v ∈ c i → v ∈ c j → i = j := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨i, hi⟩ := h2 p hp
  let s := Equiv.swap 0 i
  exact ⟨fun j => c (s j), fun j => h1 _, by simpa [s] using hi, fun v hv => by obtain ⟨j, hj⟩ := h2 v hv; exact ⟨s j, by simpa [s] using hj⟩,
    fun v hv j k hj hk => s.injective (h3 v hv _ _ hj hk)⟩

variable {A B : Finset V} {p y z : Fin 1 → V}

/-- **One crossing base needs six extras** (section 3), the terminal being in `A`. -/
theorem one_base_left (I : CutInputs) (h : Setup x A B) (F : Fan x A B 1 p y z) (hp : p 0 ∈ A) : 6 ≤ (extras x A B).card := by
  by_contra h5
  have h5 : (extras x A B).card ≤ 5 := by omega
  have hx := h.rays
  have h20 := zero20 I.searches
  have h00 := zeros20 I.searches
  have cA := h.cA
  have cB := h.cB
  have cAB := h.sum
  have e1 : ends p = {p 0} := by ext v; simp [ends, eq_comm]
  have eA : A ∪ ends p = A := by rw [e1]; exact Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hp)
  have eB : B ∪ ends p = insert (p 0) B := by rw [e1, Finset.union_comm]; rfl
  have pB : p 0 ∉ B := fun k => not_both h hp k
  obtain ⟨yB, zB⟩ : y 0 ∈ B ∧ z 0 ∈ B := (F.side 0).elim (fun s => s.2) fun s => (pB s.1).elim
  have T := F.base 0
  have F1 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have fanA : ∀ {a b}, a ∈ A → b ∈ B → Orth x a b → ¬Extra x A B a b → a = p 0 ∧ (b = y 0 ∨ b = z 0) := fun ha hb o k => by
    rcases crossing F ha hb o k with ⟨i, k⟩ | ⟨i, e, -⟩
    · rwa [F1 i] at k
    · exact (pB (by rw [← F1 i, ← e]; exact hb)).elim
  have cardB' : (insert (p 0) B).card = B.card + 1 := Finset.card_insert_of_notMem pB
  have pB' : p 0 ∈ insert (p 0) B := Finset.mem_insert_self _ _
  have mB' : ∀ {v}, v ∈ B → v ∈ insert (p 0) B := fun k => Finset.mem_insert_of_mem k
  have X1 : ∀ e ∈ extras x A B, e.1 ∈ A := fun e he => (mem_extras.1 (show (e.1, e.2) ∈ _ from he)).1
  have X2 : ∀ e ∈ extras x A B, e.2 ∈ B := fun e he => (mem_extras.1 (show (e.1, e.2) ∈ _ from he)).2.1
  have Xo : ∀ e ∈ extras x A B, Orth x e.1 e.2 := fun e he => (mem_extras.1 (show (e.1, e.2) ∈ _ from he)).2.2.1
  have X2' : ∀ e ∈ extras x A B, e.2 ∈ insert (p 0) B := fun e he => mB' (X2 e he)
  have M : Meets x A (insert (p 0) B) (p 0) (extras x A B) Prod.fst Prod.snd := fun c d hc hd e => by
    obtain ⟨a, ha, b, hb, k, k'⟩ := glue h F (c := c) (d := d) (by rwa [eA]) (by rwa [eB]) (by intro i; rw [F1 i]; exact e)
    exact ⟨(a, b), mem_extras.2 ⟨ha, hb, k⟩, k'⟩
  -- the terminal is covered in `A`
  have covp : Covered x A (p 0) := by
    by_contra k
    by_cases h15 : A.card ≤ 15
    · obtain ⟨c, hc, c0, -, c2⟩ := first (thrice_cover 16 (1 + A.card) (fun x S T M hx hS hc hT _ _ => by
        obtain ⟨χ, hχ⟩ := I.three x S hx hS hc
        exact thrice_of_proper hχ hT) 1 x A {p 0} A hx (Finset.singleton_subset_iff.2 hp) (by simp) (by simp) (Finset.card_filter_le _ _) (by omega)) (Finset.mem_singleton_self _)
      obtain ⟨s0, -⟩ := split h20 h00 hx (by omega) pB' X2' M h5 hc c0 (fun v hv => c2 v (Or.inr hv)) X1
      have q := (need_two h20 h00 hx (by omega) pB' X2' M (switch_off hx k (hc 0)) fun h => h.2 rfl).trans Finset.card_image_le
      have := q.trans (Finset.card_le_card (t := (extras x A B).filter fun e => e.1 ∈ c 0) fun e he => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2.1⟩)
      omega
    · have covB' : AllCovered x (insert (p 0) B) := fun v hv => by
        rw [← eB]
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact covered_end h.swap F.swap 0 hp
        · exact covered_side h.swap F.swap hv fun k => pB (by rw [e1, Finset.mem_singleton] at k; exact k ▸ hv)
      obtain ⟨χ, hχ⟩ := I.three x _ hx covB' (by omega)
      obtain ⟨d, hd, d0, -, d2⟩ := first (thrice_of_proper (M := insert (p 0) B) hχ (Finset.singleton_subset_iff.2 pB')) (Finset.mem_singleton_self _)
      have three : ∀ i, i ≠ 0 → 3 ≤ ((extras x A B).filter fun e => e.2 ∈ d i).card := fun i hi => by
        by_contra k3
        have k3 : ((extras x A B).filter fun e => e.2 ∈ d i).card ≤ 2 := by omega
        have : ∃ a ∈ A, ∃ b ∈ A, ∀ e ∈ (extras x A B).filter (fun e => e.2 ∈ d i), e.1 = a ∨ e.1 = b := by
          rcases ((extras x A B).filter fun e => e.2 ∈ d i).eq_empty_or_nonempty with e0 | ⟨e, he⟩
          · exact ⟨p 0, hp, p 0, hp, fun e he => absurd he (e0 ▸ Finset.notMem_empty e)⟩
          · have c := Finset.card_erase_of_mem he
            rcases (((extras x A B).filter fun e => e.2 ∈ d i).erase e).eq_empty_or_nonempty with e0 | ⟨e', he'⟩
            · exact ⟨e.1, X1 e (Finset.mem_filter.1 he).1, e.1, X1 e (Finset.mem_filter.1 he).1, fun a ha => Or.inl (by
                by_contra k
                exact Finset.notMem_empty a (e0 ▸ Finset.mem_erase.2 ⟨fun h => k (by rw [h]), ha⟩))⟩
            · refine ⟨e.1, X1 e (Finset.mem_filter.1 he).1, e'.1, X1 e' (Finset.mem_filter.1 (Finset.mem_of_mem_erase he')).1, fun a ha => ?_⟩
              by_cases k : a = e
              · exact Or.inl (by rw [k])
              · exact Or.inr (by rw [Finset.card_le_one.1 (by omega) a (Finset.mem_erase.2 ⟨k, ha⟩) e' he'])
        obtain ⟨a, ha, b, hb, hab⟩ := this
        obtain ⟨c, hc, c1, c2⟩ := two_zero h20 h00 hx (S := A) (by omega) ha hb
        obtain ⟨e, he, e2, e3⟩ := M _ (d i) (switch_off hx k hc) (hd i) (iff_of_false (fun h => h.2 rfl) fun h => hi (d2 _ (Or.inl (Finset.mem_singleton_self _)) _ _ h d0))
        rcases hab e (Finset.mem_filter.2 ⟨he, e3⟩) with k | k
        exacts [c1 (k ▸ e2.1), c2 (k ▸ e2.1)]
      have := three 1 (by decide)
      have := three 2 (by decide)
      have := Finset.card_union_of_disjoint (s := (extras x A B).filter fun e => e.2 ∈ d 1) (t := (extras x A B).filter fun e => e.2 ∈ d 2) (Finset.disjoint_left.2 fun e h1 h2 =>
        absurd (d2 e.2 (Or.inr (X2' e (Finset.mem_filter.1 h1).1)) 1 2 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2) (by decide))
      have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun e : V × V => e.2 ∈ d 1) (extras x A B)) (Finset.filter_subset (fun e : V × V => e.2 ∈ d 2) (extras x A B)))
      omega
  have covA : AllCovered x A := fun v hv => by
    by_cases e : v = p 0
    · exact e ▸ covp
    · have := covered_side h F hv (by rw [e1, Finset.mem_singleton]; exact e)
      rwa [eA] at this
  -- the split on `A`
  obtain ⟨χ, hχ⟩ := I.three x A hx covA cA
  obtain ⟨c, hc, c0, -, c2⟩ := first (thrice_of_proper (M := A) hχ (Finset.singleton_subset_iff.2 hp)) (Finset.mem_singleton_self _)
  have c2 : ∀ v ∈ A, ∀ i j, v ∈ c i → v ∈ c j → i = j := fun v hv => c2 v (Or.inr hv)
  obtain ⟨s0, s1, s2, sall⟩ := split h20 h00 hx (by omega) pB' X2' M h5 hc c0 c2 X1
  have pc : ∀ i, i ≠ 0 → p 0 ∉ c i := fun i hi k => hi (c2 _ hp _ _ k c0)
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.1 s0
  have m0 : ∀ e ∈ extras x A B, e.1 ∈ c 0 → e = e0 := fun e he k => Finset.mem_singleton.1 (he0 ▸ Finset.mem_filter.2 ⟨he, k⟩)
  obtain ⟨h0X, h0c⟩ := Finset.mem_filter.1 (he0.symm ▸ Finset.mem_singleton_self e0 : e0 ∈ (extras x A B).filter fun e => e.1 ∈ c 0)
  have pC : ∀ d, IsColouring x (insert (p 0) B : Finset V) d → p 0 ∈ d → e0.2 ∈ d := fun d hd k => by
    obtain ⟨e, he, k1, k2⟩ := M (c 0) d (hc 0) hd (iff_of_true c0 k)
    exact m0 e he k1 ▸ k2
  obtain ⟨dp, hdp, pdp⟩ := one h20 hx (S := insert (p 0) B) (by omega) pB'
  have pe0 : e0.1 ≠ p 0 := fun e => apart hx hdp pdp (pC dp hdp pdp) (e ▸ Xo e0 h0X)
  have nb : ∀ w ∈ B, Orth x (p 0) w → w = y 0 ∨ w = z 0 := fun w hw o => by
    by_cases k : Extra x A B (p 0) w
    · exact absurd (congrArg Prod.fst (m0 (p 0, w) (mem_extras.2 ⟨hp, hw, k⟩) c0)).symm pe0
    · exact (fanA hp hw o k).2
  have CB := X2 e0 h0X
  have Cy : e0.2 ≠ y 0 := fun e => apart hx hdp pdp (pC dp hdp pdp) (e ▸ T.1)
  have Cz : e0.2 ≠ z 0 := fun e => apart hx hdp pdp (pC dp hdp pdp) (e ▸ T.2.1)
  have trip : ∀ d, IsColouring x B d → y 0 ∉ d → z 0 ∉ d → e0.2 ∈ d := fun d hd k1 k2 => by
    obtain ⟨d', h1, h2, h3⟩ := restore hx pB T yB zB nb hd
    exact (h2 _ CB).1 (pC d' h1 (h3.2 ⟨k1, k2⟩))
  have covyz : ∀ {a b}, a ∈ B → b ∈ B → (∀ d, IsColouring x B d → a ∉ d → b ∉ d → e0.2 ∈ d) → Covered x B a := fun {a b} ha hb k => by
    by_contra k'
    obtain ⟨d, hd, d1, d2⟩ := two_zero h20 h00 hx (S := B) (by omega) hb CB
    exact d2 (k _ (switch_off hx k' hd) (fun h => h.2 rfl) fun h => d1 h.1).1
  have covB : AllCovered x B := fun v hv => by
    by_cases ey : v = y 0
    · exact ey ▸ covyz yB zB trip
    by_cases ez : v = z 0
    · exact ez ▸ covyz zB yB fun d hd k1 k2 => trip d hd k2 k1
    obtain ⟨a, ha, b, hb, B1⟩ := covered_side h.swap F.swap hv fun k => pB (by rw [e1, Finset.mem_singleton] at k; exact k ▸ hv)
    rw [eB] at ha hb
    have ne : ∀ a, Orth x v a → a ≠ p 0 := fun a o e => (nb v hv (orth_symm (e ▸ o))).elim ey ez
    exact ⟨a, (Finset.mem_insert.1 ha).resolve_left (ne a B1.1), b, (Finset.mem_insert.1 hb).resolve_left (ne b B1.2.1), B1⟩
  -- the split on `B` with the copy
  obtain ⟨ψ, hψ⟩ := I.three x B hx covB cB
  have prop : ∃ ψ', Proper x (insert (p 0) B) ψ' := by
    obtain ⟨l, l1, l2⟩ : ∃ l : Fin 3, l ≠ ψ (y 0) ∧ l ≠ ψ (z 0) := by generalize ψ (y 0) = a; generalize ψ (z 0) = b; revert a b; decide
    have ne : ∀ v ∈ B, v ≠ p 0 := fun v hv e => pB (e ▸ hv)
    have lab : ∀ w ∈ B, Orth x (p 0) w → l ≠ ψ w := fun w hw o => by rcases nb w hw o with rfl | rfl <;> assumption
    refine ⟨Function.update ψ (p 0) l, fun a ha b hb o => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    · exact absurd rfl (hx.ne_of_orth o)
    · rw [Function.update_self, Function.update_of_ne (ne b hb)]; exact lab b hb o
    · rw [Function.update_self, Function.update_of_ne (ne a ha)]; exact (lab a ha (orth_symm o)).symm
    · rw [Function.update_of_ne (ne a ha), Function.update_of_ne (ne b hb)]; exact hψ a ha b hb o
  obtain ⟨ψ', hψ'⟩ := prop
  obtain ⟨d, hd, d0, dall, d2⟩ := first (thrice_of_proper (M := insert (p 0) B) hψ' (Finset.Subset.refl _)) pB'
  have d2 : ∀ v ∈ insert (p 0) B, ∀ i j, v ∈ d i → v ∈ d j → i = j := fun v hv => d2 v (Or.inr hv)
  obtain ⟨t0, t1, t2, -⟩ := split h20 h00 hx (S := insert (p 0) B) (S' := A) (by omega) hp X1 M.symm h5 hd d0 d2 X2'
  let U : Fin 3 → Finset V := fun i => ((extras x A B).filter fun e => e.1 ∈ c i).image Prod.snd
  have mU : ∀ {i u}, u ∈ U i ↔ ∃ e ∈ extras x A B, e.1 ∈ c i ∧ e.2 = u := fun {i u} => by simp only [U, Finset.mem_image, Finset.mem_filter, and_assoc]
  have UB : ∀ i, U i ⊆ B := fun i u hu => by obtain ⟨e, he, -, rfl⟩ := mU.1 hu; exact X2 e he
  have U2 : ∀ i, i ≠ 0 → (U i).card = 2 := fun i hi => by
    have a := need_two h20 h00 hx (by omega) pB' X2' M (hc i) (pc i hi)
    have b : (U i).card ≤ ((extras x A B).filter fun e => e.1 ∈ c i).card := Finset.card_image_le
    have : ((extras x A B).filter fun e => e.1 ∈ c i).card = 2 := by fin_cases i; exacts [absurd rfl hi, s1, s2]
    exact le_antisymm (this ▸ b) a
  have CU : ∀ i, i ≠ 0 → e0.2 ∉ U i := fun i hi k => by
    obtain ⟨e, he, k1, k2⟩ := mU.1 k
    have C0 := pC _ (hd 0) d0
    have : e = e0 := Finset.card_le_one.1 t0.le _ (Finset.mem_filter.2 ⟨he, by rw [k2]; exact C0⟩) _ (Finset.mem_filter.2 ⟨h0X, C0⟩)
    exact hi (c2 _ (X1 e he) _ _ k1 (this ▸ h0c))
  have twice : ∀ a, a ∈ B → Orth x a (p 0) → ¬(a ∈ U 1 ∧ a ∈ U 2) := fun a ha o ⟨k1, k2⟩ => by
    obtain ⟨e, he, a1, a2⟩ := mU.1 k1
    obtain ⟨e', he', b1, b2⟩ := mU.1 k2
    obtain ⟨j, hj⟩ := dall a (mB' ha)
    have pj : p 0 ∉ d j := fun k => apart hx (hd j) hj k o
    have j0 : j ≠ 0 := fun e => pj (e ▸ d0)
    have cj : ((extras x A B).filter fun e => e.2 ∈ d j).card = 2 := by fin_cases j; exacts [absurd rfl j0, t1, t2]
    have ee : e ≠ e' := fun k => absurd (c2 _ (X1 e he) 1 2 a1 (k ▸ b1)) (by decide)
    have all : ∀ f ∈ extras x A B, f.2 ∈ d j → f = e ∨ f = e' := fun f hf hfd => by
      have : ({e, e'} : Finset (V × V)) = (extras x A B).filter fun e => e.2 ∈ d j :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset (Finset.mem_filter.2 ⟨he, by rwa [a2]⟩) (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨he', by rwa [b2]⟩))) (by rw [Finset.card_pair ee, cj])
      have k : f ∈ ({e, e'} : Finset (V × V)) := by rw [this]; exact Finset.mem_filter.2 ⟨hf, hfd⟩
      simpa using k
    obtain ⟨g, hg, hz⟩ := plane_zero I.searches hx (S := A) (by omega) a
    obtain ⟨f, hf, f1, f2⟩ := M g (d j) hg (hd j) (iff_of_false (hz _ hp o) pj)
    rcases all f hf f2 with rfl | rfl
    · exact hz _ (X1 f hf) (orth_symm (a2 ▸ Xo f hf)) f1
    · exact hz _ (X1 f hf) (orth_symm (b2 ▸ Xo f hf)) f1
  refine I.one x B (p 0) (y 0) (z 0) e0.2 (U 1) (U 2) hx covB cB pB yB zB T nb CB Cy Cz (UB 1) (UB 2) (U2 1 (by decide)) (U2 2 (by decide)) (CU 1 (by decide)) (CU 2 (by decide))
    (twice _ yB (orth_symm T.1)) (twice _ zB (orth_symm T.2.1)) trip (fun e he k => ?_) (fun w hw hl => ?_) ?_
  · obtain ⟨e', h1, h2, h3⟩ := restore hx pB T yB zB nb he
    have pe : p 0 ∉ e' := fun k' => k.elim (h3.1 k').1 (h3.1 k').2
    have hit : ∀ i, i ≠ 0 → ∃ u ∈ U i, u ∈ e := fun i hi => by
      obtain ⟨f, hf, f1, f2⟩ := M (c i) e' (hc i) h1 (iff_of_false (pc i hi) pe)
      exact ⟨f.2, mU.2 ⟨f, hf, f1, rfl⟩, (h2 _ (X2 f hf)).1 f2⟩
    exact ⟨hit 1 (by decide), hit 2 (by decide)⟩
  · by_contra k
    push Not at k
    obtain ⟨r, s, hl⟩ := hl
    refine h.degree (Finset.mem_union_right _ hw) ⟨r, s, fun a ha o => (Finset.mem_union.1 ha).elim (fun ha => ?_) fun ha => hl a ha o⟩
    exfalso
    have ex : Extra x A B a w := by
      by_contra ex
      rcases (fanA ha hw (orth_symm o) ex).2 with e | e
      exacts [k.1 e, k.2.1 e]
    have hX := mem_extras.2 ⟨ha, hw, ex⟩
    obtain ⟨i, hi⟩ := sall _ hX
    fin_cases i
    · exact k.2.2.1 (congrArg Prod.snd (m0 _ hX hi))
    · exact k.2.2.2.1 (mU.2 ⟨_, hX, hi, rfl⟩)
    · exact k.2.2.2.2 (mU.2 ⟨_, hX, hi, rfl⟩)
  · by_contra k
    push Not at k
    refine (I.equal x (insert (p 0) B) (p 0) e0.2 hx pB' (mB' CB) (fun e => pB (e ▸ CB)) (fun g hg => ⟨pC g hg, fun hC => ?_⟩) (by omega)).2.1 ⟨y 0, z 0, fun w hw o =>
      nb w ((Finset.mem_insert.1 hw).resolve_left (hx.ne_of_orth o).symm) o⟩
    by_contra pg
    have := (meet hg pB' (mB' yB) (mB' zB) T).resolve_left pg
    have k := k _ (restrict (Finset.subset_insert (p 0) B) hg) ⟨hC, CB⟩
    exact this.elim (fun h => k.1 ⟨h, yB⟩) fun h => k.2 ⟨h, zB⟩

/-- **One crossing base needs six extras** (section 3). -/
theorem one_base (I : CutInputs) (h : Setup x A B) (F : Fan x A B 1 p y z) : 6 ≤ (extras x A B).card := by
  rcases F.side 0 with s | s
  · exact one_base_left I h F s.1
  · rw [← extras_swap]; exact one_base_left I h.swap F.swap s.1

end BalancedCuts
