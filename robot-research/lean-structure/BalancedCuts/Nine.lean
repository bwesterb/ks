import BalancedCuts.Basics

/-! # Nine crossing pairs can be respected (084c, section 1) -/

open TriangleRules BowTies

namespace BalancedCuts

variable {V : Type} {x : V → E} {A B : Finset V} {R : Finset (V × V)}

/-- Some KS colourings of `A` and of `B` respect all pairs of `R`. -/
def Respected (x : V → E) (A B : Finset V) (R : Finset (V × V)) : Prop := ∃ c d, IsColouring x A c ∧ IsColouring x B d ∧ ∀ e ∈ R, ¬(e.1 ∈ c ∧ e.2 ∈ d)

theorem Respected.swap [DecidableEq V] (h : Respected x B A (R.image Prod.swap)) : Respected x A B R := by
  obtain ⟨c, d, h1, h2, h3⟩ := h
  exact ⟨d, c, h2, h1, fun e he k => h3 e.swap (Finset.mem_image_of_mem _ he) ⟨k.2, k.1⟩⟩

/-- **The smallest counterexample**: every ray of `A` is covered, and one of degree two in `A` occurs in a pair. -/
theorem reduce [DecidableEq V] (hx : IsRays x) (hR : ∀ e ∈ R, e.1 ∈ A) (hf : ¬Respected x A B R) (ih : ∀ a ∈ A, Respected x (A.erase a) B (R.filter fun e => e.1 ≠ a)) :
    AllCovered x A ∧ ∀ a ∈ A, LowDegree x A a → ∃ e ∈ R, e.1 = a := by
  have cov : AllCovered x A := fun a ha => by
    by_contra k
    obtain ⟨c, d, h1, h2, h3⟩ := ih a ha
    refine hf ⟨c, d, extend (Finset.erase_subset _ _) (fun v hv h => ?_) hx h1, h2, fun e he h => h3 e (Finset.mem_filter.2 ⟨he, fun e' => Finset.notMem_erase a A (h1.subset (e' ▸ h.1))⟩) h⟩
    have : v = a := by by_contra e; exact h (Finset.mem_erase.2 ⟨e, hv⟩)
    exact this ▸ k
  refine ⟨cov, fun a ha ⟨p, q, hl⟩ => ?_⟩
  by_contra k
  push Not at k
  obtain ⟨c, d, h1, h2, h3⟩ := ih a ha
  obtain ⟨r, hr, s, hs, Bs⟩ := cov a ha
  have rs := hx.ne_of_orth Bs.2.2
  obtain ⟨c', h4, h5, -⟩ := restore hx (Finset.notMem_erase a A) Bs (Finset.mem_erase.2 ⟨(hx.ne_of_orth Bs.1).symm, hr⟩) (Finset.mem_erase.2 ⟨(hx.ne_of_orth Bs.2.1).symm, hs⟩)
    (fun w hw o => by
      have := hl w (Finset.mem_of_mem_erase hw) o
      have h1 := hl r hr Bs.1
      have h2 := hl s hs Bs.2.1
      clear hl
      rcases this with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all) h1
  rw [Finset.insert_erase ha] at h4
  exact hf ⟨c', d, h4, h2, fun e he h => h3 e (Finset.mem_filter.2 ⟨he, k e he⟩) ⟨(h5 _ (Finset.mem_erase.2 ⟨k e he, hR e he⟩)).1 h.1, h.2⟩⟩

/-- **The array**: section 1 of 084c for a pair of covered sides. -/
theorem array_of (h20 : ThreeLoose.ZeroNeeds 20) (hx : IsRays x) (hd : Disjoint A B) (hA : A.card ≤ 16) (hB : B.card ≤ 16) (hR : ∀ e ∈ R, e.1 ∈ A ∧ e.2 ∈ B ∧ Orth x e.1 e.2) (hR9 : R.card ≤ 9)
    (hl : ∀ e ∈ R, ∀ e' ∈ R, e.2 = e'.2 → ¬Orth x e.1 e'.1) (hr : ∀ e ∈ R, ∀ e' ∈ R, e.1 = e'.1 → ¬Orth x e.2 e'.2) (hf : ¬Respected x A B R)
    (hlA : ∀ a ∈ A, LowDegree x A a → ∃ e ∈ R, e.1 = a) (hlB : ∀ b ∈ B, LowDegree x B b → ∃ e ∈ R, e.2 = b) {χ : V → Fin 3} (cA : Proper x A χ) (cB : Proper x B χ) : ∃ u v, NineArray x A B χ u v := by
  classical
  have h1 : ∀ i j, ∃ e ∈ R, χ e.1 = i ∧ χ e.2 = j := fun i j => by
    by_contra k
    push Not at k
    exact hf ⟨_, _, label_class cA i, label_class cB j, fun e he h => k e he h.1.2 h.2.2⟩
  choose e heR e1 e2 using h1
  have inj : Function.Injective fun p : Fin 3 × Fin 3 => e p.1 p.2 := fun p q h => by
    have h : e p.1 p.2 = e q.1 q.2 := h
    exact Prod.ext (by rw [← e1 p.1 p.2, h, e1]) (by rw [← e2 p.1 p.2, h, e2])
  have all : Finset.univ.image (fun p : Fin 3 × Fin 3 => e p.1 p.2) = R :=
    Finset.eq_of_subset_of_card_le (fun f hf => by obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf; exact heR _ _) (by rw [Finset.card_image_of_injective _ inj]; simpa using hR9)
  have key : ∀ f ∈ R, f = e (χ f.1) (χ f.2) := fun f hf => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (all ▸ hf)
    rw [e1, e2]
  refine ⟨fun i j => (e i j).1, fun i j => (e i j).2, ⟨fun i j => ⟨(hR _ (heR i j)).1, e1 i j⟩, fun i j => ⟨(hR _ (heR i j)).2.1, e2 i j⟩, fun i j => (hR _ (heR i j)).2.2,
    fun i j i' j' => hl _ (heR i j) _ (heR i' j'), fun i j i' j' => hr _ (heR i j) _ (heR i' j'), fun j c hc => ?_, fun i c hc => ?_, fun a ha h => ?_, fun b hb h => ?_, fun i h => ?_, fun j h => ?_, fun c d hc hd => ?_⟩⟩
  · by_contra k
    push Not at k
    exact hf ⟨c, _, hc, label_class cB j, fun f hf h => k (χ f.1) (by rw [← h.2.2, ← key f hf]; exact h.1)⟩
  · by_contra k
    push Not at k
    exact hf ⟨_, c, label_class cA i, hc, fun f hf h => k (χ f.2) (by rw [← h.1.2, ← key f hf]; exact h.2)⟩
  · obtain ⟨f, hf, rfl⟩ := hlA a ha h
    exact ⟨_, _, by rw [← key f hf]⟩
  · obtain ⟨f, hf, rfl⟩ := hlB b hb h
    exact ⟨_, _, by rw [← key f hf]⟩
  · obtain ⟨d, hd, ad⟩ := one h20 hx (S := insert (e i 0).1 B) ((Finset.card_insert_le _ _).trans (by omega)) (Finset.mem_insert_self _ _)
    have h' : ∀ j, (e i j).1 = (e i 0).1 := by intro j; fin_cases j; exacts [rfl, h.1.symm, (h.1.trans h.2).symm]
    refine hf ⟨_, _, label_class cA i, restrict (Finset.subset_insert _ _) hd, fun f hf k => apart hx hd ad k.2.1 ?_⟩
    have := key f hf
    rw [k.1.2] at this
    rw [← h' (χ f.2), ← this]
    exact (hR f hf).2.2
  · obtain ⟨d, hd, ad⟩ := one h20 hx (S := insert (e 0 j).2 A) ((Finset.card_insert_le _ _).trans (by omega)) (Finset.mem_insert_self _ _)
    have h' : ∀ i, (e i j).2 = (e 0 j).2 := by intro i; fin_cases i; exacts [rfl, h.1.symm, (h.1.trans h.2).symm]
    refine hf ⟨_, _, restrict (Finset.subset_insert _ _) hd, label_class cB j, fun f hf k => apart hx hd k.1.1 ad ?_⟩
    have := key f hf
    rw [k.2.2] at this
    rw [← h' (χ f.1), ← this]
    exact (hR f hf).2.2
  · by_contra k
    push Not at k
    exact hf ⟨c, d, hc, hd, fun f hf h => k (χ f.1) (χ f.2) (by rw [← key f hf]; exact h.1) (by rw [← key f hf]; exact h.2)⟩

theorem nine_aux (h20 : ThreeLoose.ZeroNeeds 20) (h3 : ThreeColours16) (h9 : NineEdges) (hx : IsRays x) : ∀ (n : ℕ) (A B : Finset V) (R : Finset (V × V)), A.card + B.card = n → Disjoint A B → A.card ≤ 16 → B.card ≤ 16 →
    A.card + B.card ≤ 31 → (∀ e ∈ R, e.1 ∈ A ∧ e.2 ∈ B ∧ Orth x e.1 e.2) → R.card ≤ 9 → (∀ e ∈ R, ∀ e' ∈ R, e.2 = e'.2 → ¬Orth x e.1 e'.1) → (∀ e ∈ R, ∀ e' ∈ R, e.1 = e'.1 → ¬Orth x e.2 e'.2) → Respected x A B R := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B R hn hd hA hB hAB hR hR9 hl hr
    by_contra hf
    have sub : ∀ {p : V × V → Prop} [DecidablePred p], ∀ e ∈ R.filter p, e ∈ R := fun e he => (Finset.mem_filter.1 he).1
    have rA := reduce hx (fun e he => (hR e he).1) hf fun a ha => by
      have := Finset.card_erase_of_mem ha
      have := Finset.card_pos.2 ⟨a, ha⟩
      exact ih _ (by omega) (A.erase a) B (R.filter fun e => e.1 ≠ a) rfl (hd.mono_left (Finset.erase_subset _ _)) (by omega) hB (by omega)
        (fun e he => ⟨Finset.mem_erase.2 ⟨(Finset.mem_filter.1 he).2, (hR e (sub e he)).1⟩, (hR e (sub e he)).2⟩) ((Finset.card_filter_le _ _).trans hR9)
        (fun e he e' he' => hl e (sub e he) e' (sub e' he')) fun e he e' he' => hr e (sub e he) e' (sub e' he')
    have rB := reduce (R := R.image Prod.swap) hx (fun e he => by obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he; exact (hR f hf).2.1) (fun h => hf h.swap) fun a ha => by
      have := Finset.card_erase_of_mem ha
      have := Finset.card_pos.2 ⟨a, ha⟩
      have h := ih _ (by omega) A (B.erase a) (R.filter fun e => e.2 ≠ a) rfl (hd.mono_right (Finset.erase_subset _ _)) hA (by omega) (by omega)
        (fun e he => ⟨(hR e (sub e he)).1, Finset.mem_erase.2 ⟨(Finset.mem_filter.1 he).2, (hR e (sub e he)).2.1⟩, (hR e (sub e he)).2.2⟩) ((Finset.card_filter_le _ _).trans hR9)
        (fun e he e' he' => hl e (sub e he) e' (sub e' he')) fun e he e' he' => hr e (sub e he) e' (sub e' he')
      obtain ⟨c, d, h1, h2, h3⟩ := h
      refine ⟨d, c, h2, h1, fun e he k => ?_⟩
      obtain ⟨he, he'⟩ := Finset.mem_filter.1 he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      exact h3 f (Finset.mem_filter.2 ⟨hf, he'⟩) ⟨k.2, k.1⟩
    obtain ⟨χ, cA, cB, no⟩ := h9 x A B hx hd hA hB hAB rA.1 rB.1 (h3 x A hx rA.1 hA) (h3 x B hx rB.1 hB)
    exact no (array_of h20 hx hd hA hB hR hR9 hl hr hf rA.2 (fun b hb h => by
      obtain ⟨e, he, rfl⟩ := rB.2 b hb h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      exact ⟨f, hf, rfl⟩) cA cB)

end BalancedCuts
