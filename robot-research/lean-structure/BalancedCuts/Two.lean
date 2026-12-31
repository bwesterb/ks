import BalancedCuts.Three

/-! # Two crossing bases (084d, section 4) -/

open TriangleRules BowTies
open scoped Classical

namespace BalancedCuts

variable {V : Type} {x : V → E} {A B : Finset V} {p y z : Fin 2 → V}

theorem mem_extras {a b : V} : (a, b) ∈ extras x A B ↔ a ∈ A ∧ b ∈ B ∧ Extra x A B a b := by
  simp only [extras, crossings, Finset.mem_filter, Finset.mem_product, Extra]
  tauto

theorem extras_swap (x : V → E) (A B : Finset V) : (extras x B A).card = (extras x A B).card := by
  refine Finset.card_bij (fun e _ => e.swap) (fun e he => ?_) (fun a _ b _ h => Prod.swap_injective h) fun e he => ⟨e.swap, ?_, e.swap_swap⟩
  · obtain ⟨a, b⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := mem_extras.1 he
    exact mem_extras.2 ⟨h2, h1, orth_symm h3, fun ⟨w, hw, k1, k2⟩ => h4 ⟨w, by rwa [Finset.union_comm], k2, k1⟩⟩
  · obtain ⟨a, b⟩ := e
    obtain ⟨h1, h2, h3, h4⟩ := mem_extras.1 he
    exact mem_extras.2 ⟨h2, h1, orth_symm h3, fun ⟨w, hw, k1, k2⟩ => h4 ⟨w, by rwa [Finset.union_comm], k2, k1⟩⟩

/-- Three KS colourings of the enlarged side: every terminal exactly once, every end of an extra at most once. -/
theorem marks_side (I : CutInputs) (h : Setup x A B) (F : Fan x A B 2 p y z) {M : Finset V} (hM : M.card ≤ 2) : Thrice x (A ∪ ends p) (ends p) M := by
  have c1 := card_side h F
  have c3 := ends_split h F
  have c4 := ends_card (p := p)
  have hA := h.cA
  refine thrice_cover 18 4 (fun x S T M hx hS hc hT hT3 hM => marks_covered I.three I.four hx hS hc hT hT3 hM) ((ends p).filter (· ∈ A)).card x _ _ _ h.rays Finset.subset_union_right (by omega) (by omega) ?_ (by omega)
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨hv, k⟩ := Finset.mem_filter.1 hv
  obtain ⟨i, rfl⟩ := of_ends hv
  exact Finset.mem_filter.2 ⟨hv, (F.side i).elim (fun s => s.1) fun s => (k (covered_end h F i s.1)).elim⟩

theorem count_pairs : ∀ ip iq jp jq : Fin 3, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun e => (e.1 = ip ↔ e.2 = jp) ∧ (e.1 = iq ↔ e.2 = jq)).card ≤ 2 → ip = iq ∧ jp ≠ jq ∨ ip ≠ iq ∧ jp = jq := by
  decide +kernel

theorem free_pairs : ∀ i j k : Fin 3, j ≠ k → ∃ i1 i2 l : Fin 3, i1 ≠ i2 ∧ i1 ≠ i ∧ i2 ≠ i ∧ l ≠ j ∧ l ≠ k := by decide +kernel

/-- **One side shows 11, 00, 00 and the other 10, 01, 00**: impossible. -/
theorem half (I : CutInputs) (h : Setup x A B) (F : Fan x A B 2 p y z) (hX : (extras x A B).card ≤ 2) {c d : Fin 3 → Set V} (hc : ∀ i, IsColouring x (A ∪ ends p : Finset V) (c i))
    (hd : ∀ i, IsColouring x (B ∪ ends p : Finset V) (d i)) {i j k : Fin 3} (c0 : ∀ l, p 0 ∈ c l ↔ l = i) (c1 : ∀ l, p 1 ∈ c l ↔ l = i) (d0 : ∀ l, p 0 ∈ d l ↔ l = j) (d1 : ∀ l, p 1 ∈ d l ↔ l = k) (jk : j ≠ k)
    (oc : ∀ e ∈ extras x A B, ∀ i j, e.1 ∈ c i → e.1 ∈ c j → i = j) (od : ∀ e ∈ extras x A B, ∀ i j, e.2 ∈ d i → e.2 ∈ d j → i = j) : False := by
  have hx := h.rays
  have h20 := zero20 I.searches
  have g : ∀ {c d : Set V}, IsColouring x (A ∪ ends p : Finset V) c → IsColouring x (B ∪ ends p : Finset V) d → (p 0 ∈ c ↔ p 0 ∈ d) → (p 1 ∈ c ↔ p 1 ∈ d) → ∃ e ∈ extras x A B, e.1 ∈ c ∧ e.2 ∈ d :=
    fun hc hd e0 e1 => by
      obtain ⟨a, ha, b, hb, e, k⟩ := glue h F hc hd (by intro i; fin_cases i; exacts [e0, e1])
      exact ⟨(a, b), mem_extras.2 ⟨ha, hb, e⟩, k⟩
  obtain ⟨i1, i2, l, i12, h1, h2, lj, lk⟩ := free_pairs i j k jk
  obtain ⟨e1, he1, a1, b1⟩ := g (hc i1) (hd l) (iff_of_false (mt (c0 i1).1 h1) (mt (d0 l).1 lj)) (iff_of_false (mt (c1 i1).1 h1) (mt (d1 l).1 lk))
  obtain ⟨e2, he2, a2, b2⟩ := g (hc i2) (hd l) (iff_of_false (mt (c0 i2).1 h2) (mt (d0 l).1 lj)) (iff_of_false (mt (c1 i2).1 h2) (mt (d1 l).1 lk))
  have e12 : e1 ≠ e2 := fun e => i12 (oc e1 he1 i1 i2 a1 (e ▸ a2))
  have all : ∀ e ∈ extras x A B, e = e1 ∨ e = e2 := fun e he => by
    have : ({e1, e2} : Finset (V × V)) = extras x A B := Finset.eq_of_subset_of_card_le (Finset.insert_subset he1 (Finset.singleton_subset_iff.2 he2)) (by rw [Finset.card_pair e12]; exact hX)
    have k : e ∈ ({e1, e2} : Finset (V × V)) := by rw [this]; exact he
    simpa using k
  have inl : ∀ e ∈ extras x A B, e.2 ∈ d l := fun e he => (all e he).elim (fun k => k ▸ b1) fun k => k ▸ b2
  have pq : p 0 ≠ p 1 := fun e => jk ((d1 j).1 (e ▸ (d0 j).2 rfl))
  have no : ¬Orth x (p 0) (p 1) := apart hx (hc i) ((c0 i).2 rfl) ((c1 i).2 rfl)
  have pd : ∀ i, p i ∉ d l := by intro i; fin_cases i; exacts [mt (d0 l).1 lj, mt (d1 l).1 lk]
  have free : ∀ i, ∀ w, ¬((w, p i) ∈ extras x A B) := fun i w he => pd i (inl _ he)
  -- the first side forces equality
  have eq : ∀ e, IsColouring x (A ∪ ends p : Finset V) e → (p 0 ∈ e ↔ p 1 ∈ e) := fun e he => by
    by_contra k'
    by_cases k0 : p 0 ∈ e
    · have k1 : p 1 ∉ e := fun k1 => k' (iff_of_true k0 k1)
      obtain ⟨f, hf, -, k3⟩ := g he (hd j) (iff_of_true k0 ((d0 j).2 rfl)) (iff_of_false k1 (mt (d1 j).1 jk))
      exact lj (od f hf l j (inl f hf) k3)
    · have k1 : p 1 ∈ e := by_contra fun k1 => k' (iff_of_false k0 k1)
      obtain ⟨f, hf, -, k3⟩ := g he (hd k) (iff_of_false k0 (mt (d0 k).1 jk.symm)) (iff_of_true k1 ((d1 k).2 rfl))
      exact lk (od f hf l k (inl f hf) k3)
  have inj : Function.Injective p := by intro a b e; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd e pq | exact absurd e.symm pq
  have no' : ∀ a b, ¬Orth x (p a) (p b) := by
    intro a b o
    fin_cases a <;> fin_cases b
    exacts [hx.ne_of_orth o rfl, no o, no (orth_symm o), hx.ne_of_orth o rfl]
  have nb : ∀ i, p i ∈ B → ∀ w ∈ A, Orth x (p i) w → w = y i ∨ w = z i := fun i hi w hw o => by
    rcases crossing F hw hi (orth_symm o) (fun k => free i w (mem_extras.2 ⟨hw, hi, k⟩)) with ⟨a, e, -⟩ | ⟨a, e, k⟩
    · exact absurd (e ▸ o) (no' _ _)
    · rwa [← inj e] at k
  have low : ∀ i, p i ∈ B → LowDegree x (A ∪ ends p) (p i) := fun i hi => ⟨y i, z i, fun w hw o => (Finset.mem_union.1 hw).elim (fun hw => nb i hi w hw o) fun hw => by
    obtain ⟨a, rfl⟩ := of_ends hw; exact absurd o (no' _ _)⟩
  have m : ∀ i, p i ∈ A ∪ ends p := fun i => Finset.mem_union_right _ (mem_ends i)
  have key := I.equal x (A ∪ ends p) (p 0) (p 1) hx (m 0) (m 1) pq eq
  have cc := card_side h F
  have ce := ends_card (p := p)
  have cA := h.cA
  have yz : ∀ i, p i ∈ B → y i ∈ A ∧ z i ∈ A := fun i hi => (F.side i).elim (fun s => (not_both h s.1 hi).elim) fun s => s.2
  by_cases h0 : p 0 ∈ B
  · by_cases h1 : p 1 ∈ B
    · refine two_copies I.equal I.two h20 hx cA (fun k => not_both h k h0) (fun k => not_both h k h1) pq no (yz 0 h0).1 (yz 0 h0).2 (yz 1 h1).1 (yz 1 h1).2 (F.base 0) (F.base 1) (nb 0 h0) (nb 1 h1) fun c hc => eq c ?_
      have e : insert (p 0) (insert (p 1) A) = A ∪ ends p := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro (rfl | rfl | k)
          exacts [Or.inr (mem_ends 0), Or.inr (mem_ends 1), Or.inl k]
        · rintro (k | k)
          · tauto
          · obtain ⟨i, rfl⟩ := of_ends k
            fin_cases i <;> tauto
      rwa [e] at hc
    · have : ((ends p).filter (· ∈ B)).card ≤ 1 := Finset.card_le_one.2 (by
        have : ∀ v ∈ (ends p).filter (· ∈ B), v = p 0 := fun v hv => by
          obtain ⟨hv, hb⟩ := Finset.mem_filter.1 hv
          obtain ⟨i, rfl⟩ := of_ends hv
          fin_cases i
          exacts [rfl, absurd hb h1]
        exact fun a ha b hb => (this a ha).trans (this b hb).symm)
      exact (key (by omega)).2.1 (low 0 h0)
  · by_cases h1 : p 1 ∈ B
    · have : ((ends p).filter (· ∈ B)).card ≤ 1 := Finset.card_le_one.2 (by
        have : ∀ v ∈ (ends p).filter (· ∈ B), v = p 1 := fun v hv => by
          obtain ⟨hv, hb⟩ := Finset.mem_filter.1 hv
          obtain ⟨i, rfl⟩ := of_ends hv
          fin_cases i
          exacts [absurd hb h0, rfl]
        exact fun a ha b hb => (this a ha).trans (this b hb).symm)
      exact (key (by omega)).2.2 (low 1 h1)
    · have : ((ends p).filter (· ∈ B)).card = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv => by
        obtain ⟨i, rfl⟩ := of_ends hv
        fin_cases i
        exacts [h0, h1])
      have := (key (by omega)).1
      omega

/-- **Two crossing bases need three extras** (section 4). -/
theorem two_bases (I : CutInputs) (h : Setup x A B) (F : Fan x A B 2 p y z) : 3 ≤ (extras x A B).card := by
  by_contra hX
  have hX : (extras x A B).card ≤ 2 := by omega
  obtain ⟨c, hc, c1, c2⟩ := marks_side I h F (M := (extras x A B).image Prod.fst) (Finset.card_image_le.trans hX)
  obtain ⟨d, hd, d1, d2⟩ := marks_side I h.swap F.swap (M := (extras x A B).image Prod.snd) (Finset.card_image_le.trans hX)
  have oc : ∀ e ∈ extras x A B, ∀ i j, e.1 ∈ c i → e.1 ∈ c j → i = j := fun e he => c2 e.1 (Or.inr (Finset.mem_image_of_mem _ he))
  have od : ∀ e ∈ extras x A B, ∀ i j, e.2 ∈ d i → e.2 ∈ d j → i = j := fun e he => d2 e.2 (Or.inr (Finset.mem_image_of_mem _ he))
  choose! ci hci using c1
  choose! di hdi using d1
  have cc : ∀ a l, p a ∈ c l ↔ l = ci (p a) := fun a l => ⟨fun k => c2 _ (Or.inl (mem_ends a)) _ _ k (hci _ (mem_ends a)), fun k => k ▸ hci _ (mem_ends a)⟩
  have dd : ∀ a l, p a ∈ d l ↔ l = di (p a) := fun a l => ⟨fun k => d2 _ (Or.inl (mem_ends a)) _ _ k (hdi _ (mem_ends a)), fun k => k ▸ hdi _ (mem_ends a)⟩
  let G := (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun e => (e.1 = ci (p 0) ↔ e.2 = di (p 0)) ∧ (e.1 = ci (p 1) ↔ e.2 = di (p 1))
  have hG : ∀ e ∈ G, ∃ f ∈ extras x A B, f.1 ∈ c e.1 ∧ f.2 ∈ d e.2 := fun e he => by
    obtain ⟨-, k0, k1⟩ := Finset.mem_filter.1 he
    obtain ⟨a, ha, b, hb, k, k'⟩ := glue h F (hc e.1) (hd e.2) (by intro i; rw [cc, dd]; fin_cases i; exacts [k0, k1])
    exact ⟨(a, b), mem_extras.2 ⟨ha, hb, k⟩, k'⟩
  haveI : Nonempty (V × V) := ⟨(p 0, p 0)⟩
  choose! f hf f1 f2 using hG
  have := Finset.card_le_card_of_injOn f hf fun e he e' he' k => Prod.ext (oc _ (hf e he) _ _ (f1 e he) (by have k : f e = f e' := k; rw [k]; exact f1 e' he')) (od _ (hf e he) _ _ (f2 e he) (by have k : f e = f e' := k; rw [k]; exact f2 e' he'))
  rcases count_pairs (ci (p 0)) (ci (p 1)) (di (p 0)) (di (p 1)) (by convert this.trans hX) with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact half I h F hX hc hd (cc 0) (fun l => by rw [cc 1, k1]) (dd 0) (dd 1) k2 oc od
  · have sw : ∀ e ∈ extras x B A, e.swap ∈ extras x A B := fun ⟨a, b⟩ he => by
      obtain ⟨h1, h2, h3, h4⟩ := mem_extras.1 he
      exact mem_extras.2 ⟨h2, h1, orth_symm h3, fun ⟨w, hw, k1, k2⟩ => h4 ⟨w, by rwa [Finset.union_comm], k2, k1⟩⟩
    exact half I h.swap F.swap (by rwa [extras_swap]) hd hc (dd 0) (fun l => by rw [dd 1, k2]) (cc 0) (cc 1) k1 (fun e he => od _ (sw e he)) fun e he => oc _ (sw e he)

end BalancedCuts
