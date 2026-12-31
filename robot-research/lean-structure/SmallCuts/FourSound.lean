import SmallCuts.Four

/-! # The check of `Four.lean` is sound; four triangles on at most nine points -/

open Classical

namespace SmallCuts
open ThreeTerminals OneCut

variable {W : Type} {G : SimpleGraph W}

theorem go_sound (hsq : SevenApart.NoSquare G) {f : ℕ → W} {C : List ℕ} : ∀ {l : List (ℕ × ℕ)} {K : ℕ}, go C l K = true → Emb G 10 K f →
    (∀ i < 10, ∀ j < 10, aj K i j = true → aj K j i = true) → (∀ i < 10, ∀ j < i, G.Adj (f i) (f j) → aj K i j = true ∨ (i, j) ∈ l) →
    (∀ e ∈ l, e.1 < 10 ∧ e.2 < 10) → ∃ K', leaf4 C K' = true ∧ Emb G 10 K' f ∧ Exact G 10 K' f
  | [], K, h, hf, sym, done, _ => by
    refine ⟨K, h, hf, fun i hi j hj hij => ?_⟩
    rcases lt_trichotomy j i with l | rfl | l
    · exact (done i hi j l hij).resolve_right (by simp)
    · exact absurd rfl hij.ne
    · exact sym _ hj _ hi ((done j hj i l hij.symm).resolve_right (by simp))
  | (i, j) :: l, K, h, hf, sym, done, hl => by
    have hij := hl (i, j) (by simp)
    have hl' : ∀ e ∈ l, e.1 < 10 ∧ e.2 < 10 := fun e he => hl e (by simp [he])
    rw [go, force_eq, force_eq, force_eq] at h
    cases h0 : aj K i j
    · rw [h0, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases nadj : G.Adj (f i) (f j)
      · -- the edge is there: it closes no path of three edges
        have h2 := h.2.resolve_left fun hb => by
          obtain ⟨b, hb, hb', -, h3⟩ := tb_stp.1 hb
          obtain ⟨a, ha1, ha', -, h2⟩ := tb_stp.1 hb'
          rw [tb_nb, Bool.and_eq_true] at ha'
          have h1 := ha'.2
          have ib : f i ≠ f b := fun e => by
            have := hf.inj i hij.1 b hb e; subst this; rw [h0] at h3; exact absurd h3 (by decide)
          have aj' : f a ≠ f j := fun e => by
            have := hf.inj a ha1 j hij.2 e; subst this; rw [h0] at h1; exact absurd h1 (by decide)
          exact hsq (f i) (f a) (f b) (f j) ib aj' (hf.adj i hij.1 a ha1 h1) (hf.adj a ha1 b hb h2) (hf.adj b hb j hij.2 h3) nadj.symm
        refine go_sound hsq h2 (adj_ed (by norm_num) hf hij.1 hij.2 nadj) (fun a ha b hb h => ?_) (fun a ha b hb h => ?_) hl'
        · rw [aj_lor, Bool.or_eq_true, aj_ed (by omega) (by omega) (by omega) (by omega)] at h ⊢
          rcases h with h | h | h
          exacts [Or.inl (sym a ha b hb h), Or.inr (Or.inr ⟨h.2, h.1⟩), Or.inr (Or.inl ⟨h.2, h.1⟩)]
        · rw [aj_lor, Bool.or_eq_true, aj_ed (by omega) (by omega) (by omega) (by omega)]
          rcases done a ha b hb h with h | h
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.1 h with h | h
            · exact Or.inl (Or.inr (Or.inl (Prod.mk.inj h)))
            · exact Or.inr h
      · refine go_sound hsq h.1 hf sym (fun a ha' b hb hab => ?_) hl'
        rcases done a ha' b hb hab with h1 | h1
        · exact Or.inl h1
        · rcases List.mem_cons.1 h1 with h1 | h1
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact absurd hab nadj
          · exact Or.inr h1
    · rw [h0, Bool.cond_true] at h
      refine go_sound hsq h hf sym (fun a ha' b hb h => ?_) hl'
      rcases done a ha' b hb h with h1 | h1
      · exact Or.inl h1
      · rcases List.mem_cons.1 h1 with h1 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact Or.inl h0
        · exact Or.inr h1

theorem leaf4_sound {f : ℕ → W} {C : List ℕ} {K q : ℕ} (h : leaf4 C K = true) (hf : Emb G 10 K f) (hx : Exact G 10 K f) (hq : q < 9) :
    ∃ S : Set W, (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ (∀ a b c, T3 G a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧ f 9 ∈ S ∧ f q ∉ S := by
  have h := allB_iff.1 h q hq
  rw [List.any_eq_true] at h
  obtain ⟨c, -, h⟩ := h
  rw [force_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', okC, Bool.and_eq_true, allB_iff, allB_iff] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have mem : ∀ {i}, i < 10 → (f i ∈ setOf' 10 f c ↔ tb c i = true) := fun hi => mem_setOf' hf hi
  refine ⟨setOf' 10 f c, ?_, ?_, (mem (by norm_num)).2 h2, fun e => by rw [(mem (by omega)).1 e] at h1; exact absurd h1 (by decide)⟩
  · rintro _ ⟨i, hi, ci, rfl⟩ _ ⟨j, hj, cj, rfl⟩ hij
    have h1 := h3 i hi
    rw [ci, Bool.not_true, Bool.false_or, Nat.beq_eq] at h1
    have := (eq_zero_iff.1 h1) j
    rw [tb_land, tb_nb, hx i hi j hj hij, cj] at this
    simp at this; omega
  · intro a b d h
    obtain ⟨i, hi, rfl⟩ := hf.surj a
    obtain ⟨j, hj, rfl⟩ := hf.surj b
    obtain ⟨k, hk, rfl⟩ := hf.surj d
    rw [mem hi, mem hj, mem hk]
    have key : ∀ i < 10, ∀ j < i, ∀ k < 10, G.Adj (f i) (f j) → G.Adj (f i) (f k) → G.Adj (f j) (f k) → tb c i = true ∨ tb c j = true ∨ tb c k = true := by
      intro i hi j hj k hk e1 e2 e3
      have := allB_iff.1 (h4 i hi) j hj
      rw [hx i hi j (by omega) e1, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.or_eq_true, beq_iff] at this
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have h' := congrArg (fun y => tb y k) h
        simp only [tb_land, tb_nb, hx i hi k hk e2, hx j (by omega) k hk e3] at h'
        have k16 : k < 16 := by omega
        simp only [k16, decide_true, Bool.true_and] at h'
        exact Or.inr (Or.inr h')
    rcases lt_trichotomy j i with l | rfl | l
    · exact key i hi j l k hk h.1 h.2.1 h.2.2
    · exact absurd rfl h.1.ne
    · rcases key j hj i l k hk h.1.symm h.2.2 h.2.1 with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]

theorem mem_pairs10 {i j : ℕ} : (i, j) ∈ pairs10 ↔ i < 10 ∧ j < i := by simp [pairs10]

theorem aj_tri3 {a b c p q : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hp : p < 10) (hq : q < 10) : aj (tri3 a b c) p q = true ↔
    ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∨ ((p = a ∧ q = c) ∨ (p = c ∧ q = a)) ∨ ((p = b ∧ q = c) ∨ (p = c ∧ q = b)) := by
  rw [tri3, aj_lor, aj_lor, Bool.or_eq_true, Bool.or_eq_true, aj_ed (by omega) (by omega) (by omega) (by omega),
    aj_ed (by omega) (by omega) (by omega) (by omega), aj_ed (by omega) (by omega) (by omega) (by omega)]

theorem aj_tri3_symm {a b c p q : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hp : p < 10) (hq : q < 10) (h : aj (tri3 a b c) p q = true) :
    aj (tri3 a b c) q p = true := by
  rw [aj_tri3 ha hb hc hq hp]
  rw [aj_tri3 ha hb hc hp hq] at h
  rcases h with (h | h) | (h | h) | h | h
  exacts [Or.inl (Or.inr h.symm), Or.inl (Or.inl h.symm), Or.inr (Or.inl (Or.inr h.symm)), Or.inr (Or.inl (Or.inl h.symm)),
    Or.inr (Or.inr (Or.inr h.symm)), Or.inr (Or.inr (Or.inl h.symm))]

/-- **The configuration of four triangles.**  `g 9` can be in, with any other point out. -/
theorem four_pick (hG : NoSquare G) {g : Fin 10 → W} (inj : Function.Injective g) {i j : Fin 10} (hi : i.1 < 5) (hj : j.1 < 7)
    (t1 : T3 G (g 0) (g 1) (g 2)) (t2 : T3 G (g 0) (g 3) (g 4)) (t3 : T3 G (g i) (g 5) (g 6)) (t4 : T3 G (g j) (g 7) (g 8))
    {q : Fin 10} (hq : q ≠ 9) : ∃ S : Set W, S ⊆ Set.range g ∧ (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧
      (∀ a ∈ Set.range g, ∀ b ∈ Set.range g, ∀ c ∈ Set.range g, T3 G a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧ g 9 ∈ S ∧ g q ∉ S := by
  let H := G.comap g
  have hH : SevenApart.NoSquare H := fun a b c d ac bd h1 h2 h3 h4 => hG _ _ _ _ (inj.ne ac) (inj.ne bd) h1 h2 h3 h4
  let f : ℕ → Fin 10 := fun k => if h : k < 10 then ⟨k, h⟩ else 0
  have fv : ∀ k (h : k < 10), f k = ⟨k, h⟩ := fun k h => by simp [f, h]
  have adj3 : ∀ {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10), T3 G (g ⟨a, ha⟩) (g ⟨b, hb⟩) (g ⟨c, hc⟩) → ∀ p < 10, ∀ q < 10,
      aj (tri3 a b c) p q = true → H.Adj (f p) (f q) := by
    intro a b c ha hb hc h p hp q hq e
    rw [fv p hp, fv q hq]
    change G.Adj _ _
    rw [aj_tri3 ha hb hc hp hq] at e
    rcases e with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.1, h.1.symm, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm]
  have emb : Emb H 10 (K0 i j) f := by
    refine ⟨fun a ha b hb e => by rw [fv a ha, fv b hb] at e; exact congrArg Fin.val e, fun w => ⟨w, w.2, by rw [fv w w.2]⟩, fun p hp q hq e => ?_⟩
    rw [K0, aj_lor, aj_lor, aj_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at e
    rcases e with e | e | e | e
    exacts [adj3 (by norm_num) (by norm_num) (by norm_num) t1 p hp q hq e, adj3 (by norm_num) (by norm_num) (by norm_num) t2 p hp q hq e,
      adj3 i.2 (by norm_num) (by norm_num) t3 p hp q hq e, adj3 j.2 (by norm_num) (by norm_num) t4 p hp q hq e]
  have sym : ∀ a < 10, ∀ b < 10, aj (K0 i j) a b = true → aj (K0 i j) b a = true := by
    intro a ha b hb e
    rw [K0, aj_lor, aj_lor, aj_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at e ⊢
    rcases e with e | e | e | e
    exacts [Or.inl (aj_tri3_symm (by norm_num) (by norm_num) (by norm_num) ha hb e), Or.inr (Or.inl (aj_tri3_symm (by norm_num) (by norm_num) (by norm_num) ha hb e)),
      Or.inr (Or.inr (Or.inl (aj_tri3_symm i.2 (by norm_num) (by norm_num) ha hb e))), Or.inr (Or.inr (Or.inr (aj_tri3_symm j.2 (by norm_num) (by norm_num) ha hb e)))]
  obtain ⟨K', h1, h2, h3⟩ := go_sound hH (four_check i hi j hj) emb sym (fun a ha b hb _ => Or.inr (mem_pairs10.2 ⟨ha, hb⟩))
    fun e he => by have := (mem_pairs10 (i := e.1) (j := e.2)).1 he; omega
  have q9 : q.1 < 9 := by have := q.2; have : q.1 ≠ 9 := fun e => hq (Fin.ext e); omega
  obtain ⟨S, k1, k2, k3, k4⟩ := leaf4_sound h1 h2 h3 q9
  rw [fv 9 (by norm_num)] at k3
  rw [fv q q.2] at k4
  refine ⟨g '' S, Set.image_subset_range _ _, ?_, ?_, ⟨_, k3, rfl⟩, fun ⟨r, hr, e⟩ => k4 (inj e ▸ hr)⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact k1 a ha b hb h
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    rw [inj.mem_set_image, inj.mem_set_image, inj.mem_set_image]
    exact k2 a b c h

theorem inj10 {z a b d e f g h i p : W} (h1 : z ≠ a ∧ z ≠ b ∧ a ≠ b) (h2 : z ≠ d ∧ z ≠ e ∧ d ≠ e) (h3 : f ≠ g ∧ h ≠ i)
    (a1 : ¬(a = z ∨ a = d ∨ a = e)) (a2 : ¬(b = z ∨ b = d ∨ b = e)) (a3 : ¬(f = z ∨ f = a ∨ f = b ∨ f = d ∨ f = e))
    (a4 : ¬(g = z ∨ g = a ∨ g = b ∨ g = d ∨ g = e)) (a5 : ¬(h = z ∨ h = a ∨ h = b ∨ h = d ∨ h = e ∨ h = f ∨ h = g))
    (a6 : ¬(i = z ∨ i = a ∨ i = b ∨ i = d ∨ i = e ∨ i = f ∨ i = g))
    (a7 : ¬(p = z ∨ p = a ∨ p = b ∨ p = d ∨ p = e ∨ p = f ∨ p = g ∨ p = h ∨ p = i)) :
    Function.Injective (![z, a, b, d, e, f, g, h, i, p] : Fin 10 → W) := by
  rw [← List.nodup_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The configuration with explicit points. -/
theorem four_explicit (hG : NoSquare G) {z a b d e f g h i p y c : W} (inj : Function.Injective (![z, a, b, d, e, f, g, h, i, p] : Fin 10 → W))
    (T1 : T3 G z a b) (T2 : T3 G z d e) (T3' : T3 G y f g) (T4 : T3 G c h i) (y1 : y = z ∨ y = a ∨ y = b ∨ y = d ∨ y = e)
    (c1 : c = z ∨ c = a ∨ c = b ∨ c = d ∨ c = e ∨ c = f ∨ c = g) {U : Finset W}
    (hU : ∀ v, v ∈ U ↔ v = p ∨ v = z ∨ v = a ∨ v = b ∨ v = d ∨ v = e ∨ v = f ∨ v = g ∨ v = h ∨ v = i) {w : W} 
    (hw : w = z ∨ w = a ∨ w = b ∨ w = d ∨ w = e ∨ w = f ∨ w = g ∨ w = h ∨ w = i) (wp : w ≠ p) :
    ∃ S : Set W, S ⊆ U ∧ (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, T3 G a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧ p ∈ S ∧ w ∉ S := by
  let k : Fin 10 → W := ![z, a, b, d, e, f, g, h, i, p]
  have rg : ∀ v, v ∈ Set.range k ↔ v ∈ U := by
    intro v
    rw [hU]
    constructor
    · rintro ⟨m, rfl⟩
      fin_cases m
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))), Or.inl rfl]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨9, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩]
  obtain ⟨m, hm, my⟩ : ∃ m : Fin 10, m.1 < 5 ∧ k m = y := by
    rcases y1 with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩]
  obtain ⟨n, hn, nc⟩ : ∃ m : Fin 10, m.1 < 7 ∧ k m = c := by
    rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩, ⟨6, by decide, rfl⟩]
  obtain ⟨q, hq⟩ := (rg w).2 ((hU w).2 (Or.inr hw))
  have q9 : q ≠ 9 := by
    rintro rfl
    exact wp (show p = w from hq).symm
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := four_pick hG (g := k) inj hm hn T1 T2 (by rw [my]; exact T3') (by rw [nc]; exact T4) q9
  refine ⟨S, fun v hv => (rg v).1 (s1 hv), s2, fun a ha b hb c hc => s3 a ((rg a).2 ha) b ((rg b).2 hb) c ((rg c).2 hc), s4, hq ▸ s5⟩

/-- Four triangles on at most nine points, and a further point `p`: for every other point `w` some set without an edge meets every
triangle, contains `p` and not `w`. -/
theorem four_triangles (hG : NoSquare G) {F : Finset (Finset W)} (hF : ∀ t ∈ F, Tri G t) (h4 : F.card = 4) (h9 : (F.biUnion id).card ≤ 9)
    {p : W} (hp : p ∉ F.biUnion id) {w : W} (hw : w ∈ F.biUnion id) :
    ∃ S : Set W, S ⊆ insert p (F.biUnion id : Finset W) ∧ (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧
      (∀ a ∈ insert p (F.biUnion id : Finset W), ∀ b ∈ insert p (F.biUnion id : Finset W), ∀ c ∈ insert p (F.biUnion id : Finset W),
        T3 G a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧ p ∈ S ∧ w ∉ S := by
  -- one triangle after another with a single point in common with the rest
  have step : ∀ (F : Finset (Finset W)) (k : ℕ), (∀ t ∈ F, Tri G t) → F.card = k + 2 → k ≤ 2 → (F.biUnion id).card ≤ 2 * (k + 2) + 1 →
      ∃ t ∈ F, ((F.erase t).biUnion id).card = 2 * (k + 1) + 1 ∧ ∃ c h i, T3 G c h i ∧ t = {c, h, i} ∧ c ∈ (F.erase t).biUnion id ∧
        h ∉ (F.erase t).biUnion id ∧ i ∉ (F.erase t).biUnion id := by
    intro F k hF hk k2 hU
    obtain ⟨t, ht, hl⟩ := hG.leaf hF (Finset.card_pos.1 (by omega)) (by omega)
    have h1 := hG.cover k (by omega) (F.erase t) (fun s hs => hF s (Finset.mem_of_mem_erase hs)) (by rw [Finset.card_erase_of_mem ht]; omega)
    have h2 : F.biUnion id = t ∪ (F.erase t).biUnion id := by
      conv_lhs => rw [← Finset.insert_erase ht]
      rw [Finset.biUnion_insert]; rfl
    have h3 := Finset.card_union_add_card_inter t ((F.erase t).biUnion id)
    rw [← h2, (hF t ht).2] at h3
    rw [Finset.card_erase_of_mem ht] at h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (t ∩ (F.erase t).biUnion id).card = 1 by omega)
    have c1 : c ∈ t ∩ (F.erase t).biUnion id := by rw [hc]; simp
    obtain ⟨h, i, e1, e2, e3, e⟩ := TriangleRules.tri_mem (hF t ht) (Finset.mem_inter.1 c1).1
    refine ⟨t, ht, by omega, c, h, i, ⟨e1, e2, e3⟩, e, (Finset.mem_inter.1 c1).2, fun k => ?_, fun k => ?_⟩
    · have : h ∈ t ∩ (F.erase t).biUnion id := Finset.mem_inter.2 ⟨by rw [e]; simp, k⟩
      rw [hc, Finset.mem_singleton] at this; exact e1.ne this.symm
    · have : i ∈ t ∩ (F.erase t).biUnion id := Finset.mem_inter.2 ⟨by rw [e]; simp, k⟩
      rw [hc, Finset.mem_singleton] at this; exact e2.ne this.symm
  have er : ∀ {F : Finset (Finset W)} {t}, (∀ t ∈ F, Tri G t) → ∀ s ∈ F.erase t, Tri G s := fun hF s hs => hF s (Finset.mem_of_mem_erase hs)
  have un : ∀ {F : Finset (Finset W)} {t}, t ∈ F → F.biUnion id = t ∪ (F.erase t).biUnion id := fun {F t} ht => by
    conv_lhs => rw [← Finset.insert_erase ht]
    rw [Finset.biUnion_insert]; rfl
  obtain ⟨t1, h1, u1, c, h, i, T1, e1, c1, c2, c3⟩ := step F 2 hF h4 le_rfl h9
  obtain ⟨t2, h2, u2, y, f, g, T2, e2, y1, y2, y3⟩ := step (F.erase t1) 1 (er hF) (by rw [Finset.card_erase_of_mem h1]; omega) (by omega) (by omega)
  obtain ⟨t3, h3, u3, z, a, b, T3', e3, z1, z2, z3⟩ := step ((F.erase t1).erase t2) 0 (er (er hF)) (by
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega) (by omega) (by omega)
  obtain ⟨t4, e4⟩ := Finset.card_eq_one.1 (show (((F.erase t1).erase t2).erase t3).card = 1 by
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega)
  have h4' : t4 ∈ ((F.erase t1).erase t2).erase t3 := by rw [e4]; simp
  have U4 : (((F.erase t1).erase t2).erase t3).biUnion id = t4 := by rw [e4]; simp
  rw [U4] at z1 z2 z3
  obtain ⟨d, e, E1, E2, E3, e5⟩ := TriangleRules.tri_mem (er (er (er hF)) _ h4') z1
  have V3 : ∀ v, v ∈ ((F.erase t1).erase t2).biUnion id ↔ v = z ∨ v = a ∨ v = b ∨ v = d ∨ v = e := fun v => by
    rw [un h3, U4, e3, e5]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have V2 : ∀ v, v ∈ (F.erase t1).biUnion id ↔ v = z ∨ v = a ∨ v = b ∨ v = d ∨ v = e ∨ v = f ∨ v = g := fun v => by
    rw [un h2, Finset.mem_union, V3, e2]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have := (V3 y).1 y1
    clear * - this
    grind
  have V1 : ∀ v, v ∈ F.biUnion id ↔ v = z ∨ v = a ∨ v = b ∨ v = d ∨ v = e ∨ v = f ∨ v = g ∨ v = h ∨ v = i := fun v => by
    rw [un h1, Finset.mem_union, V2, e1]; simp only [Finset.mem_insert, Finset.mem_singleton]
    have := (V2 c).1 c1
    clear * - this
    grind
  rw [V3] at y1 y2 y3
  rw [V2] at c1 c2 c3
  rw [e5] at z2 z3
  rw [V1] at hp hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at z2 z3
  have inj := inj10 ⟨T3'.1.ne, T3'.2.1.ne, T3'.2.2.ne⟩ ⟨E1.ne, E2.ne, E3.ne⟩ ⟨T2.2.2.ne, T1.2.2.ne⟩ z2 z3 y2 y3 c2 c3 hp
  have hU : ∀ v, v ∈ insert p (F.biUnion id : Finset W) ↔ v = p ∨ v = z ∨ v = a ∨ v = b ∨ v = d ∨ v = e ∨ v = f ∨ v = g ∨ v = h ∨ v = i := fun v => by
    rw [Finset.mem_insert, V1]
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := four_explicit hG inj T3' ⟨E1, E2, E3⟩ T2 T1 y1 c1 hU ((V1 w).1 ((V1 w).2 hw)) (fun e => hp (e ▸ hw))
  exact ⟨S, fun v hv => (by have := s1 hv; simpa using this), s2, s3, s4, s5⟩

end SmallCuts
