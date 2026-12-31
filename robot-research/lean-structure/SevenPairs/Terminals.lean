import SevenPairs.Patterns

/-!
# From the outside graph to terminals with a pattern

`Outside`: what sections 1 and 2 use of the pairs outside `S`, their normals and the colourings of the other rays, without geometry.
-/

open SevenApart

namespace SevenPairs

variable {W : Type} [Fintype W] {Y : Type}

/-- Pairs `v`, `mu v` of joined vertices; `H v` is the normal of the pair of `v`; `Col` are the colourings (sets of the 1s) of the other
rays; `O` = "at a right angle". -/
structure Outside (G : SimpleGraph W) (mu : W → W) (H : W → Y) (Col : Set Y → Prop) (O : Y → Y → Prop) : Prop where
  square : NoSquare G
  tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a
  adj : ∀ v, G.Adj v (mu v)
  inv : ∀ v, mu (mu v) = v
  normal : ∀ v, H (mu v) = H v
  contact : ∀ v w, G.Adj v w → w ≠ mu v → H v ≠ H w ∧ ¬O (H v) (H w)
  shared : ∀ v w z, v ≠ w → w ≠ mu v → G.Adj v z → G.Adj w z → H v ≠ H w
  one : ∀ v, ∃ c, Col c ∧ H v ∈ c
  sel : ∀ c, Col c → ∀ T : Set W, (∀ v ∈ T, ∀ w ∈ T, ¬G.Adj v w) → ∃ v, H v ∉ c ∧ v ∉ T ∧ mu v ∉ T

/-- `n` terminals among the normals with the pattern `P`. -/
def Shows (H : W → Y) (Col : Set Y → Prop) (O : Y → Y → Prop) (P : Pattern) : Prop :=
  ∃ τ : Fin P.n → W, Function.Injective (H ∘ τ) ∧ (∀ i j : Fin P.n, i ≠ j → P.contact i j → ¬O (H (τ i)) (H (τ j))) ∧
    ∀ i j : Fin P.n, i ≠ j → (∃ c, Col c ∧ H (τ i) ∈ c ∧ H (τ j) ∈ c) → P.allowed i j

variable {G : SimpleGraph W} {mu : W → W} {H : W → Y} {Col : Set Y → Prop} {O : Y → Y → Prop}

/-- **With `s + 1` pairs no `s` vertices are independent.** -/
theorem Outside.indep (D : Outside G mu H Col O) {s : ℕ} (hs : Fintype.card W = 2 * (s + 1)) (t : Finset W) (ht : t.card = s) :
    ∃ v ∈ t, ∃ w ∈ t, G.Adj v w := by
  classical
  by_contra hcon
  push Not at hcon
  have inj : Function.Injective mu := fun a b e => by rw [← D.inv a, e, D.inv]
  have dis : Disjoint t (t.image mu) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    exact hcon w hw _ hv (D.adj w)
  have c2 : (t ∪ t.image mu)ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj, ht, hs]; omega
  have closed : ∀ v ∈ (t ∪ t.image mu)ᶜ, mu v ∈ (t ∪ t.image mu)ᶜ := fun v hv => by
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hv ⊢
    exact ⟨fun h => hv.2 _ h (D.inv v), fun w hw e => hv.1 (inj e ▸ hw)⟩
  obtain ⟨v₀, h₀⟩ := Finset.card_pos.1 (show 0 < (t ∪ t.image mu)ᶜ.card by omega)
  have two : (t ∪ t.image mu)ᶜ = {v₀, mu v₀} := (Finset.eq_of_subset_of_card_le (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h₀
    · rw [Finset.mem_singleton.1 hz]; exact closed _ h₀) (by rw [c2, Finset.card_pair (D.adj v₀).ne])).symm
  obtain ⟨c, hc, h1⟩ := D.one v₀
  obtain ⟨v, h2, h3, h4⟩ := D.sel c hc t hcon
  have : v ∈ (t ∪ t.image mu)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨h3, fun w hw e => h4 (by rw [← e, D.inv]; exact hw)⟩
  rw [two, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  exacts [h2 h1, h2 (by rw [D.normal]; exact h1)]

/-! ### Meaning of the computations -/

theorem mats_sound {t : ℕ} {mu : ℕ → ℕ} : ∀ (f : ℕ) (l : List ℕ), l.Nodup → l.length ≤ f → (∀ a ∈ l, mu a ∈ l ∧ mu a ≠ a ∧ mu (mu a) = a) →
    (∀ a ∈ l, bit (row t a) (mu a) = true) →
    ∃ m ∈ mats t f l, (∀ p ∈ m, p.1 ∈ l ∧ p.2 = mu p.1) ∧ (∀ a ∈ l, ∃ p ∈ m, a = p.1 ∨ a = p.2) ∧
      m.Pairwise fun p q => q.1 ≠ p.1 ∧ q.1 ≠ p.2
  | 0, l, _, hl, _, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨[], by simp [mats], by simp, by simp, List.Pairwise.nil⟩
  | f + 1, [], _, _, _, _ => ⟨[], by simp [mats], by simp, by simp, List.Pairwise.nil⟩
  | f + 1, a :: l, nd, hl, hm, ha => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 nd
    obtain ⟨g1, g2, g3⟩ := hm a List.mem_cons_self
    have g4 : mu a ∈ l := (List.mem_cons.1 g1).resolve_left g2
    have mem : ∀ c, c ∈ l.filter (fun c => !Nat.beq c (mu a)) ↔ c ∈ l ∧ c ≠ mu a := fun c => by
      rw [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff]
    obtain ⟨m, k1, k2, k3, k4⟩ := mats_sound (t := t) (mu := mu) f (l.filter fun c => !Nat.beq c (mu a)) (h2.filter _)
      ((List.length_filter_le _ _).trans (by simpa using hl)) (fun c hc => by
        obtain ⟨c1, c2⟩ := (mem c).1 hc
        obtain ⟨e1, e2, e3⟩ := hm c (List.mem_cons_of_mem _ c1)
        refine ⟨(mem _).2 ⟨(List.mem_cons.1 e1).resolve_left fun e => c2 (by rw [← e, e3]), fun e => h1 ?_⟩, e2, e3⟩
        rw [← g3, ← e, e3]; exact c1) (fun c hc => ha c (List.mem_cons_of_mem _ ((mem c).1 hc).1))
    refine ⟨(a, mu a) :: m, ?_, ?_, ?_, List.Pairwise.cons (fun q hq => ?_) k4⟩
    · rw [mats, List.mem_flatMap]
      exact ⟨mu a, List.mem_filter.2 ⟨g4, ha a List.mem_cons_self⟩, List.mem_map.2 ⟨m, k1, rfl⟩⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨List.mem_cons_self, rfl⟩
      · exact ⟨List.mem_cons_of_mem _ ((mem _).1 (k2 p hp).1).1, (k2 p hp).2⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
      · by_cases e : c = mu a
        · exact ⟨_, List.mem_cons_self, Or.inr e⟩
        · obtain ⟨p, hp, h'⟩ := k3 c ((mem c).2 ⟨hc, e⟩)
          exact ⟨p, List.mem_cons_of_mem _ hp, h'⟩
    · obtain ⟨h3, h4⟩ := (mem _).1 (k2 q hq).1
      exact ⟨fun e => h1 (by rw [← show q.1 = a from e]; exact h3), h4⟩

theorem serves_sound {t : ℕ} : ∀ (l : List (ℕ × ℕ)) (c : List ℕ), serves t l c = true →
    ∃ T : List ℕ, (∀ p ∈ l, p.1 ∈ T ∨ p.2 ∈ T) ∧ (∀ a ∈ T, ∃ p ∈ l, a = p.1 ∨ a = p.2) ∧
      (∀ d ∈ c, ∀ a ∈ T, bit (row t d) a = false) ∧ T.Pairwise fun a b => bit (row t a) b = false
  | [], _, _ => ⟨[], by simp, by simp, by simp, List.Pairwise.nil⟩
  | (a, b) :: l, c, h => by
    have key : ∀ v, v = a ∨ v = b → c.all (fun d => !bit (row t d) v) = true → serves t l (v :: c) = true →
        ∃ T : List ℕ, (∀ p ∈ (a, b) :: l, p.1 ∈ T ∨ p.2 ∈ T) ∧ (∀ a' ∈ T, ∃ p ∈ (a, b) :: l, a' = p.1 ∨ a' = p.2) ∧
          (∀ d ∈ c, ∀ a ∈ T, bit (row t d) a = false) ∧ T.Pairwise fun a b => bit (row t a) b = false := by
      intro v hv h1 h2
      obtain ⟨T, t1, t2, t3, t4⟩ := serves_sound l (v :: c) h2
      simp only [List.all_eq_true, Bool.not_eq_true'] at h1
      refine ⟨v :: T, ?_, ?_, ?_, List.Pairwise.cons (fun b' hb => t3 v List.mem_cons_self b' hb) t4⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hv.imp (fun e => by rw [e]; exact List.mem_cons_self) fun e => by rw [e]; exact List.mem_cons_self
        · exact (t1 p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · intro a' ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨_, List.mem_cons_self, hv⟩
        · obtain ⟨p, hp, h'⟩ := t2 a' ha; exact ⟨p, List.mem_cons_of_mem _ hp, h'⟩
      · intro d hd a' ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h1 d hd
        · exact t3 d (List.mem_cons_of_mem _ hd) a' ha
    rw [serves, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact key a (Or.inl rfl) h.1 h.2
    · exact key b (Or.inr rfl) h.1 h.2

theorem filter_mem_subs {α : Type} (p : α → Bool) : ∀ l : List α, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    rw [subs, List.mem_append]
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h]; exact Or.inr (List.mem_map_of_mem (filter_mem_subs p l))
    · rw [List.filter_cons_of_neg h]; exact Or.inl (filter_mem_subs p l)

theorem partner_eq : ∀ (M : List (ℕ × ℕ)) (u : ℕ), partner M u = u ∨ (u, partner M u) ∈ M ∨ (partner M u, u) ∈ M
  | [], u => Or.inl rfl
  | (i, j) :: l, u => by
    rw [partner]
    split_ifs with h1 h2
    · rw [beq_iff.1 h1]; exact Or.inr (Or.inl List.mem_cons_self)
    · rw [beq_iff.1 h2]; exact Or.inr (Or.inr List.mem_cons_self)
    · exact (partner_eq l u).imp id (Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))

/-- The table and the graph, for all pairs of labels. -/
theorem Fits.labels {t : ℕ} (ht : t ∈ graphs) (hW : Fintype.card W = 14) (h : Fits G 14 t) :
    ∃ g : ℕ → W, (∀ i < 14, ∀ j < 14, g i = g j → i = j) ∧ (∀ v, ∃ i < 14, g i = v) ∧
      ∀ a < 14, ∀ b < 14, (G.Adj (g a) (g b) ↔ bit (row t a) b = true) := by
  obtain ⟨g, inj, hg⟩ := h
  have val : ∀ i < 14, ((Fin.ofNat 14 i : Fin 14) : ℕ) = i := fun i hi => Nat.mod_eq_of_lt hi
  refine ⟨fun i => g (Fin.ofNat 14 i), fun i hi j hj e => ?_, fun v => ?_, fun a ha b hb => ?_⟩
  · have := congrArg Fin.val (inj e); rwa [val i hi, val j hj] at this
  · obtain ⟨i, rfl⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simp [hW]⟩).2 v
    exact ⟨i, i.2, congrArg g (Fin.ext (val i i.2))⟩
  · obtain ⟨s1, s2, -, -, -⟩ := graphs_ok t ht
    have key : ∀ a < 14, ∀ b < a, (G.Adj (g (Fin.ofNat 14 a)) (g (Fin.ofNat 14 b)) ↔ bit (row t a) b = true) := fun a ha b hb => by
      have := hg (Fin.ofNat 14 a) (Fin.ofNat 14 b) (by rw [Fin.lt_def, val a ha, val b (by omega)]; exact hb)
      rwa [val a ha, val b (by omega), ← bit_eq] at this
    rcases lt_trichotomy a b with h | rfl | h
    · rw [G.adj_comm, key b hb a h, s1 a ha b hb]
    · rw [s2 a ha]; exact iff_of_false (G.loopless.irrefl _) (by simp)
    · exact key a ha b h

/-- **From one of the three graphs to a pattern.** -/
theorem Outside.shows_of_table (D : Outside G mu H Col O) (hW : Fintype.card W = 14) {t : ℕ} (ht : t ∈ graphs) (hf : Fits G 14 t)
    {certs : List (ℕ × List ℕ)} (hc : okAll t certs = true) : ∃ P ∈ patterns, Shows H Col O P := by
  classical
  obtain ⟨g, inj, sur, ga⟩ := hf.labels ht hW
  choose lab lab1 lab2 using sur
  have lg : ∀ i < 14, lab (g i) = i := fun i hi => inj _ (lab1 _) _ hi (lab2 _)
  let nu : ℕ → ℕ := fun a => lab (mu (g a))
  have gnu : ∀ a, g (nu a) = mu (g a) := fun a => lab2 _
  have nu14 : ∀ a, nu a < 14 := fun a => lab1 _
  obtain ⟨m, hm, m1, m2, m3⟩ := mats_sound (t := t) (mu := nu) 14 (List.range 14) List.nodup_range (by simp) (fun a ha => by
      have ha := List.mem_range.1 ha
      refine ⟨List.mem_range.2 (nu14 _), fun e => (D.adj (g a)).ne ?_, ?_⟩
      · rw [← gnu, e]
      · show lab (mu (g (nu a))) = a
        rw [gnu, D.inv, lg a ha]) (fun a ha => by
      have ha := List.mem_range.1 ha
      rw [← ga a ha _ (nu14 _), gnu]; exact D.adj _)
  simp only [okAll, Bool.and_eq_true, beq_iff, List.all_eq_true] at hc
  obtain ⟨⟨hlen, hz⟩, h7⟩ := hc
  -- the seven positions
  let X : ℕ → W := fun i => g (pairAt m i).1
  have incases : ∀ M ∈ subs (equalable t m), (m, M) ∈ cases t := fun M hM =>
    List.mem_flatMap.2 ⟨m, hm, List.mem_map_of_mem hM⟩
  have l7 : m.length = 7 := h7 _ (incases _ (filter_mem_subs (fun _ => true) _))
  have pm : ∀ i < 7, pairAt m i ∈ m := fun i hi => by
    rw [pairAt, List.getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have p14 : ∀ i < 7, (pairAt m i).1 < 14 := fun i hi => List.mem_range.1 (m1 _ (pm i hi)).1
  have p2 : ∀ i < 7, (pairAt m i).2 = nu (pairAt m i).1 := fun i hi => (m1 _ (pm i hi)).2
  have p14' : ∀ i < 7, (pairAt m i).2 < 14 := fun i hi => by rw [p2 i hi]; exact nu14 _
  have X2 : ∀ i < 7, g (pairAt m i).2 = mu (X i) := fun i hi => by rw [p2 i hi, gnu]
  have Xall : ∀ v, ∃ i < 7, v = X i ∨ v = mu (X i) := fun v => by
    obtain ⟨p, hp, h'⟩ := m2 (lab v) (List.mem_range.2 (lab1 v))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have e : pairAt m i = m[i] := by rw [pairAt, List.getD, List.getElem?_eq_getElem hi]; rfl
    refine ⟨i, by omega, ?_⟩
    rw [← X2 i (by omega)]
    simp only [X, e]
    exact h'.imp (fun h => by rw [← h, lab2]) fun h => by rw [← h, lab2]
  have Xlt : ∀ i j, i < j → j < 7 → X j ≠ X i ∧ X j ≠ mu (X i) := fun i j hij hj => by
    have := List.pairwise_iff_getElem.1 m3 i j (by omega) (by omega) hij
    have e : ∀ k, (hk : k < m.length) → m[k] = pairAt m k := fun k hk => by
      rw [pairAt, List.getD, List.getElem?_eq_getElem hk]; rfl
    rw [e i, e j] at this
    refine ⟨fun h => this.1 (inj _ (p14 j hj) _ (p14 i (by omega)) h), fun h => this.2 ?_⟩
    rw [← X2 i (by omega)] at h
    exact inj _ (p14 j hj) _ (p14' i (by omega)) h
  have Xne : ∀ i < 7, ∀ j < 7, i ≠ j → X i ≠ X j ∧ X i ≠ mu (X j) := fun i hi j hj hij => by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨(Xlt i j h hj).1.symm, fun e => (Xlt i j h hj).2 (by rw [e, D.inv])⟩
    · exact Xlt j i h hi
  have HX : ∀ i v, v = X i ∨ v = mu (X i) → H v = H (X i) := fun i v h => by
    rcases h with rfl | rfl
    exacts [rfl, D.normal _]
  -- rays in different pairs
  have cross : ∀ i < 7, ∀ j < 7, i ≠ j → ∀ v w, (v = X i ∨ v = mu (X i)) → (w = X j ∨ w = mu (X j)) → w ≠ mu v ∧ v ≠ w := by
    intro i hi j hj hij v w hv hw
    obtain ⟨n1, n2⟩ := Xne i hi j hj hij
    have n3 : mu (X i) ≠ X j := fun e => n2 (by rw [← e, D.inv])
    have n4 : mu (X i) ≠ mu (X j) := fun e => n1 (by rw [← D.inv (X i), e, D.inv])
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact ⟨n3.symm, n1⟩
    · exact ⟨n4.symm, n2⟩
    · rw [D.inv]; exact ⟨n1.symm, n3⟩
    · rw [D.inv]; exact ⟨n2.symm, n4⟩
  have touch_ok : ∀ i < 7, ∀ j < 7, i ≠ j → touch t m i j = true → H (X i) ≠ H (X j) ∧ ¬O (H (X i)) (H (X j)) := by
    intro i hi j hj hij h
    have fin : ∀ v w, (v = X i ∨ v = mu (X i)) → (w = X j ∨ w = mu (X j)) → G.Adj v w → H (X i) ≠ H (X j) ∧ ¬O (H (X i)) (H (X j)) :=
      fun v w hv hw a => by rw [← HX i v hv, ← HX j w hw]; exact D.contact v w a (cross i hi j hj hij v w hv hw).1
    simp only [touch, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact fin _ _ (Or.inl rfl) (Or.inl rfl) ((ga _ (p14 i hi) _ (p14 j hj)).2 h)
    · exact fin _ _ (Or.inl rfl) (Or.inr (X2 j hj)) ((ga _ (p14 i hi) _ (p14' j hj)).2 h)
    · exact fin _ _ (Or.inr (X2 i hi)) (Or.inl rfl) ((ga _ (p14' i hi) _ (p14 j hj)).2 h)
    · exact fin _ _ (Or.inr (X2 i hi)) (Or.inr (X2 j hj)) ((ga _ (p14' i hi) _ (p14' j hj)).2 h)
  have near_ok : ∀ i < 7, ∀ j < 7, i ≠ j → near t m i j = true → H (X i) ≠ H (X j) := by
    intro i hi j hj hij h
    have fin : ∀ a < 14, ∀ b < 14, (g a = X i ∨ g a = mu (X i)) → (g b = X j ∨ g b = mu (X j)) → meet (row t a) (row t b) = true →
        H (X i) ≠ H (X j) := fun a ha b hb hv hw h => by
      obtain ⟨z, h1, h2⟩ := meet_eq h
      have hz : z < 14 := by
        by_contra hz
        rw [Nat.testBit_lt_two_pow (((graphs_ok t ht).2.2.2.2 a ha).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h1
        exact absurd h1 (by simp)
      rw [← bit_eq] at h1 h2
      rw [← HX i _ hv, ← HX j _ hw]
      obtain ⟨c1, c2⟩ := cross i hi j hj hij _ _ hv hw
      exact D.shared _ _ (g z) c2 c1 ((ga a ha z hz).2 h1) ((ga b hb z hz).2 h2)
    simp only [near, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact fin _ (p14 i hi) _ (p14 j hj) (Or.inl rfl) (Or.inl rfl) h
    · exact fin _ (p14 i hi) _ (p14' j hj) (Or.inl rfl) (Or.inr (X2 j hj)) h
    · exact fin _ (p14' i hi) _ (p14 j hj) (Or.inr (X2 i hi)) (Or.inl rfl) h
    · exact fin _ (p14' i hi) _ (p14' j hj) (Or.inr (X2 i hi)) (Or.inr (X2 j hj)) h
  have serves_ok : ∀ l, servesBut t m l = true → ∀ c, Col c → (∀ j ∈ l, H (X j) ∈ c) → False := by
    intro l h c hc hl
    obtain ⟨T, t1, t2, -, t4⟩ := serves_sound _ _ h
    have T14 : ∀ a ∈ T, a < 14 := fun a ha => by
      obtain ⟨p, hp, h'⟩ := t2 a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      have hi := List.mem_range.1 (List.mem_filter.1 hi).1
      rcases h' with rfl | rfl
      exacts [p14 i hi, p14' i hi]
    obtain ⟨v, v1, v2, v3⟩ := D.sel c hc {v | ∃ a ∈ T, g a = v} (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [ga a (T14 a ha) b (T14 b hb)]
      have : Std.Symm fun a b => a < 14 → b < 14 → bit (row t a) b = false := ⟨fun a b h hb ha => by
        rw [(graphs_ok t ht).1 b hb a ha]; exact h ha hb⟩
      rw [Bool.not_eq_true]
      exact List.Pairwise.forall_of_forall (R := fun a b => a < 14 → b < 14 → bit (row t a) b = false)
        (fun a _ ha _ => (graphs_ok t ht).2.1 a ha) (t4.imp fun h _ _ => h) ha hb (T14 a ha) (T14 b hb))
    obtain ⟨i, hi, hv⟩ := Xall v
    have il : i ∉ l := fun h' => v1 (by rw [HX i v hv]; exact hl i h')
    have := t1 (pairAt m i) (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hi, by
      simp only [List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff]
      rintro j hj rfl; exact il hj⟩))
    have e2 := X2 i hi
    rcases this with h' | h' <;> rcases hv with rfl | rfl
    · exact v2 ⟨_, h', rfl⟩
    · exact v3 ⟨_, h', by rw [D.inv]⟩
    · exact v3 ⟨_, h', e2⟩
    · exact v2 ⟨_, h', e2⟩
  -- the pairs of positions with equal normals
  let q : ℕ × ℕ → Bool := fun p => decide (H (X p.1) = H (X p.2))
  let M := (equalable t m).filter q
  have hMs : M ∈ subs (equalable t m) := filter_mem_subs q _
  have M1 : ∀ i j, (i, j) ∈ M → i < 7 ∧ j < 7 ∧ i ≠ j ∧ H (X i) = H (X j) := fun i j h => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    have h1 := (List.mem_filter.1 h1).1
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq, blt_iff] at h1
    obtain ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩ := h1
    exact ⟨ha, hb, hab.ne, of_decide_eq_true h2⟩
  have M2 : ∀ i j, i < j → j < 7 → H (X i) = H (X j) → (i, j) ∈ M := fun i j hij hj e => by
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, ?_⟩, decide_eq_true e⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq, blt_iff]
      exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
      obtain ⟨c, hc, h1⟩ := D.one (X i)
      refine ⟨⟨fun h => serves_ok _ h c hc ?_, fun h => (touch_ok i (by omega) j hj hij.ne h).1 e⟩, fun h => near_ok i (by omega) j hj hij.ne h e⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      exacts [h1, e ▸ h1]
  have M3 : ∀ u < 7, partner M u < 7 ∧ H (X (partner M u)) = H (X u) := fun u hu => by
    rcases partner_eq M u with h | h | h
    · rw [h]; exact ⟨hu, rfl⟩
    · obtain ⟨h1, h2, -, h3⟩ := M1 _ _ h; exact ⟨h2, h3.symm⟩
    · obtain ⟨h1, h2, -, h3⟩ := M1 _ _ h; exact ⟨h1, h3⟩
  -- the certificate of this case
  obtain ⟨k, s, hk⟩ : ∃ k s, okCase t (m, M) k s = true := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (incases M hMs)
    have hi' : i < certs.length := by omega
    have : ((cases t).zip certs)[i]'(by rw [List.length_zip]; omega) ∈ (cases t).zip certs := List.getElem_mem _
    have := hz _ this
    rw [List.getElem_zip, e] at this
    exact ⟨_, _, this⟩
  simp only [okCase, Bool.and_eq_true, blt_iff, all_eq, Bool.or_eq_true, beq_iff, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, not_and] at hk
  obtain ⟨hkl, hk⟩ := hk
  have hP : patterns.getD k ⟨0, [], []⟩ ∈ patterns := by simp [List.getD, List.getElem?_eq_getElem hkl]
  set P := patterns.getD k ⟨0, [], []⟩
  have get : ∀ a b : Fin P.n, a ≠ b → _ := fun a b hab => (hk a a.2 b b.2).resolve_left fun e => hab (Fin.ext e)
  refine ⟨P, hP, fun a => X (s.getD a 0), fun a b e => ?_, fun a b hab hcon => ?_, fun a b hab ⟨c, hc, c1, c2⟩ => ?_⟩
  · by_contra hab
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, -⟩, -⟩ := get a b hab
    rcases Nat.lt_or_gt_of_ne g3 with h | h
    · exact (g4 _ (M2 _ _ h g2 e)).1 rfl rfl
    · exact (g4 _ (M2 _ _ h g1 e.symm)).2 rfl rfl
  · obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, -⟩ := get a b hab
    obtain ⟨k1, k2⟩ := M3 _ g1
    obtain ⟨k3, k4⟩ := M3 _ g2
    have ne : H (X (s.getD a 0)) ≠ H (X (s.getD b 0)) := fun e => by
      rcases Nat.lt_or_gt_of_ne g3 with h | h
      · exact (g4 _ (M2 _ _ h g2 e)).1 rfl rfl
      · exact (g4 _ (M2 _ _ h g1 e.symm)).2 rfl rfl
    have fin : ∀ u < 7, ∀ v < 7, H (X u) = H (X (s.getD a 0)) → H (X v) = H (X (s.getD b 0)) → touch t m u v = true →
        ¬O (H (X (s.getD a 0))) (H (X (s.getD b 0))) := fun u hu v hv e1 e2 h => by
      rw [← e1, ← e2]
      exact (touch_ok u hu v hv (by rintro rfl; exact ne (e1.symm.trans e2)) h).2
    rcases g5 with (((h | h) | h) | h) | h
    · exact absurd (by rw [bit_eq]; exact hcon) h
    · exact fin _ g1 _ g2 rfl rfl h
    · exact fin _ k1 _ g2 k2 rfl h
    · exact fin _ g1 _ k3 rfl k4 h
    · exact fin _ k1 _ k3 k2 k4 h
  · obtain ⟨⟨⟨⟨⟨g1, g2⟩, -⟩, -⟩, -⟩, g6⟩ := get a b hab
    rcases g6 with h | h
    · rw [bit_eq] at h; exact h
    · refine (serves_ok _ h c hc ?_).elim
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      exacts [c1, by rw [(M3 _ g1).2]; exact c1, c2, by rw [(M3 _ g2).2]; exact c2]

/-- **Section 2.**  Seven pairs: the normals contain terminals with one of the fifteen patterns. -/
theorem Outside.shows (D : Outside G mu H Col O) (hW : Fintype.card W = 14) : ∃ P ∈ patterns, Shows H Col O P := by
  obtain ⟨t, ht, hf⟩ := three_graphs hW D.square D.tri (D.indep (s := 6) hW)
  have ht' := ht
  simp only [graphs, List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with e | e | e
  · exact D.shows_of_table hW ht hf (certs := certs0) (e ▸ ok0)
  · exact D.shows_of_table hW ht hf (certs := certs1) (e ▸ ok1)
  · exact D.shows_of_table hW ht hf (certs := certs2) (e ▸ ok2)

end SevenPairs
