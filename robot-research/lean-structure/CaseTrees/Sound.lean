import CaseTrees.Steps

/-! # An accepted certificate is a proof -/

namespace CaseTrees

attribute [local irreducible] ones full tops meet tb part

theorem each_good {α : Type} {t : α → ℕ → Option ℕ} : ∀ {l : List α} {n n' : ℕ}, each t l n = some n' → ∀ a ∈ l, ∃ m m', t a m = some m'
  | [], _, _, _, _, ha => by simp at ha
  | b :: l, n, n', h, a, ha => by
    simp only [each] at h
    split at h
    · cases h
    · rename_i m q
      rw [fo_eq] at h
      rcases List.mem_cons.1 ha with rfl | ha; exacts [⟨n, m, q⟩, each_good h a ha]

theorem pairs_good {R : ℕ → ℕ → Prop} (s : ∀ a b, R a b → R b a) : ∀ {l : List ℕ}, (∀ p ∈ pairs l, R p.1 p.2) → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, n => by
    simp only [pairs, List.mem_append, List.mem_map] at h
    have h1 : ∀ y ∈ l, R x y := fun y hy => h (x, y) (Or.inl ⟨y, hy, rfl⟩)
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    exacts [(n rfl).elim, h1 b hb', s _ _ (h1 a ha'), pairs_good s (fun p hp => h p (Or.inr hp)) a ha' b hb' n]
theorem triples_good {R : ℕ → ℕ → ℕ → Prop} (s : ∀ a b c, R a b c → R b a c) (t : ∀ a b c, R a b c → R a c b) : ∀ {l : List ℕ}, (∀ p ∈ triples l, R p.1 p.2.1 p.2.2) →
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a ≠ b → a ≠ c → b ≠ c → R a b c
  | [], _, _, ha, _, _, _, _, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, c, hc, n1, n2, n3 => by
    simp only [triples, List.mem_append, List.mem_map] at h
    have h1 : ∀ y ∈ l, ∀ z ∈ l, y ≠ z → R x y z := pairs_good (t x) fun p hp => h (x, p) (Or.inl ⟨p, hp, rfl⟩)
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact h1 b ((List.mem_cons.1 hb).resolve_left n1.symm) c ((List.mem_cons.1 hc).resolve_left n2.symm) n3
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact s _ _ _ (h1 a ha' c ((List.mem_cons.1 hc).resolve_left n3.symm) n2)
      · rcases List.mem_cons.1 hc with rfl | hc'
        · exact t _ _ _ (s _ _ _ (h1 a ha' b hb' n1))
        · exact triples_good s t (fun p hp => h p (Or.inr hp)) a ha' b hb' c hc' n1 n2 n3

section
variable {P : Pat} {W : Type} [Fintype W] {C : Conf P W} {S T U : State} {g g' g'' : ℕ → W}

/-- `T` with `g'` has the rays of `S` with `g`, and otherwise only rays in `us`. -/
structure Ext (S : State) (g : ℕ → W) (T : State) (g' : ℕ → W) (us : Set W) : Prop where
  le : S.o.length ≤ T.o.length
  old : ∀ i < S.o.length, g' i = g i
  new : ∀ i < T.o.length, i < S.o.length ∨ g' i ∈ us

omit [Fintype W] in
theorem Ext.at {us : Set W} (h : Ext S g T g' us) {k y : ℕ} {v : W} (kl : k ≤ S.o.length) (a : At k S.o.length g y v) (hv : v ∉ us) : At k T.o.length g' y v := by
  rcases a with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, by rw [h.old y (a.trans_le kl), b]⟩
  · refine Or.inr ⟨a, fun i hi e => ?_⟩
    rcases h.new i hi with q | q
    · exact b i q (by rw [← h.old i q, e])
    · rw [e] at q; exact hv q
omit [Fintype W] in
theorem Ext.trans {us vs : Set W} (h : Ext S g T g' us) (h' : Ext T g' U g'' vs) : Ext S g U g'' (us ∪ vs) :=
  ⟨h.le.trans h'.le, fun i hi => (h'.old i (hi.trans_le h.le)).trans (h.old i hi), fun i hi => by
    rcases h'.new i hi with q | q
    · rcases h.new i q with r | r
      · exact Or.inl r
      · right; left; rw [h'.old i q]; exact r
    · exact Or.inr (Or.inr q)⟩
omit [Fintype W] in
theorem Ext.of_length {us : Set W} (h : Ext S g T g' us) (e : U.o.length = T.o.length) : Ext S g U g' us := ⟨e ▸ h.le, h.old, e ▸ h.new⟩

theorem place_ext (h : Fits C S g) {k x m : ℕ} {u : W} (kl : k ≤ S.o.length) (hu : At k S.o.length g x u) (hm : m TB C.kind u = true) :
    ∃ T a g', place k S x m = some (T, a) ∧ Fits C T g' ∧ a < T.o.length ∧ g' a = u ∧ Ext S g T g' {u} := by
  obtain ⟨T, a, g', h1, h2, h3, h4, h5, h6, h7⟩ := place_good h kl hu hm
  exact ⟨T, a, g', h1, h2, h3, h4, h5, h6, h7⟩

theorem edge2_good (h : Fits C S g) (c8 : Fintype.card W ≤ 8) {k x y m : ℕ} {u v : W} (kl : k ≤ S.o.length) (hu : At k S.o.length g x u) (hv : At k S.o.length g y v)
    (mu : m TB C.kind u = true) (mv : m TB C.kind v = true) (H : C.H u v) :
    ∃ T a b g', edge2 k S m x y = some (T, a, b) ∧ Fits C T g' ∧ a < T.o.length ∧ b < T.o.length ∧ g' a = u ∧ g' b = v ∧ Ext S g T g' ({u} ∪ {v}) := by
  have uv : v ≠ u := fun e => C.irr (e ▸ H)
  obtain ⟨T1, a, g1, h1, h2, h3, h4, h5⟩ := place_ext h kl hu mu
  obtain ⟨T2, b, g2, k1, k2, k3, k4, k5⟩ := place_ext h2 (kl.trans h5.le) (h5.at kl hv uv) mv
  have ga : g2 a = u := (k5.old a h3).trans h4
  obtain ⟨T3, l1, l2, l3⟩ := adj_good k2 c8 (h3.trans_le k5.le) k3 (by rw [ga, k4]; exact H)
  exact ⟨T3, a, b, g2, by simp only [edge2, h1, k1, l1, Option.map_some], l2, by rw [l3]; exact h3.trans_le k5.le, by rw [l3]; exact k3, ga, k4, (h5.trans k5).of_length l3⟩

section
variable {N r : ℕ} {L : Bin} (c8 : Fintype.card W ≤ 8) (cN : Fintype.card W ≤ N) (E : ∀ q < r, Closed P N (decode P.w L q)) (no : ¬C.Ex)
include c8 cN E no

theorem kid_no (h : Fits C S g) (n n' : ℕ) : kid P L r fuel S n ≠ some n' := fun q => no (kid_good c8 cN E _ S n n' q h)
theorem kid'_no {X : Option State} (e : X = some S) (h : Fits C S g) (n n' : ℕ) : kid' P L r X n ≠ some n' := by subst e; exact kid_no c8 cN E no h n n'

theorem stage1_good {c : ℕ} : ∀ (l : List ℕ) (S : State) (n : ℕ) (X : State × ℕ), stage1 P L r c l S n = some X → Fits C S g → (∀ i ∈ l, i < S.o.length) →
    Fits C X.1 g ∧ X.1.o.length = S.o.length ∧ ∀ i ∈ l, (P.free c) TB C.kind (g i) = true
  | [], S, n, X, h, F, _ => by simp only [stage1, Option.some.injEq] at h; subst h; exact ⟨F, rfl, by simp⟩
  | i :: l, S, n, X, h, F, hl => by
    have hi := hl i (by simp)
    simp only [stage1] at h
    split at h
    · cases h
    · rename_i n' q
      have fr : (P.free c) TB C.kind (g i) = true := by
        by_contra z
        obtain ⟨T, a1, a2, -⟩ := restrict_good F hi (m := minus (S.o.getD i 0) (P.free c)) (by rw [tb_minus, F.o i hi, Bool.eq_false_iff.2 z]; rfl)
        exact kid'_no c8 cN E no a1 a2 _ _ q
      obtain ⟨T, a1, a2, a3⟩ := restrict_good F hi fr
      simp only [fo_eq, a1] at h
      obtain ⟨b1, b2, b3⟩ := stage1_good l T n' X h a2 fun j hj => by rw [a3]; exact hl j (by simp [hj])
      refine ⟨b1, b2.trans a3, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj; exacts [fr, b3 j hj]

theorem stage2_good : ∀ (l : List (ℕ × ℕ)) (S : State) (n : ℕ) (X : State × ℕ), stage2 P L r l S n = some X → Fits C S g → (∀ p ∈ l, p.1 < S.o.length ∧ p.2 < S.o.length) →
    Fits C X.1 g ∧ X.1.o.length = S.o.length ∧ ∀ p ∈ l, ¬C.H (g p.1) (g p.2)
  | [], S, n, X, h, F, _ => by simp only [stage2, Option.some.injEq] at h; subst h; exact ⟨F, rfl, by simp⟩
  | (i, j) :: l, S, n, X, h, F, hl => by
    have hi := hl (i, j) (by simp)
    simp only [stage2] at h
    split at h
    · cases h
    · rename_i n' q
      have fr : ¬C.H (g i) (g j) := by
        intro z
        obtain ⟨T, a1, a2, -⟩ := adj_good F c8 hi.1 hi.2 z
        exact kid'_no c8 cN E no a1 a2 _ _ q
      obtain ⟨T, a1, a2, a3⟩ := nadj_good F c8 hi.1 hi.2 fr
      simp only [fo_eq, a1] at h
      obtain ⟨b1, b2, b3⟩ := stage2_good l T n' X h a2 fun p hp => by rw [a3]; exact hl p (by simp [hp])
      refine ⟨b1, b2.trans a3, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp; exacts [fr, b3 p hp]

theorem reasonC_good (h : Fits C S g) {I : List ℕ} (hI : ∀ i ∈ I, i < S.o.length) {m b x n n' : ℕ} (q : reasonC P L r S.o.length I S m b x n = some n') {u : W} (hu : At S.o.length S.o.length g x u)
    (mu : m TB C.kind u = true) : ¬(b TB C.kind u = true) ∧ ∀ i ∈ I, ¬C.H (g i) u := by
  simp only [reasonC] at q
  split at q
  · cases q
  · rename_i n1 q1
    refine ⟨fun bu => ?_, fun i hi H => ?_⟩
    · obtain ⟨T, a, g', h1, h2, -⟩ := place_ext h le_rfl hu bu
      exact kid'_no c8 cN E no (by rw [h1]; rfl) h2 _ _ q1
    · obtain ⟨T, a, g', h1, h2, h3, h4, h5⟩ := place_ext h le_rfl hu mu
      simp only [h1, fo_eq] at q
      obtain ⟨m1, m2, q2⟩ := each_good q i hi
      obtain ⟨T', k1, k2, -⟩ := adj_good h2 c8 h3 ((hI i hi).trans_le h5.le) (by rw [h4, h5.old i (hI i hi)]; exact C.sym H)
      exact kid'_no c8 cN E no k1 k2 _ _ q2

theorem reasonF_good (h : Fits C S g) {m n n' : ℕ} {p : ℕ × ℕ} (q : reasonF P L r S.o.length S m p n = some n') {u v : W} (hu : At S.o.length S.o.length g p.1 u) (hv : At S.o.length S.o.length g p.2 v)
    (mu : m TB C.kind u = true) (mv : m TB C.kind v = true) : ¬C.H u v := fun H => by
  obtain ⟨T, a, b, g', h1, h2, -⟩ := edge2_good h c8 le_rfl hu hv mu mv H
  exact kid'_no c8 cN E no (by rw [h1]; rfl) h2 _ _ q

theorem reasonB_good (h : Fits C S g) {m A n n' : ℕ} {p : ℕ × ℕ} (q : reasonB P L r S.o.length S m A p n = some n') {u v : W} (hu : At S.o.length S.o.length g p.1 u) (hv : At S.o.length S.o.length g p.2 v)
    (mu : m TB C.kind u = true) (mv : m TB C.kind v = true) {a : ℕ} (h1 : (P.su (C.kind u)) TB a = true) (h2 : (P.su (C.kind v)) TB a = true) (hA : A TB a = true) : ¬C.H u v := fun H => by
  obtain ⟨T, x, y, g', k1, k2, k3, k4, rfl, rfl, k7⟩ := edge2_good h c8 le_rfl hu hv mu mv H
  obtain ⟨M, l1, l2⟩ := addM_good (C := C) k3 k4 H hA h1 h2 T.M k2.M
  simp only [reasonB, k1, l1] at q
  exact kid_no c8 cN E no (S := { T with M := M }) ⟨k2.inj, k2.o, k2.e1, k2.e0, l2⟩ _ _ q

theorem reasonA_good (h : Fits C S g) {m n n' : ℕ} {p : ℕ × ℕ × ℕ} (q : reasonA P L r S.o.length S m p n = some n') {u v w : W} (hu : At S.o.length S.o.length g p.1 u) (hv : At S.o.length S.o.length g p.2.1 v)
    (hw : At S.o.length S.o.length g p.2.2 w) (mu : m TB C.kind u = true) (mv : m TB C.kind v = true) (mw : m TB C.kind w = true) (H1 : C.H u v) (H2 : C.H u w) (H3 : C.H v w) : False := by
  obtain ⟨T, x, y, g', k1, k2, k3, k4, k5, k6, k7⟩ := edge2_good h c8 le_rfl hu hv mu mv H1
  have nw : w ∉ ({u} ∪ {v} : Set W) := by rintro (e | e) <;> cases e; exacts [C.irr H2, C.irr H3]
  obtain ⟨T2, z, g2, l1, l2, l3, l4, l5⟩ := place_ext k2 k7.le (k7.at le_rfl hw nw) mw
  have gx : g2 x = u := (l5.old x k3).trans k5
  have gy : g2 y = v := (l5.old y k4).trans k6
  obtain ⟨T3, n1, n2, n3⟩ := adj_good l2 c8 (k3.trans_le l5.le) l3 (by rw [gx, l4]; exact H2)
  obtain ⟨T4, o1, o2, -⟩ := adj_good n2 c8 (i := y) (j := z) (by rw [n3]; exact k4.trans_le l5.le) (by rw [n3]; exact l3) (by rw [gy, l4]; exact H3)
  simp only [reasonA, k1, l1, n1] at q
  exact kid'_no c8 cN E no o1 o2 _ _ q
end

/-! ### All rays are considered -/

section
variable {N k : ℕ} (cN : Fintype.card W ≤ N) (inj : ∀ i j, i < k → j < k → g i = g j → i = j) {O : List ℕ} (hO : ∀ i ∈ O, i < k)
include cN inj hO

/-- `u` is a new ray or one with number in `O`. -/
def Out (k : ℕ) (g : ℕ → W) (O : List ℕ) (u : W) : Prop := (∃ i ∈ O, g i = u) ∨ ∀ i < k, g i ≠ u

theorem count {s : Finset W} (hs : ∀ u ∈ s, ∀ i < k, g i ≠ u) : k + s.card ≤ N := by
  classical
  refine le_trans ?_ cN
  have e : ((Finset.range k).image g).card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]; intro i hi j hj q; exact inj i j (by simpa using hi) (by simpa using hj) q
  have d : Disjoint ((Finset.range k).image g) s := Finset.disjoint_left.2 fun u hu h => by
    obtain ⟨i, hi, q⟩ := Finset.mem_image.1 hu; exact hs u h i (by simpa using hi) q
  calc k + s.card = _ := by rw [Finset.card_union_of_disjoint d, e]
    _ ≤ _ := Finset.card_le_univ _

theorem one_all {Q : W → Prop} (h : ∀ x ∈ O ++ new1 N k, ∀ u, At k k g x u → Q u) {u : W} (hu : Out k g O u) : Q u := by
  rcases hu with ⟨i, hi, e⟩ | hu
  · exact h i (by simp [hi]) u (Or.inl ⟨hO i hi, e⟩)
  · refine h k ?_ u (Or.inr ⟨rfl, hu⟩)
    have := count cN inj hO (s := {u}) (by simpa using hu)
    rw [Finset.card_singleton] at this
    simp [new1, blt_iff.2 (show k < N by omega)]

theorem two_all {Q : W → W → Prop} (s : ∀ u v, Q u v → Q v u) (h : ∀ p ∈ two N k O, ∀ u v, u ≠ v → At k k g p.1 u → At k k g p.2 v → Q u v) {u v : W} (hu : Out k g O u) (hv : Out k g O v) (n : u ≠ v) : Q u v := by
  simp only [two, List.mem_append] at h
  let R : ℕ → ℕ → Prop := fun x y => ∀ u v, u ≠ v → At k k g x u → At k k g y v → Q u v
  have Rs : ∀ a b, R a b → R b a := fun a b r u v n hu hv => s _ _ (r v u n.symm hv hu)
  have oo := pairs_good (R := R) Rs (l := O) fun p hp => h p (Or.inl (Or.inl hp))
  have on : k < N → ∀ x ∈ O, R x k := fun q x hx => h (x, k) (Or.inl (Or.inr (by rw [blt_iff.2 q]; exact List.mem_map.2 ⟨x, hx, rfl⟩)))
  have nn : k + 1 < N → R k k := fun q => h (k, k) (Or.inr (by rw [add_eq, blt_iff.2 q]; simp))
  classical
  rcases hu with ⟨i, hi, rfl⟩ | hu <;> rcases hv with ⟨j, hj, rfl⟩ | hv
  · exact oo i hi j hj (fun e => n (e ▸ rfl)) _ _ n (Or.inl ⟨hO i hi, rfl⟩) (Or.inl ⟨hO j hj, rfl⟩)
  · have := count cN inj hO (s := {v}) (by simpa using hv)
    rw [Finset.card_singleton] at this
    exact on (by omega) i hi _ _ n (Or.inl ⟨hO i hi, rfl⟩) (Or.inr ⟨rfl, hv⟩)
  · have := count cN inj hO (s := {u}) (by simpa using hu)
    rw [Finset.card_singleton] at this
    exact Rs _ _ (on (by omega) j hj) _ _ n (Or.inr ⟨rfl, hu⟩) (Or.inl ⟨hO j hj, rfl⟩)
  · have := count cN inj hO (s := {u, v}) (by rintro x hx; rcases Finset.mem_insert.1 hx with rfl | hx; exacts [hu, by rw [Finset.mem_singleton.1 hx]; exact hv])
    rw [Finset.card_pair n] at this
    exact nn (by omega) _ _ n (Or.inr ⟨rfl, hu⟩) (Or.inr ⟨rfl, hv⟩)

theorem three_all {Q : W → W → W → Prop} (s : ∀ u v w, Q u v w → Q v u w) (t : ∀ u v w, Q u v w → Q u w v)
    (h : ∀ p ∈ three N k O, ∀ u v w, u ≠ v → u ≠ w → v ≠ w → At k k g p.1 u → At k k g p.2.1 v → At k k g p.2.2 w → Q u v w) {u v w : W} (hu : Out k g O u) (hv : Out k g O v) (hw : Out k g O w)
    (n1 : u ≠ v) (n2 : u ≠ w) (n3 : v ≠ w) : Q u v w := by
  simp only [three, List.mem_append] at h
  let R : ℕ → ℕ → ℕ → Prop := fun x y z => ∀ u v w, u ≠ v → u ≠ w → v ≠ w → At k k g x u → At k k g y v → At k k g z w → Q u v w
  have Rs : ∀ a b c, R a b c → R b a c := fun a b c r u v w n1 n2 n3 hu hv hw => s _ _ _ (r v u w n1.symm n3 n2 hv hu hw)
  have Rt : ∀ a b c, R a b c → R a c b := fun a b c r u v w n1 n2 n3 hu hv hw => t _ _ _ (r u w v n2 n1 n3.symm hu hw hv)
  have ooo := triples_good (R := R) Rs Rt (l := O) fun p hp => h p (Or.inl (Or.inl (Or.inl hp)))
  have oon : k < N → ∀ x ∈ O, ∀ y ∈ O, x ≠ y → R x y k := fun q => pairs_good (R := fun x y => R x y k) (fun a b => Rs a b k) fun p hp => h (p.1, p.2, k) (Or.inl (Or.inl (Or.inr (by rw [blt_iff.2 q]; exact List.mem_map.2 ⟨p, hp, rfl⟩))))
  have onn : k + 1 < N → ∀ x ∈ O, R x k k := fun q x hx => h (x, k, k) (Or.inl (Or.inr (by rw [add_eq, blt_iff.2 q]; exact List.mem_map.2 ⟨x, hx, rfl⟩)))
  have nnn : k + 2 < N → R k k k := fun q => h (k, k, k) (Or.inr (by rw [add_eq, blt_iff.2 q]; simp))
  classical
  have c1 : ∀ {u}, (∀ i < k, g i ≠ u) → k < N := fun {u} hu => by
    have := count cN inj hO (s := {u}) (by simpa using hu); rw [Finset.card_singleton] at this; omega
  have c2 : ∀ {u v}, u ≠ v → (∀ i < k, g i ≠ u) → (∀ i < k, g i ≠ v) → k + 1 < N := fun {u v} n hu hv => by
    have := count cN inj hO (s := {u, v}) (by rintro x hx; rcases Finset.mem_insert.1 hx with rfl | hx; exacts [hu, by rw [Finset.mem_singleton.1 hx]; exact hv])
    rw [Finset.card_pair n] at this; omega
  have A1 : ∀ {i}, i ∈ O → At k k g i (g i) := fun hi => Or.inl ⟨hO _ hi, rfl⟩
  have A2 : ∀ {u}, (∀ i < k, g i ≠ u) → At k k g k u := fun hu => Or.inr ⟨rfl, hu⟩
  have ne : ∀ {i j}, g i ≠ g j → i ≠ j := fun n e => n (e ▸ rfl)
  rcases hu with ⟨i, hi, rfl⟩ | hu <;> rcases hv with ⟨j, hj, rfl⟩ | hv <;> rcases hw with ⟨l, hl, rfl⟩ | hw
  · exact ooo i hi j hj l hl (ne n1) (ne n2) (ne n3) _ _ _ n1 n2 n3 (A1 hi) (A1 hj) (A1 hl)
  · exact oon (c1 hw) i hi j hj (ne n1) _ _ _ n1 n2 n3 (A1 hi) (A1 hj) (A2 hw)
  · exact Rt _ _ _ (oon (c1 hv) i hi l hl (ne n2)) _ _ _ n1 n2 n3 (A1 hi) (A2 hv) (A1 hl)
  · exact onn (c2 n3 hv hw) i hi _ _ _ n1 n2 n3 (A1 hi) (A2 hv) (A2 hw)
  · exact Rs _ _ _ (Rt _ _ _ (oon (c1 hu) j hj l hl (ne n3))) _ _ _ n1 n2 n3 (A2 hu) (A1 hj) (A1 hl)
  · exact Rs _ _ _ (onn (c2 n2 hu hw) j hj) _ _ _ n1 n2 n3 (A2 hu) (A1 hj) (A2 hw)
  · exact Rt _ _ _ (Rs _ _ _ (onn (c2 n1 hu hv) l hl)) _ _ _ n1 n2 n3 (A2 hu) (A2 hv) (A1 hl)
  · have := count cN inj hO (s := {u, v, w}) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exacts [hu, hv, hw])
    rw [Finset.card_eq_three.2 ⟨u, v, w, n1, n2, n3, rfl⟩] at this
    exact nnn (by omega) _ _ _ n1 n2 n3 (A2 hu) (A2 hv) (A2 hw)
end

theorem inside_good {k E : ℕ} (h : inside k E = true) {i j : ℕ} (hj : j < 8) (t : E TB (8 * i + j) = true) : i < k ∧ j < k := by
  simp only [inside, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [beq_iff.1 h, tb_zero] at t; cases t
  · have l : 8 * i + j < 64 := by
      by_contra n
      have q : (Nat.shiftRight E 64) TB (8 * i + j - 64) = true := by
        rw [tb_eq] at t ⊢; show (E >>> 64).testBit _ = true
        rw [Nat.testBit_shiftRight, show 64 + (8 * i + j - 64) = 8 * i + j by omega]; exact t
      rw [beq_iff.1 h1, tb_zero] at q; cases q
    have := List.all_eq_true.1 h2 (8 * i + j) (List.mem_range.2 l)
    rw [t] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, blt_iff] at this
    have a : Nat.div (8 * i + j) 8 = (8 * i + j) / 8 := rfl
    have b : Nat.mod (8 * i + j) 8 = (8 * i + j) % 8 := rfl
    rw [a, b] at this; omega

theorem fits_of_weak {S : State} (h : Weak C S g) (h1 : inside S.o.length S.e1 = true) (h2 : inside S.o.length S.e0 = true) (h3 : (allM S.M fun m => Nat.blt m.1 S.o.length && Nat.blt m.2.1 S.o.length) = true) : Fits C S g :=
  ⟨h.inj, h.o, fun i j hj t => ⟨(inside_good h1 hj t).1, (inside_good h1 hj t).2, h.e1 i j (inside_good h1 hj t).1 (inside_good h1 hj t).2 t⟩,
    fun i j hj t => ⟨(inside_good h2 hj t).1, (inside_good h2 hj t).2, h.e0 i j (inside_good h2 hj t).1 (inside_good h2 hj t).2 t⟩,
    fun m hm => by have := allM_iff h3 m hm; simp only [Bool.and_eq_true, blt_iff] at this; exact ⟨this.1, this.2, h.M m hm⟩⟩

end

/-- **An accepted certificate closes its state**, if the earlier states are closed. -/
theorem check_good {P : Pat} {N r n : ℕ} {L : Bin} (N8 : N ≤ 8) (h : check P N L r n = true) (E : ∀ q < r, Closed P N (decode P.w L q)) : Closed P N (decode P.w L r) := by
  intro W _ C g cN we
  by_contra no
  have c8 := cN.trans N8
  unfold check at h
  generalize decode P.w L r = S at h we
  simp only [fo_eq] at h
  generalize n %. 256 = c at h
  generalize n >>. 8 %. 256 = I at h
  generalize eJ : (List.range S.o.length).filter (fun i => I TB i) = J at h
  generalize eO : (List.range S.o.length).filter (fun i => !I TB i) = O at h
  have hJ : ∀ i, i ∈ J ↔ i < S.o.length ∧ I TB i = true := fun i => by rw [← eJ]; simp
  have hO : ∀ i, i ∈ O ↔ i < S.o.length ∧ I TB i = false := fun i => by rw [← eO]; simp
  simp only [Bool.and_eq_true, blt_iff] at h
  obtain ⟨⟨⟨⟨hc, i1⟩, i0⟩, iM⟩, h⟩ := h
  have F := fits_of_weak we i1 i0 iM
  split at h
  · cases h
  rename_i S1 n1 s1
  obtain ⟨F1, l1, fr⟩ := stage1_good c8 cN E no _ _ _ _ s1 F fun i hi => ((hJ i).1 hi).1
  simp only at F1 l1 h
  split at h
  · cases h
  rename_i S2 n2 s2
  have pJ : ∀ p ∈ pairs J, p.1 ∈ J ∧ p.2 ∈ J := by
    have : ∀ (l : List ℕ), ∀ p ∈ pairs l, p.1 ∈ l ∧ p.2 ∈ l := by
      intro l
      induction l with
      | nil => simp [pairs]
      | cons a l ih =>
        intro p hp
        rcases List.mem_append.1 hp with q | q
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 q; simp [hb]
        · have := ih p q; simp [this.1, this.2]
    exact this J
  obtain ⟨F2, l2, ns⟩ := stage2_good c8 cN E no _ _ _ _ s2 F1 fun p hp => by rw [l1]; exact ⟨((hJ _).1 (pJ p hp).1).1, ((hJ _).1 (pJ p hp).2).1⟩
  simp only at F2 l2 h
  have l0 : S.o.length = S2.o.length := (l2.trans l1).symm
  rw [l0] at h hJ hO
  have ns' : ∀ i ∈ J, ∀ j ∈ J, ¬C.H (g i) (g j) := fun i hi j hj H =>
    pairs_good (R := fun i j => ¬C.H (g i) (g j)) (fun a b r q => r (C.sym q)) ns i hi j hj (fun e => C.irr (e ▸ H)) H
  have hO' : ∀ i ∈ O, i < S2.o.length := fun i hi => ((hO i).1 hi).1
  have hJ' : ∀ i ∈ J, i < S2.o.length := fun i hi => ((hJ i).1 hi).1
  have out : ∀ u, (¬∃ i ∈ J, g i = u) → Out S2.o.length g O u := fun u hu => by
    by_cases z : ∃ i < S2.o.length, g i = u
    · obtain ⟨i, hi, e⟩ := z
      refine Or.inl ⟨i, (hO i).2 ⟨hi, ?_⟩, e⟩
      by_contra q; exact hu ⟨i, (hJ i).2 ⟨hi, by simpa using q⟩, e⟩
    · exact Or.inr fun i hi e => z ⟨i, hi, e⟩
  split at h
  · cases h
  rename_i n3 s3
  split at h
  · cases h
  rename_i n4 s4
  split at h
  · cases h
  rename_i n5 s5
  split at h
  · cases h
  rename_i n6 s6
  have K1 : ∀ {u}, (¬∃ i ∈ J, g i = u) → (P.miss c) TB C.kind u = true → (P.free c) TB C.kind u = true ∧ ∀ i ∈ J, ¬C.H (g i) u := fun {u} hu =>
    one_all cN F2.inj hO' (Q := fun u => (P.miss c) TB C.kind u = true → (P.free c) TB C.kind u = true ∧ ∀ i ∈ J, ¬C.H (g i) u) (fun x hx u hu mu => by
      obtain ⟨a, b, q⟩ := each_good s3 x hx
      obtain ⟨r1, r2⟩ := reasonC_good c8 cN E no F2 hJ' q hu mu
      refine ⟨?_, r2⟩
      by_contra z; exact r1 (by rw [tb_minus, mu, Bool.eq_false_iff.2 z]; rfl)) (out u hu)
  have K2 : ∀ {u v}, (¬∃ i ∈ J, g i = u) → (¬∃ i ∈ J, g i = v) → (P.miss c) TB C.kind u = true → (P.miss c) TB C.kind v = true → ¬C.H u v := fun {u v} hu hv mu mv H => by
    cases z : P.clash c
    · exact C.clash hc z H mu mv
    · rw [z] at s4
      exact two_all cN F2.inj hO' (Q := fun u v => (P.miss c) TB C.kind u = true → (P.miss c) TB C.kind v = true → ¬C.H u v) (fun u v q a b H => q b a (C.sym H)) (fun p hp u v _ hu hv mu mv => by
        obtain ⟨a, b, q⟩ := each_good s4 p hp
        exact reasonF_good c8 cN E no F2 q hu hv mu mv) (out u hu) (out v hv) (fun e => C.irr (e ▸ H)) mu mv H
  -- the set of new rays with value 1
  let X : W → Prop := fun u => (∃ i ∈ J, g i = u) ∨ (P.miss c) TB C.kind u = true
  have nm : ∀ {u}, ¬X u → (Nat.pow 2 256 -. 1 -. P.miss c) TB C.kind u = true := fun {u} hu => by
    have lt : P.miss c < 2 ^ 256 := by unfold Pat.miss part; exact Nat.mod_lt _ (Nat.two_pow_pos 256)
    rw [tb_compl (by have := C.lt u; omega) lt, Bool.eq_false_iff.2 fun e => hu (Or.inr e)]; rfl
  have no1 : ∀ {u}, ¬X u → ¬∃ i ∈ J, g i = u := fun hu e => hu (Or.inl e)
  refine no ⟨c, hc, X, ?_, ?_, ?_, ?_, fun u hu => Or.inr hu⟩
  · intro u v hu hv H
    by_cases ju : ∃ i ∈ J, g i = u
    · obtain ⟨i, hi, rfl⟩ := ju
      by_cases jv : ∃ i ∈ J, g i = v
      · obtain ⟨j, hj, rfl⟩ := jv; exact ns' i hi j hj H
      · exact (K1 jv (hv.resolve_left jv)).2 i hi H
    · by_cases jv : ∃ i ∈ J, g i = v
      · obtain ⟨j, hj, rfl⟩ := jv; exact (K1 ju (hu.resolve_left ju)).2 j hj (C.sym H)
      · exact K2 ju jv (hu.resolve_left ju) (hv.resolve_left jv) H
  · intro u hu
    by_cases ju : ∃ i ∈ J, g i = u
    · obtain ⟨i, hi, rfl⟩ := ju; exact fr i hi
    · exact (K1 ju (hu.resolve_left ju)).1
  · intro u v w H1 H2 H3
    by_contra z
    simp only [not_or] at z
    obtain ⟨z1, z2, z3⟩ := z
    refine three_all cN F2.inj hO' (Q := fun u v w => ¬X u → ¬X v → ¬X w → C.H u v → C.H u w → C.H v w → False) (fun u v w q a b c d e f => q b a c (C.sym d) f e)
      (fun u v w q a b c d e f => q a c b e d (C.sym f)) (fun p hp u v w _ _ _ hu hv hw z1 z2 z3 H1 H2 H3 => ?_) (out u (no1 z1)) (out v (no1 z2)) (out w (no1 z3))
      (fun e => C.irr (e ▸ H1)) (fun e => C.irr (e ▸ H2)) (fun e => C.irr (e ▸ H3)) z1 z2 z3 H1 H2 H3
    obtain ⟨a, b, q⟩ := each_good s6 p hp
    exact reasonA_good c8 cN E no F2 q hu hv hw (nm z1) (nm z2) (nm z3) H1 H2 H3
  · intro u v a H a1 a2 a3
    by_contra z
    simp only [not_or] at z
    refine two_all cN F2.inj hO' (Q := fun u v => ¬X u → ¬X v → (P.su (C.kind u)) TB a = true → (P.su (C.kind v)) TB a = true → C.H u v → False) (fun u v q a b c d e => q b a d c (C.sym e))
      (fun p hp u v _ hu hv z1 z2 a1 a2 H => ?_) (out u (no1 z.1)) (out v (no1 z.2)) (fun e => C.irr (e ▸ H)) z.1 z.2 a1 a2 H
    obtain ⟨x, y, q⟩ := each_good s5 p hp
    exact reasonB_good c8 cN E no F2 q hu hv (nm z1) (nm z2) a1 a2 a3 H

/-- The states with numbers from `r` to `s - 1` are closed if all earlier ones are. -/
def Part (P : Pat) (N : ℕ) (L : Bin) (r s : ℕ) : Prop := (∀ q < r, Closed P N (decode P.w L q)) → ∀ q < s, Closed P N (decode P.w L q)

theorem checks_good {P : Pat} {N : ℕ} {L : Bin} (N8 : N ≤ 8) : ∀ {f r n : ℕ}, checks P N L f r n = true → Part P N L r (r + f)
  | 0, _, _, _ => fun E => E
  | f + 1, r, n, h => fun E => by
    simp only [checks, fo_eq, Bool.and_eq_true] at h
    have c := check_good N8 h.1 E
    have := checks_good N8 h.2 fun q hq => (Nat.lt_succ_iff_lt_or_eq.1 hq).elim (E q) fun e => e ▸ c
    rw [add_eq, show r + 1 + f = r + (f + 1) by omega] at this
    exact this
theorem Part.trans {P : Pat} {N : ℕ} {L : Bin} {r s t : ℕ} (h : Part P N L r s) (k : Part P N L s t) : Part P N L r t := fun E => k (h E)

/-- **If the empty state is closed, every system with at most `N` new rays has an extension.** -/
theorem all_ex {P : Pat} {N : ℕ} {L : Bin} {s q : ℕ} (h : Part P N L 0 s) (hq : q < s) (e : (decode P.w L q).o = []) (e' : (decode P.w L q).M = []) (W : Type) [Fintype W] [Nonempty W] (C : Conf P W) (c : Fintype.card W ≤ N) : C.Ex := by
  refine h (by simp) q hq W C (fun _ => Classical.arbitrary W) c ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi; rw [e] at hi; simp at hi
  · intro i hi; rw [e] at hi; simp at hi
  · intro i j hi; rw [e] at hi; simp at hi
  · intro i j hi; rw [e] at hi; simp at hi
  · intro m hm; rw [e'] at hm; simp at hm

end CaseTrees
