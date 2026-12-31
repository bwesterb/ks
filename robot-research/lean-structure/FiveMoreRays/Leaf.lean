import FiveMoreRays.Tests

/-! # The end of the search: one or two more rays -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays.Machine

variable {Y : Type} {y : Y → E} {S : Sy} {l : ℕ → Y} {H : Geo S y l} {p : ℕ → Y}

/-! ### Reading the tests -/

lemma c1 {a b : Bool} (hh : cond a b true = true) : a = false ∨ b = true := by cases a <;> simp_all
lemma c2 {a b : Bool} (hh : cond a b false = true) : a = true ∧ b = true := by cases a <;> simp_all
lemma c3 {a b : Bool} (hh : cond a true b = true) : a = true ∨ b = true := by cases a <;> simp_all
lemma c4 {a b c : Bool} (hh : cond a b c = true) : a = true ∧ b = true ∨ a = false ∧ c = true := by cases a <;> simp_all
lemma c5 {a b : Bool} (hh : cond a false b = true) : a = false ∧ b = true := by cases a <;> simp_all
lemma c6 {a b : Bool} (hh : and a b = true) : a = true ∧ b = true := by cases a <;> simp_all
lemma tf {a : Bool} (h1 : a = true) : ¬a = false := by simp [h1]

lemma last_read {T : St} {e : En} (hf : last S T e = true) : Nat.beq (rest S T e) 0 = false ∨ final S (push S T e) = true := c1 hf
lemma pair_read {T : St} {e e' : En} (hf : pair S T e e' = true) : Nat.beq (clr (rest S T e) (pm e' T.ps)) 0 = false ∨
    Nat.beq (clr (Nat.land (rest S T e) (rest S T e')) (view S e T.ps).a) 0 = false ∨ final S (push S (push S T e) e') = true := by
  rcases c1 hf with hh | hh
  · exact Or.inl hh
  · exact Or.inr (c1 hh)
lemma both_read {T : St} {e : En} {V : Vw} {t : ℕ} (hf : both S T e V t = true) :
    anyLast S T V t = true ∨ shared S (pushV S T e V) t = true := c3 hf
lemma shared_read {A : St} {t : ℕ} (hf : shared S A t = true) :
    fresh A.tr t (Nat.pred A.k) = false ∨ final S (push S A (en S A.ps t (Nat.pred A.k))) = true := c1 hf
lemma anyLast_read {T : St} {V : Vw} {t : ℕ} (hf : anyLast S T V t = true) :
    Nat.beq (clr (Nat.land T.g (wd S t T.ps)) V.F) 0 = false ∧
      allZero S T.ps (Nat.lor (clr (Nat.land T.g (wd S t T.ps)) V.F) (clr T.g V.B)) = true := c5 hf
lemma share_read {T : St} {e : En} (hf : share S T e = true) {t : ℕ} (ht : t ∈ bits 32 (view S e T.ps).a) :
    Nat.beq (clr (rest S T e) (Nat.shiftLeft 1 t)) 0 = false ∨ both S T e (view S e T.ps) t = true := c1 ((allR_iff _ _).1 hf t ht)
lemma thirdL_read {T : St} {e : En} (hf : thirdL S T e = true) {t : ℕ} (ht : t ∈ bits 32 (view S e T.ps).a) :
    both S T e (view S e T.ps) t = true := (allR_iff _ _).1 hf t ht
lemma third_read {T : St} {e : En} {t : ℕ} (hf : third S T t e = true) :
    Nat.beq (Nat.land (pm e T.ps) (Nat.shiftLeft 1 t)) 0 = true ∨ both S T e (view S e T.ps) t = true := c3 hf
lemma three_read {T : St} {L : List En} (hf : three S T L = true) {e : En} (he : e ∈ L) (hb : Nat.beq (drop1 (pm e T.ps)) 0 = false) :
    last S T e = true ∧ share S T e = true ∧ ∀ e' ∈ L, pair S T e e' = true := by
  rcases c3 ((allR_iff _ _).1 hf e he) with hh | hh
  · exact absurd hb (tf hh)
  · obtain ⟨h1, h2⟩ := c2 hh
    obtain ⟨h2, h3⟩ := c2 h2
    exact ⟨h1, h2, (allR_iff _ _).1 h3⟩
lemma lastTwo_read {T : St} {N L : List En} {U : List ℕ} (hf : lastTwo S T N L U = true) : allPairs S T L = true ∧
    (∀ e ∈ L, share S T e = true) ∧ (U = [] → ∀ e ∈ N, thirdL S T e = true) ∧ ∀ t, U = [t] → ∀ e ∈ N, third S T t e = true := by
  obtain ⟨h1, h2⟩ := c6 hf
  obtain ⟨h2, h3⟩ := c6 h2
  refine ⟨h1, (allR_iff _ _).1 h2, ?_, ?_⟩
  · rintro rfl; exact (allR_iff _ _).1 h3
  · rintro t rfl; exact (allR_iff _ _).1 h3
lemma leaf_read {T : St} {N L : List En} (hf : leaf S T N L = true) :
    (two (loose S T) = true ∧ (∀ e ∈ L, last S T e = true) ∧ lastTwo S T N L (bits 32 (loose S T)) = true) ∨
      (two (loose S T) = false ∧ three S T L = true) := by
  rcases c4 hf with ⟨h1, h2⟩ | hh
  · obtain ⟨h2, h3⟩ := c6 h2
    exact Or.inl ⟨h1, (allR_iff _ _).1 h2, h3⟩
  · exact Or.inr hh
lemma allPairs_read {T : St} {a : En} {L : List En} (hf : allPairs S T (a :: L) = true) :
    (∀ e ∈ L, pair S T a e = true) ∧ allPairs S T L = true := by
  obtain ⟨h1, h2⟩ := c2 hf
  exact ⟨(allR_iff _ _).1 h1, h2⟩

section
variable {adj : ℕ → ℕ → Bool} (h : SyOK S adj) (ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ adj i j = true)
  {T : St} {m : ℕ} (I : Inv H p T m) {M : Set Y} {u : Y} (hL : Least y (TS p S.n) M 5 u)
include h ha I hL

omit h ha in
lemma out_S {i : ℕ} (hTM : TS p (S.n + m) ⊆ M) (hi : S.n ≤ i) (hi' : i < S.n + m) : p i ∈ M \ TS p S.n := by
  refine ⟨hTM (mem_TS hi'), ?_⟩
  rintro ⟨j, hj, e⟩
  have := I.inj j (by omega) i hi' e
  omega

/-- One more ray `r`, given by an entry. -/
theorem last_false (hm : m < 5) {e : En} {r : Y} (he : EnOK H p (S.n + m) e r) (hr : ∀ i < S.n + m, p i ≠ r)
    (hM : M = insert r (TS p (S.n + m))) (hf : last S T e = true) : False := by
  rcases last_read hf with hb | hf
  · obtain ⟨i, hi⟩ := beq0'.1 hb
    unfold rest at hi
    rw [tb_clr, Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨h1, h2, -⟩ := (tb_loose I).1 hi.1
    obtain ⟨a, ha', b, hb', o1, o2, o3⟩ := hL.base (out_S I hL (hM ▸ Set.subset_insert _ _) h1 h2)
    have hV := I.view h ha he
    rw [hM] at ha' hb'
    have key : ∀ a ∈ TS p (S.n + m), Orth y (p i) a → Orth y (p i) r → Orth y a r → False := by
      rintro _ ⟨j, hj, rfl⟩ q1 q2 q3
      rw [hV.v i h2 j hj (osy q2) (osy q3) q1] at hi; exact absurd hi.2 (by simp)
    rcases ha' with rfl | ha' <;> rcases hb' with rfl | hb'
    · exact one' H.hy o3 rfl
    · exact key b hb' o2 o1 (osy o3)
    · exact key a ha' o1 o2 o3
    · exact loose_no I hi.1 ha' hb' o1 o2 o3
  · refine final_false h (I.push h ha hm he hr) (u := u) ?_ hf
    rw [← add_assoc, TS_update, TS_update_n (by omega), ← hM]
    exact hL

variable (hm : m < 4) {q r : Y} (hq : ∀ i < S.n + m, p i ≠ q) (hr : ∀ i < S.n + m, p i ≠ r) (hqr : q ≠ r)
  (hM : M = insert r (insert q (TS p (S.n + m))))
include hm hq hr hqr hM

/-- Two more rays, both given by entries. -/
theorem pair_false {e e' : En} (he : EnOK H p (S.n + m) e q) (he' : EnOK H p (S.n + m) e' r) (hf : pair S T e e' = true) :
    False := by
  have hTM : TS p (S.n + m) ⊆ M := hM ▸ (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hV := I.view h ha he
  have hV' := I.view h ha he'
  -- the base of a loose ray that `q` does not cover
  have hrest : ∀ i, (rest S T e).testBit i = true → S.n ≤ i ∧ i < S.n + m ∧ Orth y r (p i) ∧
      ((rest S T e').testBit i = true → Orth y q (p i)) := by
    intro i hi
    unfold rest at hi
    rw [tb_clr, Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨h1, h2, -⟩ := (tb_loose I).1 hi.1
    obtain ⟨a, ha', b, hb', o1, o2, o3⟩ := hL.base (out_S I hL hTM h1 h2)
    rw [hM] at ha' hb'
    have kq : ∀ a ∈ TS p (S.n + m), Orth y (p i) a → Orth y (p i) q → Orth y a q → False := by
      rintro _ ⟨j, hj, rfl⟩ q1 q2 q3
      rw [hV.v i h2 j hj (osy q2) (osy q3) q1] at hi; exact absurd hi.2 (by simp)
    have kr : ∀ a ∈ TS p (S.n + m), Orth y (p i) a → Orth y (p i) r → Orth y a r → (rest S T e').testBit i = true → False := by
      rintro _ ⟨j, hj, rfl⟩ q1 q2 q3 h'
      unfold rest at h'
      rw [tb_clr, hV'.v i h2 j hj (osy q2) (osy q3) q1] at h'
      simp at h'
    refine ⟨h1, h2, ?_⟩
    rcases ha' with rfl | rfl | ha' <;> rcases hb' with rfl | rfl | hb'
    · exact absurd rfl (one' H.hy o3)
    · exact ⟨osy o1, fun _ => osy o2⟩
    · exact ⟨osy o1, fun h' => (kr b hb' o2 o1 (osy o3) h').elim⟩
    · exact ⟨osy o2, fun _ => osy o1⟩
    · exact absurd rfl (one' H.hy o3)
    · exact (kq b hb' o2 o1 (osy o3)).elim
    · exact ⟨osy o2, fun h' => (kr a ha' o1 o2 o3 h').elim⟩
    · exact (kq a ha' o1 o2 o3).elim
    · exact (loose_no I hi.1 ha' hb' o1 o2 o3).elim
  have b1 : Nat.beq (clr (rest S T e) (pm e' T.ps)) 0 = true := by
    rw [beq0]; intro i
    rw [tb_clr]
    cases hi : (rest S T e).testBit i
    · rfl
    · obtain ⟨h1, h2, h3, -⟩ := hrest i hi
      rw [pm_true he' I.ps h2 h1 h3]; rfl
  have b2 : Nat.beq (clr (Nat.land (rest S T e) (rest S T e')) (view S e T.ps).a) 0 = true := by
    rw [beq0]; intro i
    rw [tb_clr, tb_land]
    cases hi : (rest S T e).testBit i
    · rfl
    · cases hi' : (rest S T e').testBit i
      · rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hrest i hi
        rw [hV.a i h2 (h4 hi')]; rfl
  have hf := ((pair_read hf).resolve_left (tf b1)).resolve_left (tf b2)
  have I1 := I.push h ha (by omega) he hq
  have old : ∀ i < S.n + m, Function.update p (S.n + m) q i = p i := fun i hi => Function.update_of_ne (by omega) _ _
  have hr1 : ∀ i < S.n + (m + 1), Function.update p (S.n + m) q i ≠ r := by
    intro i hi
    by_cases hh : i = S.n + m
    · subst hh; rw [Function.update_self]; exact hqr
    · rw [old i (by omega)]; exact hr i (by omega)
  have I2 := I1.push h ha (by omega) (he'.mono (by omega) old) hr1
  refine final_false h I2 (u := u) ?_ hf
  rw [← add_assoc S.n (m + 1) 1, TS_update, ← add_assoc S.n m 1, TS_update, TS_update_n (by omega), TS_update_n (by omega), ← hM]
  exact hL

/-- Two more rays that share a base with `p t`; the last one completes no right angle. -/
theorem both_false {e : En} (he : EnOK H p (S.n + m) e q) {t : ℕ} (ht : t < S.n + m) (b1 : Orth y q r) (b2 : Orth y q (p t))
    (b3 : Orth y r (p t)) (hno : ∀ a ∈ TS p (S.n + m), ∀ b ∈ TS p (S.n + m), Orth y r a → Orth y r b → ¬Orth y a b)
    (hf : both S T e (view S e T.ps) t = true) : False := by
  have hTM : TS p (S.n + m) ⊆ M := hM ▸ (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hV := I.view h ha he
  have hqT : q ∉ TS p (S.n + m) := fun ⟨i, hi, e⟩ => hq i hi e
  have hrT : r ∉ TS p (S.n + m) := fun ⟨i, hi, e⟩ => hr i hi e
  have hout : ∀ x ∈ M \ TS p (S.n + m), x = q ∨ x = r := by
    rintro x ⟨hx, hx'⟩
    rw [hM] at hx
    rcases hx with rfl | rfl | hx
    exacts [Or.inr rfl, Or.inl rfl, absurd hx hx']
  -- every base with `r` holds `q` and `p t`
  have rbase : ∀ b ∈ M, ∀ d ∈ M, Orth y r b → Orth y r d → Orth y b d → (b = q ∧ d = p t) ∨ (d = q ∧ b = p t) := by
    intro b hb d hd o1 o2 o3
    have pt : ∀ z, Orth y r z → Orth y q z → z = p t := fun z z1 z2 => FiveMoreRays.perp_eq H.hy hqr (osy z2) (osy z1) (osy b2) (osy b3)
    by_cases bT : b ∈ TS p (S.n + m)
    · by_cases dT : d ∈ TS p (S.n + m)
      · exact absurd o3 (hno b bT d dT o1 o2)
      · rcases hout d ⟨hd, dT⟩ with rfl | rfl
        · exact Or.inr ⟨rfl, pt b o1 (osy o3)⟩
        · exact absurd rfl (one' H.hy o2)
    · rcases hout b ⟨hb, bT⟩ with rfl | rfl
      · exact Or.inl ⟨rfl, pt d o2 o3⟩
      · exact absurd rfl (one' H.hy o1)
  rcases (both_read hf).symm with hf | hA
  · -- the actual last ray
    have hf := shared_read hf
    have I1 : Inv H (Function.update p (S.n + m) q) (pushV S T e (view S e T.ps)) (m + 1) := I.push h ha (by omega) he hq
    have old : ∀ i < S.n + m, Function.update p (S.n + m) q i = p i := fun i hi => Function.update_of_ne (by omega) _ _
    have new : Function.update p (S.n + m) q (S.n + m) = q := Function.update_self ..
    have hr1 : ∀ i < S.n + (m + 1), Function.update p (S.n + m) q i ≠ r := by
      intro i hi
      by_cases hh : i = S.n + m
      · subst hh; rw [Function.update_self]; exact hqr
      · rw [old i (by omega)]; exact hr i (by omega)
    have hk : Nat.pred (pushV S T e (view S e T.ps)).k = S.n + m := by rw [I1.k]; rfl
    have hne : p t ≠ q := hq t ht
    rw [hk] at hf
    rcases hf with hfr | hf
    · obtain ⟨z, hz, z1, z2⟩ := fresh_false I1 hfr
      rw [old t ht] at z1; rw [new] at z2
      exact hr1 z hz (FiveMoreRays.perp_eq H.hy hne (osy z1) (osy z2) b3 (osy b1))
    · have he2 := en_spec I1.base I1.ps (i := t) (j := S.n + m) (r := r) (by omega) (by omega) (by rw [old t ht, new]; exact hne)
        (by rw [old t ht]; exact b3) (by rw [new]; exact osy b1)
      have I2 := I1.push h ha (by omega) he2 hr1
      refine final_false h I2 (u := u) ?_ hf
      rw [← add_assoc S.n (m + 1) 1, TS_update, ← add_assoc S.n m 1, TS_update, TS_update_n (by omega), TS_update_n (by omega), ← hM]
      exact hL
  · obtain ⟨hb0, hA⟩ := anyLast_read hA
    generalize hg1 : clr (Nat.land T.g (wd S t T.ps)) (view S e T.ps).F = g1 at hb0 hA
    have G1 : ∀ w, g1.testBit w = true → T.g.testBit w = true ∧ vl S w t = true ∧ (view S e T.ps).F.testBit w = false := by
      intro w hw
      rw [← hg1, tb_clr, tb_land, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw
      exact ⟨hw.1.1, by rw [← wd_spec h I.m5 I.ps ht (w32 I.m5 (I.g w hw.1.1).1)]; exact hw.1.2, hw.2⟩
    -- the worlds `g1` with the value 0 for both rays
    have C1 : ∀ w, g1.testBit w = true → u ∈ Col S p (S.n + m) w := by
      intro w hw
      obtain ⟨w1, w2, w3⟩ := G1 w hw
      obtain ⟨wlt, wg⟩ := I.g w w1
      have := extend hTM wg.isCol (I := ∅) (Set.empty_subset _) (by simp) (by simp) (by
        intro a ha' b hb d hd o1 o2 o3
        have tt : p t ∈ Col S p (S.n + m) w ∪ ∅ := Or.inl ⟨t, ht, rfl, w2⟩
        have qcase : ∀ s ∈ M, ∀ z ∈ M, Orth y q s → Orth y q z → Orth y s z → s ∈ Col S p (S.n + m) w ∪ ∅ ∨ z ∈ Col S p (S.n + m) w ∪ ∅ := by
          intro s hs z hz s1 s2 s3
          by_cases sr : s = r
          · subst sr
            rcases rbase q (hM ▸ by simp) z hz (osy s1) s3 s2 with ⟨-, e⟩ | ⟨e, -⟩
            · exact Or.inr (e ▸ tt)
            · exact absurd e.symm (one' H.hy s2)
          by_cases zr : z = r
          · subst zr
            rcases rbase q (hM ▸ by simp) s hs (osy s2) (osy s3) s1 with ⟨-, e⟩ | ⟨e, -⟩
            · exact Or.inl (e ▸ tt)
            · exact absurd e.symm (one' H.hy s1)
          have inT : ∀ x ∈ M, x ≠ r → Orth y q x → x ∈ TS p (S.n + m) := by
            intro x hx xr o
            by_contra hh
            rcases hout x ⟨hx, hh⟩ with rfl | rfl
            exacts [one' H.hy o rfl, xr rfl]
          obtain ⟨i, hi, rfl⟩ := inT s hs sr s1
          obtain ⟨j, hj, rfl⟩ := inT z hz zr s2
          rcases Good.zero hV (w32 I.m5 wlt) w3 hi hj s1 s2 s3 with v | v
          exacts [Or.inl (Or.inl ⟨i, hi, rfl, v⟩), Or.inr (Or.inl ⟨j, hj, rfl, v⟩)]
        rcases hout a ha' with rfl | rfl
        · exact Or.inr (qcase b hb d hd o1 o2 o3)
        · rcases rbase b hb d hd o1 o2 o3 with ⟨-, e⟩ | ⟨-, e⟩
          · exact Or.inr (Or.inr (e ▸ tt))
          · exact Or.inr (Or.inl (e ▸ tt)))
      have := hL.stuck _ this
      rwa [Set.union_empty] at this
    have C2 : ∀ w, (clr T.g (view S e T.ps).B).testBit w = true → u ∈ Col S p (S.n + m) w ∪ {q} := by
      intro w hw
      rw [tb_clr, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨wlt, wg⟩ := I.g w hw.1
      refine hL.stuck _ (extend hTM wg.isCol (I := {q}) ?_ ?_ (by rintro _ rfl _ rfl h; exact absurd rfl h) ?_)
      · rintro _ rfl; exact ⟨hM ▸ by simp, hqT⟩
      · rintro _ rfl _ ⟨i, hi, rfl, v⟩ o
        rw [Good.one hV (w32 I.m5 wlt) hw.2 hi o] at v; exact absurd v (by simp)
      · intro a ha' b hb d hd o1 o2 o3
        rcases hout a ha' with rfl | rfl
        · exact Or.inl (Or.inr rfl)
        · rcases rbase b hb d hd o1 o2 o3 with ⟨e, -⟩ | ⟨e, -⟩
          · exact Or.inr (Or.inl (Or.inr e))
          · exact Or.inr (Or.inr (Or.inr e))
    obtain ⟨w0, hw0⟩ := beq0'.1 hb0
    obtain ⟨i, hi, hiu, -⟩ := C1 w0 hw0
    obtain ⟨w, hw, hv⟩ := allZero_spec h I.m5 I.ps (g := Nat.lor g1 (clr T.g (view S e T.ps).B)) (fun w hw => by
      rw [tb_lor, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact w32 I.m5 (I.g w (G1 w hw).1).1
      · rw [tb_clr, Bool.and_eq_true] at hw
        exact w32 I.m5 (I.g w hw.1).1) hA hi
    rw [tb_lor, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · exact not_col I hi hv (hiu ▸ C1 w hw)
    · rcases C2 w hw with h' | h'
      · exact not_col I hi hv (hiu ▸ h')
      · exact hq i hi (hiu.trans h')

omit hqr hr hM hL in
/-- `share`, `thirdL` and `third` lead to `both`. -/
lemma view_mem {e : En} (he : EnOK H p (S.n + m) e q) {t : ℕ} (ht : t < S.n + m) (b2 : Orth y q (p t)) :
    t ∈ bits 32 (view S e T.ps).a := by
  have hV := I.view h ha he
  have hn := h.n21
  refine (mem_bits (Nat.lt_pow_two_of_testBit _ fun t ht => ?_)).2 (hV.a t ht b2)
  by_contra hh
  have := hV.alt t (by simpa using hh)
  omega

end

/-- The ray `r` completes a right angle of rays of `T`. -/
def Completes (y : Y → E) (T : Set Y) (r : Y) : Prop := ∃ a ∈ T, ∃ b ∈ T, Orth y r a ∧ Orth y r b ∧ Orth y a b

section
variable {adj : ℕ → ℕ → Bool} (h : SyOK S adj) (ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ adj i j = true)
  {T : St} {m : ℕ} (I : Inv H p T m) {M : Set Y} {u : Y} (hL : Least y (TS p S.n) M 5 u)
  {N L : List En} (hN : ∀ r ∈ M \ TS p (S.n + m), Constructible y (TS p (S.n + m)) r → ∃ e ∈ N, EnOK H p (S.n + m) e r)
  (hc : Comp H p (S.n + m) L)
include h ha I hL hN hc

omit h ha I hL hN in
lemma comp_mem {r : Y} (hr : r ∉ TS p (S.n + m)) (hh : Completes y (TS p (S.n + m)) r) : ∃ e ∈ L, EnOK H p (S.n + m) e r := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, o1, o2, o3⟩ := hh
  exact hc r (fun i hi e => hr ⟨i, hi, e⟩) a ha b hb o1 o2 o3

omit hN in
/-- One more ray. -/
theorem one_false (hm : m < 5) {r : Y} (hr : r ∉ TS p (S.n + m)) (hM : M = insert r (TS p (S.n + m)))
    (hf : ∀ e ∈ L, EnOK H p (S.n + m) e r → last S T e = true) : False := by
  have hSM : TS p S.n ⊆ TS p (S.n + m) := fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
  obtain ⟨a, ha', b, hb, o1, o2, o3⟩ := hL.base (x := r) ⟨hM ▸ by simp, fun hh => hr (hSM hh)⟩
  rw [hM] at ha' hb
  have aT := ha'.resolve_left fun e => one' H.hy o1 e.symm
  have bT := hb.resolve_left fun e => one' H.hy o2 e.symm
  obtain ⟨e, he, hee⟩ := comp_mem hc hr ⟨a, aT, b, bT, o1, o2, o3⟩
  exact last_false h ha I hL hm hee (fun i hi e => hr ⟨i, hi, e⟩) hM (hf e he hee)

/-- **The end of the search is right**: with one or two more rays there is no counterexample. -/
theorem leaf_false (hm : m = 3) (h12 : (M \ TS p (S.n + m)).ncard = 1 ∨ (M \ TS p (S.n + m)).ncard = 2) (hTM : TS p (S.n + m) ⊆ M)
    (hf : leaf S T N L = true) : False := by
  have hn := h.n21
  have hSM : TS p S.n ⊆ TS p (S.n + m) := fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
  have loose32 : ∀ i, (loose S T).testBit i = true → i < 32 := fun i hi => by have := ((tb_loose I).1 hi).2.1; omega
  have hl32 : loose S T < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun t ht => by
    by_contra hh
    have := loose32 t (by simpa using hh)
    omega
  have mb : ∀ {i}, i ∈ bits 32 (loose S T) ↔ (loose S T).testBit i = true := mem_bits hl32
  -- the test of one ray
  have pm3 : ∀ {e : En} {x : Y}, EnOK H p (S.n + m) e x → ∀ {i j : ℕ}, i ≠ j → (loose S T).testBit i = true →
      (loose S T).testBit j = true → Orth y x (p i) → Orth y x (p j) → Nat.beq (drop1 (pm e T.ps)) 0 = false := by
    intro e x he i j hij hi hj o1 o2
    rw [← Bool.not_eq_true]
    intro hh
    obtain ⟨i1, i2, -⟩ := (tb_loose I).1 hi
    obtain ⟨j1, j2, -⟩ := (tb_loose I).1 hj
    exact hij (drop1_two hh (pm_true he I.ps i2 i1 o1) (pm_true he I.ps j2 j1 o2))
  rcases h12 with h1 | h2
  · -- one more ray
    obtain ⟨r, hR⟩ := Set.ncard_eq_one.1 h1
    have hrm : r ∈ M \ TS p (S.n + m) := by rw [hR]; rfl
    have hM : M = insert r (TS p (S.n + m)) := by
      rw [Set.insert_eq, ← hR, Set.sdiff_union_of_subset hTM]
    refine one_false h ha I hL hc (by omega) hrm.2 hM fun e he hee => ?_
    rcases (leaf_read hf).symm with ⟨ht, hf⟩ | ⟨ht, hl, -⟩
    · obtain ⟨a, b, c, ab, ac, bc, ta, tb, tc⟩ := two_false ht
      have cover : ∀ i, (loose S T).testBit i = true → Orth y r (p i) := by
        intro i hi
        obtain ⟨i1, i2, -⟩ := (tb_loose I).1 hi
        obtain ⟨a, ha', b, hb', o1, o2, o3⟩ := hL.base (out_S I hL hTM i1 i2)
        rw [hM] at ha' hb'
        rcases ha' with rfl | ha'
        · exact osy o1
        rcases hb' with rfl | hb'
        · exact osy o2
        exact (loose_no I hi ha' hb' o1 o2 o3).elim
      exact (three_read hf he (pm3 hee ab ta tb (cover a ta) (cover b tb))).1
    · exact hl e he
  · -- two more rays
    obtain ⟨q, r, hqr, hR⟩ := Set.ncard_eq_two.1 h2
    -- the three kinds of pairs
    have main : ∀ q r : Y, q ≠ r → M \ TS p (S.n + m) = {q, r} → (Completes y (TS p (S.n + m)) q ∧
          (Completes y (TS p (S.n + m)) r → ∃ i j, i ≠ j ∧ (loose S T).testBit i = true ∧ (loose S T).testBit j = true ∧ Orth y q (p i) ∧
            Orth y q (p j) ∨ two (loose S T) = true)) ∨
        (¬Completes y (TS p (S.n + m)) q ∧ ¬Completes y (TS p (S.n + m)) r ∧ q ≠ u) → False := by
      intro q r hqr hR hcase
      have hqm : q ∈ M \ TS p (S.n + m) := by rw [hR]; simp
      have hrm : r ∈ M \ TS p (S.n + m) := by rw [hR]; simp
      have hM : M = insert r (insert q (TS p (S.n + m))) := by
        have e := Set.sdiff_union_of_subset hTM
        rw [hR] at e
        rw [← e]; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hq' : ∀ i < S.n + m, p i ≠ q := fun i hi e => hqm.2 ⟨i, hi, e⟩
      have hr' : ∀ i < S.n + m, p i ≠ r := fun i hi e => hrm.2 ⟨i, hi, e⟩
      have other : ∀ x ∈ M, x ∉ TS p (S.n + m) → x = q ∨ x = r := by
        intro x hx hx'
        have : x ∈ M \ TS p (S.n + m) := ⟨hx, hx'⟩
        rw [hR] at this; exact this
      -- a base with a ray that completes nothing
      have nb : ∀ {x z : Y}, (∀ v ∈ M, v ∉ TS p (S.n + m) → v = z ∨ v = x) → ¬Completes y (TS p (S.n + m)) x → ∀ a ∈ M, ∀ b ∈ M,
          Orth y x a → Orth y x b → Orth y a b → (a = z ∧ b ∈ TS p (S.n + m)) ∨ (b = z ∧ a ∈ TS p (S.n + m)) := by
        intro x z oth hx a ha' b hb o1 o2 o3
        by_cases aT : a ∈ TS p (S.n + m)
        · by_cases bT : b ∈ TS p (S.n + m)
          · exact absurd ⟨a, aT, b, bT, o1, o2, o3⟩ hx
          · rcases oth b hb bT with rfl | rfl
            · exact Or.inr ⟨rfl, aT⟩
            · exact absurd rfl (one' H.hy o2)
        · rcases oth a ha' aT with rfl | rfl
          · by_cases bT : b ∈ TS p (S.n + m)
            · exact Or.inl ⟨rfl, bT⟩
            · rcases oth b hb bT with rfl | rfl
              · exact absurd rfl (one' H.hy o3)
              · exact absurd rfl (one' H.hy o2)
          · exact absurd rfl (one' H.hy o1)
      by_cases hrc : Completes y (TS p (S.n + m)) r
      · -- both complete
        rcases hcase with ⟨hqc, h3⟩ | ⟨-, hh, -⟩
        · obtain ⟨e, he, hee⟩ := comp_mem hc hqm.2 hqc
          obtain ⟨e', he', hee'⟩ := comp_mem hc hrm.2 hrc
          have hne : e ≠ e' := fun hh => hqr (hee.unique (hh ▸ hee'))
          rcases (leaf_read hf).symm with ⟨ht, hf⟩ | ⟨ht, -, hf⟩
          · obtain ⟨i, j, hh | hh⟩ := h3 hrc
            · obtain ⟨hij, i1, j1, o1, o2⟩ := hh
              exact pair_false h ha I hL (by omega) hq' hr' hqr hM hee hee' ((three_read hf he (pm3 hee hij i1 j1 o1 o2)).2.2 e' he')
            · rw [ht] at hh; exact absurd hh (by simp)
          · have hp := (lastTwo_read hf).1
            have : ∀ (L : List En), allPairs S T L = true → e ∈ L → e' ∈ L → pair S T e e' = true ∨ pair S T e' e = true := by
              intro L
              induction L with
              | nil => simp
              | cons a L ih =>
                intro hp m1 m2
                obtain ⟨hb, hp⟩ := allPairs_read hp
                rcases List.mem_cons.1 m1 with e1 | m1 <;> rcases List.mem_cons.1 m2 with e2 | m2
                · exact absurd (e1.trans e2.symm) hne
                · exact Or.inl (e1 ▸ hb _ m2)
                · exact Or.inr (e2 ▸ hb _ m1)
                · exact ih hp m1 m2
            rcases this L hp he he' with hh | hh
            · exact pair_false h ha I hL (by omega) hq' hr' hqr hM hee hee' hh
            · exact pair_false h ha I hL (by omega) hr' hq' hqr.symm (by rw [hM, Set.insert_comm]) hee' hee hh
        · exact hh hrc
      · -- `r` completes nothing: its base is `q, r, p t`
        have oth' : ∀ v ∈ M, v ∉ TS p (S.n + m) → v = q ∨ v = r := other
        obtain ⟨t, ht, b1, b2, b3⟩ : ∃ t < S.n + m, Orth y q r ∧ Orth y q (p t) ∧ Orth y r (p t) := by
          obtain ⟨a, ha', b, hb, o1, o2, o3⟩ := hL.base (x := r) ⟨hrm.1, fun hh => hrm.2 (hSM hh)⟩
          rcases nb oth' hrc a ha' b hb o1 o2 o3 with ⟨rfl, t, ht, rfl⟩ | ⟨rfl, t, ht, rfl⟩
          · exact ⟨t, ht, osy o1, o3, o2⟩
          · exact ⟨t, ht, osy o2, osy o3, o1⟩
        have hno : ∀ a ∈ TS p (S.n + m), ∀ b ∈ TS p (S.n + m), Orth y r a → Orth y r b → ¬Orth y a b :=
          fun a ha' b hb o1 o2 o3 => hrc ⟨a, ha', b, hb, o1, o2, o3⟩
        have uniq : ∀ s, Orth y r s → Orth y q s → s = p t := fun s s1 s2 =>
          FiveMoreRays.perp_eq H.hy hqr (osy s2) (osy s1) (osy b2) (osy b3)
        have fin : ∀ {e : En}, EnOK H p (S.n + m) e q → both S T e (view S e T.ps) t = true → False := fun hee hb =>
          both_false h ha I hL (by omega) hq' hr' hqr hM hee ht b1 b2 b3 hno hb
        rcases hcase with ⟨hqc, -⟩ | ⟨hqc, -, hqu⟩
        · obtain ⟨e, he, hee⟩ := comp_mem hc hqm.2 hqc
          have hV := I.view h ha hee
          -- loose rays that `q` does not cover
          have cov' : ∀ i, (loose S T).testBit i = true → i = t ∨ (view S e T.ps).v.testBit i = true := by
            intro i hi
            obtain ⟨i1, i2, -⟩ := (tb_loose I).1 hi
            obtain ⟨a, ha', b, hb', o1, o2, o3⟩ := hL.base (out_S I hL hTM i1 i2)
            have qc : ∀ a ∈ TS p (S.n + m), Orth y (p i) q → Orth y (p i) a → Orth y q a → (view S e T.ps).v.testBit i = true := by
              rintro _ ⟨j, hj, rfl⟩ q1 q2 q3
              exact hV.v i i2 j hj (osy q1) q3 q2
            have rc : ∀ a ∈ M, Orth y (p i) r → Orth y (p i) a → Orth y r a → i = t := by
              intro a ha' q1 q2 q3
              rcases nb oth' hrc (p i) (hTM (mem_TS i2)) a ha' (osy q1) q3 q2 with ⟨e, -⟩ | ⟨rfl, -⟩
              · exact absurd e (hq' i i2)
              · exact I.inj i i2 t ht (uniq _ (osy q1) (osy q2))
            by_cases aT : a ∈ TS p (S.n + m)
            · by_cases bT : b ∈ TS p (S.n + m)
              · exact (loose_no I hi aT bT o1 o2 o3).elim
              · rcases other b hb' bT with rfl | rfl
                · exact Or.inr (qc a aT o2 o1 (osy o3))
                · exact Or.inl (rc a ha' o2 o1 (osy o3))
            · rcases other a ha' aT with rfl | rfl
              · by_cases bT : b ∈ TS p (S.n + m)
                · exact Or.inr (qc b bT o1 o2 o3)
                · rcases other b hb' bT with rfl | rfl
                  · exact absurd rfl (one' H.hy o3)
                  · exact Or.inl (rc _ ha' o2 o1 (osy o3))
              · exact Or.inl (rc b hb' o1 o2 o3)
          have shareq : share S T e = true → False := by
            intro hs
            have hs := share_read hs (view_mem h ha I (by omega) hq' hee ht b2)
            have hb : Nat.beq (clr (rest S T e) (Nat.shiftLeft 1 t)) 0 = true := by
              rw [beq0]; intro i
              unfold rest
              rw [tb_clr, tb_clr, tb_one_shl]
              cases hi : (loose S T).testBit i
              · rfl
              · rcases cov' i hi with rfl | hv
                · simp
                · rw [hv]; rfl
            exact fin hee (hs.resolve_left (tf hb))
          rcases (leaf_read hf).symm with ⟨ht2, hf⟩ | ⟨-, -, hf⟩
          · obtain ⟨a, b, c, ab, ac, bc, ta, tb, tc⟩ := two_false ht2
            have hadj : ∀ i, (loose S T).testBit i = true → Orth y q (p i) := by
              intro i hi
              rcases cov' i hi with rfl | hv
              · exact b2
              · -- covered by `q`: again a base with `q`
                obtain ⟨i1, i2, -⟩ := (tb_loose I).1 hi
                obtain ⟨a, ha', b, hb', o1, o2, o3⟩ := hL.base (out_S I hL hTM i1 i2)
                by_cases aT : a ∈ TS p (S.n + m)
                · by_cases bT : b ∈ TS p (S.n + m)
                  · exact (loose_no I hi aT bT o1 o2 o3).elim
                  · rcases other b hb' bT with rfl | rfl
                    · exact osy o2
                    · rcases nb oth' hrc (p i) (hTM (mem_TS i2)) a ha' (osy o2) (osy o3) o1 with ⟨e, -⟩ | ⟨rfl, -⟩
                      · exact absurd e (hq' i i2)
                      · exact osy o1
                · rcases other a ha' aT with rfl | rfl
                  · exact osy o1
                  · rcases nb oth' hrc (p i) (hTM (mem_TS i2)) b hb' (osy o1) o3 o2 with ⟨e, -⟩ | ⟨rfl, -⟩
                    · exact absurd e (hq' i i2)
                    · exact osy o2
            exact shareq (three_read hf he (pm3 hee ab ta tb (hadj a ta) (hadj b tb))).2.1
          · exact shareq ((lastTwo_read hf).2.1 e he)
        · -- neither completes a right angle
          obtain ⟨a, haM, b, hbM, d, hdM, ab, ad, bd, o1, o2, o3⟩ := hL.three H.hy (x := q) ⟨hqm.1, fun hh => hqm.2 (hSM hh)⟩ hqu
          -- one of the three is a further ray of the state
          obtain ⟨s, hsT, hst, os⟩ : ∃ s ∈ TS p (S.n + m), s ≠ p t ∧ Orth y q s := by
            have cl : ∀ x ∈ M, Orth y q x → x = r ∨ x = p t ∨ (x ∈ TS p (S.n + m) ∧ x ≠ p t) := by
              intro x hx o
              by_cases xT : x ∈ TS p (S.n + m)
              · by_cases e : x = p t
                · exact Or.inr (Or.inl e)
                · exact Or.inr (Or.inr ⟨xT, e⟩)
              · rcases other x hx xT with rfl | rfl
                · exact absurd rfl (one' H.hy o)
                · exact Or.inl rfl
            rcases cl a haM o1 with e1 | e1 | ⟨e1, e1'⟩
            · rcases cl b hbM o2 with e2 | e2 | ⟨e2, e2'⟩
              · exact absurd (e1.trans e2.symm) ab
              · rcases cl d hdM o3 with e3 | e3 | ⟨e3, e3'⟩
                · exact absurd (e1.trans e3.symm) ad
                · exact absurd (e2.trans e3.symm) bd
                · exact ⟨d, e3, e3', o3⟩
              · exact ⟨b, e2, e2', o2⟩
            · rcases cl b hbM o2 with e2 | e2 | ⟨e2, e2'⟩
              · rcases cl d hdM o3 with e3 | e3 | ⟨e3, e3'⟩
                · exact absurd (e2.trans e3.symm) bd
                · exact absurd (e1.trans e3.symm) ad
                · exact ⟨d, e3, e3', o3⟩
              · exact absurd (e1.trans e2.symm) ab
              · exact ⟨b, e2, e2', o2⟩
            · exact ⟨a, e1, e1', o1⟩
          obtain ⟨e, he, hee⟩ := hN q hqm ⟨s, hsT, p t, mem_TS ht, hst, os, b2⟩
          have lt : ∀ i, (loose S T).testBit i = true → i = t := by
            intro i hi
            obtain ⟨i1, i2, -⟩ := (tb_loose I).1 hi
            obtain ⟨a, ha', b, hb', w1, w2, w3⟩ := hL.base (out_S I hL hTM i1 i2)
            have both' : Orth y r (p i) → Orth y q (p i) → i = t := fun s1 s2 => I.inj i i2 t ht (uniq _ s1 s2)
            have withr : ∀ z ∈ M, Orth y (p i) r → Orth y (p i) z → Orth y r z → i = t := by
              intro z hz q1 q2 q3
              rcases nb oth' hrc (p i) (hTM (mem_TS i2)) z hz (osy q1) q3 q2 with ⟨e, -⟩ | ⟨rfl, -⟩
              · exact absurd e (hq' i i2)
              · exact both' (osy q1) (osy q2)
            have withq : ∀ z ∈ M, Orth y (p i) q → Orth y (p i) z → Orth y q z → i = t := by
              intro z hz q1 q2 q3
              rcases nb (fun v hv hv' => (other v hv hv').symm) hqc (p i) (hTM (mem_TS i2)) z hz (osy q1) q3 q2 with ⟨e, -⟩ | ⟨rfl, -⟩
              · exact absurd e (hr' i i2)
              · exact both' (osy q2) (osy q1)
            by_cases aT : a ∈ TS p (S.n + m)
            · by_cases bT : b ∈ TS p (S.n + m)
              · exact (loose_no I hi aT bT w1 w2 w3).elim
              · rcases other b hb' bT with rfl | rfl
                · exact withq a ha' w2 w1 (osy w3)
                · exact withr a ha' w2 w1 (osy w3)
            · rcases other a ha' aT with rfl | rfl
              · exact withq b hb' w1 w2 w3
              · exact withr b hb' w1 w2 w3
          rcases (leaf_read hf).symm with ⟨ht2, hf⟩ | ⟨-, -, hf⟩
          · obtain ⟨a, b, c, ab, -, -, ta, tb, -⟩ := two_false ht2
            exact ab ((lt a ta).trans (lt b tb).symm)
          · obtain ⟨-, -, h3, h3'⟩ := lastTwo_read hf
            rcases hU : bits 32 (loose S T) with _ | ⟨a, U⟩
            · exact fin hee (thirdL_read (h3 hU e he) (view_mem h ha I (by omega) hq' hee ht b2))
            · have at' : a = t := lt a (mb.1 (by rw [hU]; simp))
              subst at'
              rcases U with _ | ⟨b, U⟩
              · obtain ⟨i1, i2, -⟩ := (tb_loose I).1 (mb.1 (by rw [hU]; simp : a ∈ _))
                have hb : Nat.beq (Nat.land (pm e T.ps) (Nat.shiftLeft 1 a)) 0 = false := by
                  rw [beq0']
                  exact ⟨a, by rw [tb_land, pm_true hee I.ps i2 i1 b2, tb_one_shl]; simp⟩
                exact fin hee ((third_read (h3' a hU e he)).resolve_left fun hh => tf hh hb)
              · -- a second member would be the same ray again: the list of the bits has no repetition
                exact bits_nodup hl32 hU (lt b (mb.1 (by rw [hU]; simp))).symm
    -- which of the two rays comes first
    have hR' : M \ TS p (S.n + m) = {r, q} := by rw [hR, Set.pair_comm]
    have hqm : q ∈ M \ TS p (S.n + m) := by rw [hR]; simp
    have hrm : r ∈ M \ TS p (S.n + m) := by rw [hR]; simp
    by_cases hqc : Completes y (TS p (S.n + m)) q
    · by_cases hrc : Completes y (TS p (S.n + m)) r
      · rcases Bool.eq_false_or_eq_true (two (loose S T)) with ht2 | ht2
        rotate_left
        · obtain ⟨a, b, c, ab, ac, bc, ta, tb, tc⟩ := two_false ht2
          have adj2 : ∀ i, (loose S T).testBit i = true → Orth y q (p i) ∨ Orth y r (p i) := by
            intro i hi
            obtain ⟨i1, i2, -⟩ := (tb_loose I).1 hi
            obtain ⟨a, ha', b, hb', o1, o2, o3⟩ := hL.base (out_S I hL hTM i1 i2)
            have other : ∀ x ∈ M, x ∉ TS p (S.n + m) → x = q ∨ x = r := by
              intro x hx hx'
              have : x ∈ M \ TS p (S.n + m) := ⟨hx, hx'⟩
              rw [hR] at this; exact this
            by_cases aT : a ∈ TS p (S.n + m)
            · by_cases bT : b ∈ TS p (S.n + m)
              · exact (loose_no I hi aT bT o1 o2 o3).elim
              · rcases other b hb' bT with rfl | rfl
                exacts [Or.inl (osy o2), Or.inr (osy o2)]
            · rcases other a ha' aT with rfl | rfl
              exacts [Or.inl (osy o1), Or.inr (osy o1)]
          have Q : ∀ i j, i ≠ j → (loose S T).testBit i = true → (loose S T).testBit j = true → Orth y q (p i) → Orth y q (p j) → False :=
            fun i j hij ti tj o1 o2 => main q r hqr hR (Or.inl ⟨hqc, fun _ => ⟨i, j, Or.inl ⟨hij, ti, tj, o1, o2⟩⟩⟩)
          have R : ∀ i j, i ≠ j → (loose S T).testBit i = true → (loose S T).testBit j = true → Orth y r (p i) → Orth y r (p j) → False :=
            fun i j hij ti tj o1 o2 => main r q hqr.symm hR' (Or.inl ⟨hrc, fun _ => ⟨i, j, Or.inl ⟨hij, ti, tj, o1, o2⟩⟩⟩)
          rcases adj2 a ta with o1 | o1 <;> rcases adj2 b tb with o2 | o2 <;> rcases adj2 c tc with o3 | o3 <;> first
            | exact Q a b ab ta tb o1 o2 | exact Q a c ac ta tc o1 o3 | exact Q b c bc tb tc o2 o3
            | exact R a b ab ta tb o1 o2 | exact R a c ac ta tc o1 o3 | exact R b c bc tb tc o2 o3
        · exact main q r hqr hR (Or.inl ⟨hqc, fun _ => ⟨0, 0, Or.inr ht2⟩⟩)
      · exact main q r hqr hR (Or.inl ⟨hqc, fun hh => absurd hh hrc⟩)
    · by_cases hrc : Completes y (TS p (S.n + m)) r
      · exact main r q hqr.symm hR' (Or.inl ⟨hrc, fun hh => absurd hh hqc⟩)
      · by_cases hqu : q = u
        · exact main r q hqr.symm hR' (Or.inr ⟨hrc, hqc, fun e => hqr (hqu.trans e.symm)⟩)
        · exact main q r hqr hR (Or.inr ⟨hqc, hrc, hqu⟩)

end

end FiveMoreRays.Machine
