import EssentialBases.Rows

/-!
# From a family of bases to a pattern

`Has P c R`: the family `c` of bases has the pattern `P`.  `goal_of_none`: if the propositional problem of `P` has no solution,
a family without a choice (`¬Selectable c`) satisfies all equalities of a list in `P.G`.
-/

open TwelveInterior SixSearch SixResidual

namespace EssentialBases.Srch

/-! ### From a family of bases without a choice -/

/-- The vector `u` is the chosen ray number `s`. -/
def Match (n : ℕ) (R : ℕ → Vec) (u : Vec) (s : ℕ) : Prop :=
  (s < 15 ∧ s < n ∧ u = R s) ∨ (15 ≤ s ∧ s % 15 < n ∧ ∃ i : Fin 3, (i : ℕ) + 1 = s / 15 ∧ Pl i u ∧ dot u (R (s % 15)) = 0)

/-- The rays below `n` as pairs; above `n` something harmless. -/
noncomputable def pt (n : ℕ) (R : ℕ → Vec) (k : ℕ) : ℝ × ℝ := if k < n then norm2 (R k) else (1, 1)

section
variable {n C : ℕ} {R : ℕ → Vec} (hn : n ≤ 15) (hI : ∀ k < n, ∃ q : Fin 4, (q : ℕ) = oc C k ∧ InOct q (R k))
include hn hI

omit hn in
lemma twin_iff {x y : ℕ} (hx : x < n) (hy : y < n) (i : Fin 3) :
    (Same i (R x) (R y) ↔ sy C (i + 1) x y = true ∧ Eqv (pt n R) (i + 1) x y) ∧
      (Opp i (R x) (R y) ↔ sy C (i + 1) x y = false ∧ Eqv (pt n R) (i + 1) x y) := by
  obtain ⟨q, hq, hqx⟩ := hI x hx
  obtain ⟨r, hr, hry⟩ := hI y hy
  obtain ⟨nx, ox⟩ := oct_norm2 hqx
  obtain ⟨ny, oy⟩ := oct_norm2 hry
  have px : pt n R x = norm2 (R x) := ite_eq_left hx
  have py : pt n R y = norm2 (R y) := ite_eq_left hy
  have ex := vec_norm2 hqx.ne
  have ey := vec_norm2 hry.ne
  have a := same_iff_val nx ny i
  have b := opp_iff_val nx ny i
  rw [ox, oy, hq, hr] at a b
  have es : sy C (i + 1) x y = false ↔ ¬TwelveInterior.pos (oc C x) (i + 1) = TwelveInterior.pos (oc C y) (i + 1) := by
    rw [← Bool.not_eq_true, sy_iff]
  rw [sy_iff, es]
  unfold Eqv
  rw [px, py]
  constructor
  · rw [← a]
    constructor
    · intro h; rw [ex, ey] at h; exact h.smul (hqx.ne 0) (hry.ne 0)
    · intro h; rw [ex, ey]; intro j k hj hk
      have := h j k hj hk
      simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (R x 0 * R y 0) * this
  · rw [ne_eq] at b
    rw [← b]
    constructor
    · intro h; rw [ex, ey] at h; exact opp_smul2 (hqx.ne 0) (hry.ne 0) h
    · intro h; rw [ex, ey]
      unfold Opp dot at *
      simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (R x 0 * R y 0) * h

lemma match_ok {a : ℕ} {a' : Fin 3} (ha : (a' : ℕ) + 1 = a) {u v : Vec} {s t : ℕ} (hu : Match n R u s) (hv : Match n R v t)
    (ua : u a' ≠ 0) (va : v a' ≠ 0) (h : ∀ l ∈ iblk C a s t, ¬Lit N (Hold (pt n R)) l) :
    dot u v ≠ 0 ∧ ∀ i, i ≠ a' → ¬Opp i u v := by
  have lit : ∀ {v : ℕ} {A : Prop}, (v < N ∧ (Hold (pt n R) v ↔ A)) → A → Lit N (Hold (pt n R)) v :=
    fun hv hA => Or.inl ⟨hv.1, hv.2.2 hA⟩
  -- an interior ray and a plane ray
  have mixed : ∀ {u v : Vec} {s t : ℕ}, s < 15 → s < n → u = R s → 15 ≤ t → t % 15 < n →
      (∃ i : Fin 3, (i : ℕ) + 1 = t / 15 ∧ Pl i v ∧ dot v (R (t % 15)) = 0) → u a' ≠ 0 → v a' ≠ 0 →
      (∀ l ∈ (bif sy C (Nat.div t 15) s (Nat.mod t 15) then [aQ (Nat.div t 15) s (Nat.mod t 15)] else []),
        ¬Lit N (Hold (pt n R)) l) → dot u v ≠ 0 ∧ ∀ i, i ≠ a' → ¬Opp i u v := by
    rintro u v s t s15 hs rfl t15 ht ⟨i, hi, hp, h0⟩ ua va h
    have d0 : dot (R s) v ≠ 0 := by
      intro e
      have sm := same_of_dot hp (by rw [dot_comm]; exact e) h0
      obtain ⟨h1, h2⟩ := ((twin_iff hI hs ht i).1).1 sm
      have hi' : t / 15 = (i : ℕ) + 1 := hi.symm
      refine h (aQ (t / 15) s (t % 15)) ?_ (lit (hQ (by omega) s15 (by omega)) (by rw [hi']; exact h2))
      show _ ∈ (bif sy C (t / 15) s (t % 15) then [aQ (t / 15) s (t % 15)] else [])
      rw [hi', h1]; simp
    refine ⟨d0, fun l hl ho => ?_⟩
    have ia : i ≠ a' := by rintro rfl; exact va hp.1
    obtain ⟨j, k, h1, h2, h3, h4, hd⟩ := three i
    unfold Opp at ho
    rcases eq_or_ne l i with rfl | li
    · rw [hp.1, mul_zero] at ho; exact d0 ho
    · rw [hd, hp.1, mul_zero, zero_add] at ho
      have : R s a' * v a' = 0 := by
        rcases h4 a' with rfl | rfl | rfl <;> rcases h4 l with rfl | rfl | rfl <;>
          first | exact absurd rfl ia | exact absurd rfl li | exact absurd rfl hl | linarith
      exact mul_ne_zero ua va this
  rcases hu with ⟨s15, hs, eu⟩ | ⟨s15, hs, hu⟩ <;> rcases hv with ⟨t15, ht, ev⟩ | ⟨t15, ht, hv⟩
  · subst eu ev
    unfold iblk at h
    rw [blt_iff.2 s15, blt_iff.2 t15] at h
    simp only [cond_true] at h
    constructor
    · intro h0
      obtain ⟨q, hq, hqx⟩ := hI s hs
      obtain ⟨r, hr, hry⟩ := hI t ht
      obtain ⟨nx, ox⟩ := oct_norm2 hqx
      obtain ⟨ny, oy⟩ := oct_norm2 hry
      rw [vec_norm2 hqx.ne, vec_norm2 hry.ne] at h0
      have h0 := dot_smul2 (hqx.ne 0) (hry.ne 0) h0
      have hne := (perp_facts nx ny h0).1
      rw [ox, oy, hq, hr] at hne
      refine h (aP s t) ?_ (lit (hP s15 t15) (by
        unfold Perp; rw [show pt n R s = norm2 (R s) from ite_eq_left hs, show pt n R t = norm2 (R t) from ite_eq_left ht]
        exact h0))
      unfold blk
      rw [ne'_iff.2 hne]
      simp
    · intro i hi h0
      obtain ⟨h1, h2⟩ := ((twin_iff hI hs ht i).2).1 h0
      have hia : ne' ((i : ℕ) + 1) a = true := ne'_iff.2 (fun e => hi (Fin.ext (by omega)))
      refine h (aQ (i + 1) s t) ?_ (lit (hQ (by omega) s15 t15) h2)
      unfold blk
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceAdd, zero_add] at h1 hia ⊢ <;> rw [h1, hia] <;> simp
  · unfold iblk at h
    rw [blt_iff.2 s15, show Nat.blt t 15 = false by rw [← Bool.not_eq_true, blt_iff]; omega] at h
    exact mixed s15 hs eu t15 ht hv ua va h
  · unfold iblk at h
    rw [blt_iff.2 t15, show Nat.blt s 15 = false by rw [← Bool.not_eq_true, blt_iff]; omega] at h
    have := mixed t15 ht ev s15 hs hu va ua h
    exact ⟨by rw [dot_comm]; exact this.1, fun i hi ho => this.2 i hi (opp_symm ho)⟩
  · obtain ⟨i, hi, hp, h0⟩ := hu
    obtain ⟨j, hj, hq, h1⟩ := hv
    unfold iblk at h
    rw [show Nat.blt s 15 = false by rw [← Bool.not_eq_true, blt_iff]; omega,
      show Nat.blt t 15 = false by rw [← Bool.not_eq_true, blt_iff]; omega] at h
    change ∀ l ∈ (bif Nat.beq (s / 15) (t / 15) then [aQ (s / 15) (s % 15) (t % 15)] else []), _ at h
    have ia : i ≠ a' := by rintro rfl; exact ua hp.1
    have ja : j ≠ a' := by rintro rfl; exact va hq.1
    obtain ⟨k, m, k1, k2, k3, k4, hd⟩ := three a'
    rcases eq_or_ne i j with rfl | ij
    · have d0 : dot u v ≠ 0 := by
        intro e
        have o' : Opp i (R (s % 15)) (R (t % 15)) := by
          -- `u ⟂ R s`, `v ⟂ R t`, `u ⟂ v`
          exact opp_of hp h0 ((mate_iff hp hq e _).1 h1)
        obtain ⟨-, h2⟩ := ((twin_iff hI hs ht i).2).1 o'
        have e' : s / 15 = t / 15 := by omega
        refine h (aQ (s / 15) (s % 15) (t % 15)) (by rw [e', beq_of rfl]; simp)
          (lit (hQ (by omega) (by omega) (by omega)) (by rw [← hi]; exact h2))
      refine ⟨d0, fun l hl ho => ?_⟩
      unfold Opp at ho
      rcases eq_or_ne l i with rfl | li
      · rw [hp.1, zero_mul] at ho; exact d0 ho
      · rw [hd] at ho
        have : u a' * v a' = 0 := by
          rcases k4 i with rfl | rfl | rfl <;> rcases k4 l with rfl | rfl | rfl <;>
            first
            | exact absurd rfl ia
            | exact absurd rfl li
            | exact absurd rfl hl
            | (rw [hp.1] at ho; linarith)
        exact mul_ne_zero ua va this
    · have e : ∀ l, l ≠ a' → u l * v l = 0 := by
        intro l hl
        have : l = i ∨ l = j := by omega
        rcases this with rfl | rfl
        · rw [hp.1, zero_mul]
        · rw [hq.1, mul_zero]
      have hd' : dot u v = u a' * v a' := by rw [hd, e k k1, e m k2]; ring
      refine ⟨by rw [hd']; exact mul_ne_zero ua va, fun l hl ho => ?_⟩
      unfold Opp at ho
      rw [hd', e l hl] at ho
      exact mul_ne_zero ua va ho
end

lemma okR_get {a : ℕ} {bs : List (List ℕ × ℕ)} {ss : List ℕ} (h : okR a bs ss = true) :
    ss.length = bs.length ∧ ∀ i, i < bs.length → iok a (bs.getD i ([], 0)) (ss.getD i 0) = true := by
  induction bs generalizing ss with
  | nil => cases ss with
    | nil => simp
    | cons => simp [okR] at h
  | cons b bs ih => cases ss with
    | nil => simp [okR] at h
    | cons s ss =>
      simp only [okR, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2
      refine ⟨by simp [h1], fun i hi => ?_⟩
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using h2 i (by simpa using hi)

lemma mem_iblks {C a s l t : ℕ} {ts : List ℕ} (ht : t ∈ ts) (h : l ∈ iblk C a s t) : l ∈ iblks C a s ts := by
  induction ts with
  | nil => simp at ht
  | cons z ts ih =>
    rw [iblks, mem_app]
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [Or.inl h, Or.inr (ih ht)]

lemma mem_rowL {C a l : ℕ} {xs : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < xs.length)
    (h : l ∈ iblk C a (xs.getD i 0) (xs.getD j 0)) : l ∈ rowL C a xs := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons z xs ih =>
    rw [rowL, mem_app]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j < xs.length := by simpa using hj
    cases i with
    | zero =>
      refine Or.inl (mem_iblks (t := xs.getD j 0) ?_ (by simpa using h))
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
    | succ i => exact Or.inr (ih (i := i) (j := j) (by omega) hj' (by simpa using h))

/-- **The family `c` has the pattern `P`**; `R x` is the interior ray number `x`. -/
structure Has (P : Pt) {m : ℕ} (c : Fin m → Fin 3 → Vec) (R : ℕ → Vec) : Prop where
  n15 : P.n ≤ 15
  tail : ∀ k, P.n ≤ k → oc P.C k = 0
  len : P.B.length = m
  octs : ∀ k < P.n, ∃ q : Fin 4, (q : ℕ) = oc P.C k ∧ InOct q (R k)
  rays : ∀ k : Fin m, ∀ x ∈ (P.B.getD k ([], 0)).1, x < P.n ∧ ∃ j, c k j = R x
  orth : ∀ k : Fin m, ∀ x ∈ (P.B.getD k ([], 0)).1, ∀ y ∈ (P.B.getD k ([], 0)).1, x ≠ y → dot (R x) (R y) = 0
  side : ∀ k : Fin m, (P.B.getD k ([], 0)).2 ≠ 0 → ∃ i : Fin 3, (i : ℕ) + 1 = (P.B.getD k ([], 0)).2 ∧
    ∃ j, Pl i (c k j) ∧ ∀ x ∈ (P.B.getD k ([], 0)).1, dot (c k j) (R x) = 0

lemma Has.fact {P : Pt} {m : ℕ} {c : Fin m → Fin 3 → Vec} {R : ℕ → Vec} (h : Has P c R) (k : ℕ) :
    Nz (pt P.n R k) ∧ TwelveInterior.oct (pt P.n R k) = oc P.C k := by
  by_cases hk : k < P.n
  · obtain ⟨q, hq, h⟩ := h.octs k hk
    rw [show pt P.n R k = norm2 (R k) from ite_eq_left hk, ← hq]; exact oct_norm2 h
  · rw [h.tail k (not_lt.1 hk), pt, ite_eq_right hk]
    exact ⟨⟨one_ne_zero, one_ne_zero⟩, by simp [TwelveInterior.oct]⟩

/-- Right angles of a base, for the pairs of numbers. -/
lemma Has.perp {P : Pt} {m : ℕ} {c : Fin m → Fin 3 → Vec} {R : ℕ → Vec} (h : Has P c R) (k : Fin m) {x y : ℕ}
    (hx : x ∈ (P.B.getD k ([], 0)).1) (hy : y ∈ (P.B.getD k ([], 0)).1) (hxy : x ≠ y) : Perp (pt P.n R) x y := by
  have h0 := h.orth k x hx y hy hxy
  have xn := (h.rays k x hx).1; have yn := (h.rays k y hy).1
  obtain ⟨q, -, hqx⟩ := h.octs x xn
  obtain ⟨r, -, hry⟩ := h.octs y yn
  rw [vec_norm2 hqx.ne, vec_norm2 hry.ne] at h0
  unfold Perp
  rw [show pt P.n R x = norm2 (R x) from ite_eq_left xn, show pt P.n R y = norm2 (R y) from ite_eq_left yn]
  exact dot_smul2 (hqx.ne 0) (hry.ne 0) h0

/-- **A family of the pattern `P` without a choice satisfies all equalities of some list in `G`**, if there is no `W P`. -/
theorem goal_of_none {P : Pt} (none : ∀ p, ¬W P p) {m : ℕ} {c : Fin m → Fin 3 → Vec} {R : ℕ → Vec} (h : Has P c R)
    (hc : ¬Selectable c) : ∃ g ∈ P.G, ∀ t ∈ g, Eqv (pt P.n R) t.1 t.2.1 t.2.2 := by
  by_contra hg
  push Not at hg
  have hI := h.octs
  have fact := h.fact
  have idx : ∀ b ∈ P.B, ∃ k : Fin m, P.B.getD k ([], 0) = b := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨⟨i, by rw [← h.len]; exact hi⟩, List.getD_eq_getElem _ _ hi⟩
  refine none (pt P.n R) ⟨fun k => (fact k).1, fun k => (fact k).2, ?_, ?_, ?_, hg⟩
  · intro b hb x hx y hy hxy
    obtain ⟨k, rfl⟩ := idx b hb
    exact h.perp k hx hy hxy
  · intro b hb h0 x hx y hy
    obtain ⟨k, rfl⟩ := idx b hb
    obtain ⟨i, hi, j, hp, hj⟩ := h.side k h0
    rw [← hi]
    exact (((twin_iff hI (h.rays k x hx).1 (h.rays k y hy).1 i).1).1 (same_of_dot hp (hj x hx) (hj y hy))).2
  · intro a ss ha hok
    by_contra hno
    push Not at hno
    obtain ⟨a', ha'⟩ := fin_label (is3_iff.1 ha)
    obtain ⟨hl, hs⟩ := okR_get hok
    apply hc
    have pick : ∀ k : Fin m, ∃ j, Match P.n R (c k j) (ss.getD k 0) ∧ c k j a' ≠ 0 := by
      intro k
      have e := hs k (by rw [h.len]; exact k.2)
      unfold iok at e
      by_cases h15 : ss.getD k 0 < 15
      · rw [blt_iff.2 h15] at e
        obtain ⟨hx, j, hj⟩ := h.rays k _ (mem_iff.1 e)
        refine ⟨j, Or.inl ⟨h15, hx, hj⟩, ?_⟩
        obtain ⟨q, -, hq⟩ := hI _ hx
        rw [hj]; exact hq.ne a'
      · rw [show Nat.blt (ss.getD k 0) 15 = false by rw [← Bool.not_eq_true, blt_iff]; exact h15] at e
        change (ne' (ss.getD k 0 / 15) a && Nat.beq (ss.getD k 0 / 15) (P.B.getD k ([], 0)).2 &&
          mem (ss.getD k 0 % 15) (P.B.getD k ([], 0)).1) = true at e
        rw [Bool.and_eq_true, Bool.and_eq_true, ne'_iff, Nat.beq_eq, mem_iff] at e
        obtain ⟨⟨e1, e2⟩, e3⟩ := e
        obtain ⟨i, hi, j, hp, hj⟩ := h.side k (by omega)
        refine ⟨j, Or.inr ⟨by omega, (h.rays k _ e3).1, i, by omega, hp, hj _ e3⟩, hp.2 a' ?_⟩
        rintro rfl; omega
    choose f hf fa using pick
    refine ⟨a', f, fa, fun k l => ?_⟩
    have go : ∀ k l : Fin m, k < l → dot (c k (f k)) (c l (f l)) ≠ 0 ∧ ∀ i, i ≠ a' → ¬Opp i (c k (f k)) (c l (f l)) :=
      fun k l hkl => match_ok h.n15 hI ha' (hf k) (hf l) (fa k) (fa l) fun q hq =>
        hno q (mem_rowL (show (k : ℕ) < l from hkl) (by rw [hl, h.len]; exact l.2) hq)
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact go k l hkl
    · exact self_ok (fa k)
    · have := go l k hkl
      exact ⟨by rw [dot_comm]; exact this.1, fun i hi ho => this.2 i hi (opp_symm ho)⟩

end EssentialBases.Srch
