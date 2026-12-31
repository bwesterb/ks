import FiveLabels.Five

/-! # Six labels are impossible if labels 1 and 3 have only rational turns (081d, sections 1 to 3) -/

namespace FiveLabels

open FiveClasses

variable {V : Type}

namespace Par8
variable {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par8 R l c2 c3)
include P

theorem U_e {u n : V} (hu : P.A u) (un : R u n) : P.t n = 1 ∨ P.C n := by
  have := P.rule un; have := P.range n
  parts; grind

/-- **Rule 1** of 081d, section 1: the neighbours of a ray of label 1 have one label `k` with one odd coordinate and
one label `2k` with two, and both occur. -/
theorem rule1 (T : Tight R) (uniq : ∀ v p q n, R v p → R v q → R p q → R v n → R p n → n = q)
    (turn1 : ∀ v y z, R v y → R v z → y ≠ z → ¬R y z → l v = 1 → l y * l z = c2) {u : V} (hu : l u = 1) :
    ∃ k, (∀ n, R u n → (P.t n = 1 ∧ l n = k) ∨ (P.C n ∧ l n = c2 * k)) ∧ (∃ n, R u n ∧ P.t n = 1 ∧ l n = k) ∧
      ∃ n, R u n ∧ P.C n ∧ l n = c2 * k := by
  have hA : P.A u := ⟨P.one u hu, P.one8 u hu⟩
  obtain ⟨y, z, uy, uz, yz⟩ := T.base u
  have m : l y = l z := by
    apply eq_of_mul; rw [P.base y z u yz (P.symm _ _ uy) (P.symm _ _ uz), hu]
  obtain ⟨n, un, ny, nz, nyn⟩ := P.outside T uniq uy uz yz
  have out : ∀ n, R u n → n ≠ y → n ≠ z → l n = c2 * l y := by
    intro n un ny nz
    rw [mul_comm, ← mul_eq_iff]
    exact turn1 u y n uy un (Ne.symm ny) (fun k => nz (uniq u y z n uy uz yz un k)) hu
  have ln := out n un ny nz
  have dn := P.dbl y n ln
  have all : ∀ n, R u n → l n = l y ∨ l n = c2 * l y := by
    intro n un
    by_cases h : n = y
    · exact Or.inl (by rw [h])
    by_cases h' : n = z
    · exact Or.inl (by rw [h', m])
    exact Or.inr (out n un h h')
  have pe : ∀ {x y : V}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := fun h => P.part_eq h
  rcases P.U_e hA uy with ty | ty
  · have cn := (P.U_e hA un).resolve_left (by omega)
    refine ⟨l y, fun x ux => ?_, ⟨y, uy, ty, rfl⟩, n, un, cn, ln⟩
    rcases all x ux with h | h
    · exact Or.inl ⟨by rw [(pe h).1, ty], h⟩
    · have := pe (h.trans ln.symm)
      exact Or.inr ⟨by parts; grind, h⟩
  · have tn := (P.U_e hA un).resolve_right (fun h => dn.1 ty.1 h.1)
    have ly : l y = c2 * l n := by rw [ln, mul_cancel]
    refine ⟨l n, fun x ux => ?_, ⟨n, un, tn, rfl⟩, y, uy, ty, ly⟩
    rcases all x ux with h | h
    · have := pe h
      exact Or.inr ⟨by parts; grind, h.trans ly⟩
    · have := h.trans ln.symm
      exact Or.inl ⟨by rw [(pe this).1, tn], this⟩

/-- **Rule 2** of 081d, section 1: the neighbours of a ray of label 3 have only its two mate labels `c`, `3c`. -/
theorem rule2 (T : Tight R) (uniq : ∀ v p q n, R v p → R v q → R p q → R v n → R p n → n = q)
    (turn3 : ∀ v y z, R v y → R v z → y ≠ z → ¬R y z → l v = c3 → l y * l z = 1 ∨ l y * l z = c3) {u : V} (hu : l u = c3) :
    ∃ c, (∀ n, R u n → (P.C n ∧ l n = c) ∨ (P.D n ∧ l n = c3 * c)) ∧ (∃ n, R u n ∧ P.C n ∧ l n = c) := by
  obtain ⟨y, z, uy, uz, yz, hy, hz⟩ := P.baseW T (P.three u hu)
  have m : l z = c3 * l y := by
    rw [mul_comm, ← mul_eq_iff, P.base y z u yz (P.symm _ _ uy) (P.symm _ _ uz), hu]
  have pe : ∀ {x y : V}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := fun h => P.part_eq h
  refine ⟨l y, fun n un => ?_, y, uy, hy, rfl⟩
  have key : l n = l y ∨ l n = l z := by
    by_cases h : n = y
    · exact Or.inl (by rw [h])
    by_cases h' : n = z
    · exact Or.inr (by rw [h'])
    rcases turn3 u y n uy un (Ne.symm h) (fun k => h' (uniq u y z n uy uz yz un k)) hu with k | k
    · exact Or.inl (eq_of_mul k).symm
    · right; rw [m, mul_comm]; exact mul_eq_iff.1 k
  rcases key with h | h
  · have := pe h; exact Or.inl ⟨by parts; grind, h⟩
  · have := pe h; exact Or.inr ⟨by parts; grind, h.trans m⟩

theorem DD (T : Tight R) {v w : V} (vw : R v w) (hv : P.D v) (e : l v = l w) : False := by
  obtain ⟨u, -, -, -, -, -, hu, -⟩ := P.exWCD T.nocol 0
  exact P.dw v w u u vw hv.1 hv.2 hu hu (by rw [e, self_mul, self_mul])

/-- 081d, section 2: the case in which 1 is the only label with one odd coordinate. -/
theorem six_one [DecidableEq G] (T : Tight R) (L : Finset G) (hL : ∀ v, l v ∈ L) (h6 : L.card ≤ 6)
    (h3 : ∃ v, l v = c3)
    (r1 : ∀ u, l u = 1 → ∃ k, (∀ n, R u n → (P.t n = 1 ∧ l n = k) ∨ (P.C n ∧ l n = c2 * k)) ∧ (∃ n, R u n ∧ P.t n = 1 ∧ l n = k) ∧
      ∃ n, R u n ∧ P.C n ∧ l n = c2 * k)
    (r2 : ∀ u, l u = c3 → ∃ c, (∀ n, R u n → (P.C n ∧ l n = c) ∨ (P.D n ∧ l n = c3 * c)) ∧ (∃ n, R u n ∧ P.C n ∧ l n = c))
    (U1 : ∀ v, P.t v = 1 → l v = 1) : False := by
  have hn := T.nocol
  have noB : ∀ v, ¬P.B v := fun v hv => by have := P.one8 v (U1 v hv.1); parts; grind
  have pe : ∀ {x y : V}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := fun h => P.part_eq h
  -- two D rays at a right angle
  obtain ⟨r, s, rs, hr, hs⟩ : ∃ r s, R r s ∧ P.D r ∧ P.D s := by
    by_contra h
    push Not at h
    obtain ⟨q, -, -, hq, -⟩ := P.edgeBD hn (fun v w a b c => h v w a b c) 0
    exact noB q hq
  obtain ⟨a, x, ax, ar, xr, ha, hx⟩ := (P.baseD T hr).resolve_right (fun ⟨x, _, _, _, _, h, _⟩ => noB x h)
  obtain ⟨b, y, yb, bs, ys, hb, hy⟩ := (P.baseD T hs).resolve_right (fun ⟨x, _, _, _, _, h, _⟩ => noB x h)
  have lr := P.base _ _ _ ax ar xr
  have ls := P.base _ _ _ yb bs ys
  have xy : l x ≠ l y := by
    intro h
    refine P.dw r s a b rs hr.1 hr.2 ha hb ?_
    rw [← lr, ← ls, h, mul_mul_mul_comm, self_mul, mul_one]
  have rs' : l r ≠ l s := fun h => P.DD T rs hr h
  obtain ⟨p, hp⟩ := P.exA hn
  obtain ⟨u, hu⟩ := h3
  have tu := P.three u hu
  have e : ({l p, l r, l s, l x, l y, l u} : Finset G) = L := by
    parts
    have n : ∀ {x y : V}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := pe
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hL _
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      · intro h; have := n h; grind
      · exact ⟨xy, fun h => by have := n h; grind⟩
      · exact ⟨fun h => by have := n h; grind, fun h => by have := n h; grind, fun h => by have := n h; grind⟩
      · exact ⟨rs', fun h => by have := n h; grind, fun h => by have := n h; grind, fun h => by have := n h; grind⟩
      · exact ⟨fun h => by have := n h; grind, fun h => by have := n h; grind, fun h => by have := n h; grind,
          fun h => by have := n h; grind, fun h => by have := n h; grind⟩
  have W3 : ∀ v, P.W v → l v = c3 := by
    intro v hv
    have := hL v
    rw [← e] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h | h
    all_goals first | exact h.trans hu | (have := pe h; exfalso; parts; grind)
  -- V neighbours of a U ray have label 2
  have n2 : ∀ u v, R u v → P.t u = 1 → P.t v = 2 → l v = c2 := by
    intro u v uv tu tv
    obtain ⟨k, k1, ⟨m, um, tm, lm⟩, -⟩ := r1 u (U1 u tu)
    rcases k1 v uv with h | h
    · omega
    · rw [h.2, ← lm, U1 m tm, mul_one]
  let M : V → Prop := fun v => ∃ n, R v n ∧ l n = c2
  have hM : ∀ v w, R v w → P.W v → ¬M v → l w ≠ c2 ∧ ¬(P.D w ∧ l w = c2 * c3) := by
    intro v w vw hv hm
    obtain ⟨c, k1, n, vn, hn, ln⟩ := r2 v (W3 v hv)
    refine ⟨fun h => hm ⟨w, vw, h⟩, fun ⟨h, h'⟩ => ?_⟩
    rcases k1 w vw with k | k
    · parts; grind
    · refine hm ⟨n, vn, ?_⟩
      rw [ln]
      have := k.2.symm.trans (h'.trans (mul_comm _ _))
      exact mul_left_cancel this
  have hM' : ∀ u v w, R u v → R u w → R v w → P.W u → P.C v → P.D w → M u → l v = c2 ∧ l w = c2 * c3 := by
    intro u v w uv uw vw hu hv hw ⟨n, un, ln⟩
    obtain ⟨c, k1, -⟩ := r2 u (W3 u hu)
    have hc : c = c2 := by
      rcases k1 n un with k | k
      · exact k.2.symm.trans ln
      · have := P.two8 n ln; parts; grind
    subst hc
    have a1 := k1 v uv; have a2 := k1 w uw
    constructor
    · parts; grind
    · rw [mul_comm]; parts; grind
  clear_value M
  clear r1 r2 hL h6 e pe lr ls xy rs' hu W3 ar ax xr ys yb bs rs hr hs ha hb hx hy
  refine P.meet8 hn {v | (P.W v ∧ ¬M v) ∨ (P.A v ∧ P.i v = 0) ∨ (P.D v ∧ l v = c2 * c3 ∧ P.i v = 0) ∨
    ((P.C v ∧ l v = c2 ∨ P.D v ∧ l v = c2 * c3) ∧ P.i v ≠ 0 ∧ P.s v = true)} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have r := P.rule vw
    have a := hM v w vw; have b := hM w v (P.symm _ _ vw)
    have d := P.DD T vw
    simp only [Set.mem_ofPred_eq] at hv hw
    parts; grind
  · intro u v w uv uw vw hu hv hw
    have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
    simp only [Set.mem_ofPred_eq]
    parts; grind
  · intro u v w uv uw vw hu hv hw
    exact (noB v hv).elim
  · intro u v w uv uw vw hu hv hw
    have r := P.rule uv; have r' := P.rule uw; have r2 := P.rule vw
    have a := n2 u v uv; have b := n2 u w uw
    simp only [Set.mem_ofPred_eq]
    parts; grind
  · intro u v w uv uw vw hu hv hw
    exact (noB u hu).elim
  · intro u v w uv uw vw hu hv hw
    have r2 := P.rule vw
    have a := hM' u v w uv uw vw hu hv hw
    simp only [Set.mem_ofPred_eq]
    parts; grind

/-- 081d, section 3, two D labels. -/
theorem six_D (T : Tight R) {h c d f : G} (hq : h ≠ 1) (A1 : ∀ x, P.A x → l x = 1) (Bl : ∀ x, P.B x → l x = h)
    (C1 : ∀ x, P.C x → l x = c) (Dl : ∀ x, P.D x → l x = d ∨ l x = f) (W3 : ∀ x, P.W x → l x = c3) (hd : c3 * c = d)
    (r1 : ∀ u, l u = 1 → ∃ k, (∀ n, R u n → (P.t n = 1 ∧ l n = k) ∨ (P.C n ∧ l n = c2 * k)) ∧ (∃ n, R u n ∧ P.t n = 1 ∧ l n = k) ∧
      ∃ n, R u n ∧ P.C n ∧ l n = c2 * k) : False := by
  have hn := T.nocol
  have Ul : ∀ x, P.t x = 1 → l x = 1 ∨ l x = h := by
    intro x hx
    cases e : P.e x
    exacts [Or.inr (Bl x ⟨hx, e⟩), Or.inl (A1 x ⟨hx, e⟩)]
  choose! k k1 k2 k3 using r1
  have k2' : ∀ a, l a = 1 → k a = 1 ∨ k a = h := by
    intro a ha
    obtain ⟨n, -, tn, ln⟩ := k2 a ha
    rw [← ln]; exact Ul n tn
  have hc2 : c2 * h ≠ c2 := fun e => hq (mul_eq_left.1 e)
  obtain ⟨p, hp⟩ := P.exA hn
  replace hp := A1 p hp
  -- in a BDD base one label is `d`, in a WCD base it is `d`
  have bdd : ∀ a b c, R a b → R a c → R b c → P.B a → P.D b → P.D c → l b = d ∨ l c = d := by
    intro a b c ab ac bc ha hb hc
    rcases Dl b hb with m | m
    · exact Or.inl m
    rcases Dl c hc with m' | m'
    · exact Or.inr m'
    exact (P.DD T bc hb (m.trans m'.symm)).elim
  have wcd : ∀ a b c, R a b → R a c → R b c → P.W a → P.C b → P.D c → l c = d := by
    intro a b c ab ac bc ha hb hc
    rw [← P.base _ _ _ ab ac bc, W3 a ha, C1 b hb, hd]
  have kk : ∀ a, l a = 1 → c = c2 * k a := by
    intro a ha
    obtain ⟨n, -, hn, ln⟩ := k3 a ha
    rw [← ln, C1 n hn]
  rcases k2' p hp with kp | kp
  · -- c = 2
    have cv : c = c2 := by rw [kk p hp, kp, mul_one]
    have ka : ∀ a, l a = 1 → k a = 1 := fun a ha => by
      have := kk a ha; rw [cv] at this; exact mul_eq_left.1 this.symm
    have noAB : ∀ a b, R a b → P.A a → ¬P.B b := by
      intro a b ab ha hb
      rcases k1 a (A1 a ha) b ab with m | m
      · exact hq (by rw [← Bl b hb, m.2, ka a (A1 a ha)])
      · parts; grind
    refine P.meet8 hn {v | (P.A v ∧ P.i v = 0) ∨ (P.D v ∧ l v = d ∧ P.i v = 0) ∨ (P.t v = 2 ∧ P.i v ≠ 0 ∧ P.s v = true)}
      ?_ ?_ ?_ ?_ ?_ ?_
    · rintro v hv w hw vw
      have r := P.rule vw
      have d := P.DD T vw
      simp only [Set.mem_ofPred_eq] at hv hw
      parts; grind
    · intro u v w uv uw vw hu hv hw
      have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      exact (noAB u v uv hu hv).elim
    · intro u v w uv uw vw hu hv hw
      have r := P.rule uv; have r' := P.rule uw; have r2 := P.rule vw
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      have r2 := P.rule vw
      have a := bdd u v w uv uw vw hu hv hw
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      have r2 := P.rule vw
      have a := wcd u v w uv uw vw hu hv hw
      simp only [Set.mem_ofPred_eq]
      parts; grind
  · -- c = 2 h
    have cv : c = c2 * h := by rw [kk p hp, kp]
    have ka : ∀ a, l a = 1 → k a = h := fun a ha => by
      have := kk a ha; rw [cv] at this; exact (mul_left_cancel this).symm
    have noAA : ∀ a b, R a b → P.A a → ¬P.A b := by
      intro a b ab ha hb
      rcases k1 a (A1 a ha) b ab with m | m
      · exact hq (by rw [← ka a (A1 a ha), ← m.2, A1 b hb])
      · parts; grind
    refine P.meet8 hn {v | P.A v ∨ (P.D v ∧ l v = d)} ?_ ?_ ?_ ?_ ?_ ?_
    · rintro v hv w hw vw
      have r := P.rule vw
      have d := P.DD T vw
      have a := noAA v w vw
      simp only [Set.mem_ofPred_eq] at hv hw
      parts; grind
    · intro u v w uv uw vw hu hv hw
      exact Or.inl (Or.inl hu)
    · intro u v w uv uw vw hu hv hw
      exact Or.inl (Or.inl hu)
    · intro u v w uv uw vw hu hv hw
      exact Or.inl (Or.inl hu)
    · intro u v w uv uw vw hu hv hw
      rcases bdd u v w uv uw vw hu hv hw with a | a
      · exact Or.inr (Or.inl (Or.inr ⟨hv, a⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hw, a⟩))
    · intro u v w uv uw vw hu hv hw
      exact Or.inr (Or.inr (Or.inr ⟨hw, wcd u v w uv uw vw hu hv hw⟩))

/-- 081d, section 3, two C labels. -/
theorem six_C (T : Tight R) {h c d : G} (hq : h ≠ 1) (A1 : ∀ x, P.A x → l x = 1) (Bl : ∀ x, P.B x → l x = h)
    (D1 : ∀ x, P.D x → l x = d) (W3 : ∀ x, P.W x → l x = c3) (hd : c3 * c = d)
    (r1 : ∀ u, l u = 1 → ∃ k, (∀ n, R u n → (P.t n = 1 ∧ l n = k) ∨ (P.C n ∧ l n = c2 * k)) ∧ (∃ n, R u n ∧ P.t n = 1 ∧ l n = k) ∧
      ∃ n, R u n ∧ P.C n ∧ l n = c2 * k)
    (r2 : ∀ u, l u = c3 → ∃ c, (∀ n, R u n → (P.C n ∧ l n = c) ∨ (P.D n ∧ l n = c3 * c)) ∧ (∃ n, R u n ∧ P.C n ∧ l n = c)) :
    False := by
  have hn := T.nocol
  have Ul : ∀ x, P.t x = 1 → l x = 1 ∨ l x = h := by
    intro x hx
    cases e : P.e x
    exacts [Or.inr (Bl x ⟨hx, e⟩), Or.inl (A1 x ⟨hx, e⟩)]
  choose! k k1 k2 k3 using r1
  have k2' : ∀ a, l a = 1 → k a = 1 ∨ k a = h := by
    intro a ha
    obtain ⟨n, -, tn, ln⟩ := k2 a ha
    rw [← ln]; exact Ul n tn
  have hc2 : c2 * h ≠ c2 := fun e => hq (mul_eq_left.1 e)
  have noBDD : ∀ a b c, R a b → R a c → R b c → P.B a → P.D b → P.D c → False := fun a b c ab ac bc ha hb hc =>
    P.DD T bc hb ((D1 b hb).trans (D1 c hc).symm)
  have wcd : ∀ a b z, R a b → R a z → R b z → P.W a → P.C b → P.D z → l b = c := by
    intro a b c ab ac bc ha hb hc
    have := P.base _ _ _ ab ac bc
    rw [W3 a ha, D1 _ hc, ← hd] at this
    exact mul_left_cancel this
  -- group II: `k = h`
  let N : V → Prop := fun a => P.A a ∧ k a = h
  have n1 : ∀ a b, R a b → N a → ¬P.A b ∧ l b ≠ c2 := by
    intro a b ab ⟨ha, ka⟩
    have m := k1 a (A1 a ha) b ab
    rw [ka] at m
    refine ⟨fun hb => ?_, fun lb => ?_⟩
    · have := A1 b hb; parts; grind
    · have := P.two b lb; parts; grind
  have n2 : ∀ a b, R a b → P.A a → ¬N a → ¬P.B b ∧ (P.C b → l b = c2) := by
    intro a b ab ha na
    have m := k1 a (A1 a ha) b ab
    rw [(k2' a (A1 a ha)).resolve_right (fun k => na ⟨ha, k⟩), mul_one] at m
    refine ⟨fun hb => ?_, fun lb => ?_⟩
    · have := Bl b hb; parts; grind
    · parts; grind
  have NA : ∀ a, N a → P.A a := fun a h => h.1
  clear_value N
  by_cases cv : c = c2
  · refine P.meet8 hn {v | N v ∨ (P.A v ∧ P.i v = 0) ∨ (P.D v ∧ P.i v = 0) ∨
      ((P.D v ∨ P.C v ∧ l v = c2) ∧ P.i v ≠ 0 ∧ P.s v = true)} ?_ ?_ ?_ ?_ ?_ ?_
    · rintro v hv w hw vw
      have r := P.rule vw
      have d : P.D v → P.D w → False := fun a b => P.DD T vw a ((D1 v a).trans (D1 w b).symm)
      have a := n1 v w vw; have b := n1 w v (P.symm _ _ vw)
      have a' := NA v; have b' := NA w
      simp only [Set.mem_ofPred_eq] at hv hw
      parts; grind
    · intro u v w uv uw vw hu hv hw
      have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      by_cases nu : N u
      · exact Or.inl (Or.inl nu)
      · exact ((n2 u v uv hu nu).1 hv).elim
    · intro u v w uv uw vw hu hv hw
      by_cases nu : N u
      · exact Or.inl (Or.inl nu)
      have a := (n2 u v uv hu nu).2 hv; have b := (n2 u w uw hu nu).2 hw
      have r := P.rule uv; have r' := P.rule uw; have r2 := P.rule vw
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      exact (noBDD u v w uv uw vw hu hv hw).elim
    · intro u v w uv uw vw hu hv hw
      have r2 := P.rule vw
      have a := (wcd u v w uv uw vw hu hv hw).trans cv
      simp only [Set.mem_ofPred_eq]
      parts; grind
  · have w2 : ∀ a b, R a b → P.W a → l b ≠ c2 := by
      intro a b ab ha lb
      obtain ⟨c, m1, -⟩ := r2 a (W3 a ha)
      obtain ⟨x, y, ax, ay, xy, hx, hy⟩ := P.baseW T ha
      have lx := wcd a x y ax ay xy ha hx hy
      have e2 := P.two8 b lb; have t2 := P.two b lb
      have mx := m1 x ax; have mb := m1 b ab
      parts; grind
    refine P.meet8 hn {v | N v ∨ (P.A v ∧ P.i v = 0) ∨ P.W v ∨ (P.C v ∧ l v = c2 ∧ P.i v ≠ 0 ∧ P.s v = true)} ?_ ?_ ?_ ?_ ?_ ?_
    · rintro v hv w hw vw
      have r := P.rule vw
      have a := n1 v w vw; have b := n1 w v (P.symm _ _ vw)
      have c := w2 v w vw; have d := w2 w v (P.symm _ _ vw)
      have a' := NA v; have b' := NA w
      simp only [Set.mem_ofPred_eq] at hv hw
      parts; grind
    · intro u v w uv uw vw hu hv hw
      have m := P.idx 0 uv uw vw hu.1 hv.1 hw.1
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      by_cases nu : N u
      · exact Or.inl (Or.inl nu)
      · exact ((n2 u v uv hu nu).1 hv).elim
    · intro u v w uv uw vw hu hv hw
      by_cases nu : N u
      · exact Or.inl (Or.inl nu)
      have a := (n2 u v uv hu nu).2 hv; have b := (n2 u w uw hu nu).2 hw
      have r := P.rule uv; have r' := P.rule uw; have r2 := P.rule vw
      simp only [Set.mem_ofPred_eq]
      parts; grind
    · intro u v w uv uw vw hu hv hw
      exact (noBDD u v w uv uw vw hu hv hw).elim
    · intro u v w uv uw vw hu hv hw
      exact Or.inl (Or.inr (Or.inr (Or.inl hu)))

/-- 081d, section 3: a second label with one odd coordinate. -/
theorem six_two [DecidableEq G] (T : Tight R) (L : Finset G) (hL : ∀ v, l v ∈ L) (h6 : L.card = 6) (used : ∀ g ∈ L, ∃ v, l v = g)
    (h1 : ∃ v, l v = 1) (h3 : ∃ v, l v = c3)
    (r1 : ∀ u, l u = 1 → ∃ k, (∀ n, R u n → (P.t n = 1 ∧ l n = k) ∨ (P.C n ∧ l n = c2 * k)) ∧ (∃ n, R u n ∧ P.t n = 1 ∧ l n = k) ∧
      ∃ n, R u n ∧ P.C n ∧ l n = c2 * k)
    (r2 : ∀ u, l u = c3 → ∃ c, (∀ n, R u n → (P.C n ∧ l n = c) ∨ (P.D n ∧ l n = c3 * c)) ∧ (∃ n, R u n ∧ P.C n ∧ l n = c))
    {q : V} (tq : P.t q = 1) (hq : l q ≠ 1) : False := by
  have hn := T.nocol
  have pe : ∀ {x y : V}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := fun h => P.part_eq h
  obtain ⟨p, hp⟩ := h1
  obtain ⟨u, hu⟩ := h3
  have tp := P.one p hp
  have tu := P.three u hu
  obtain ⟨v, w, uv, uw, vw, hv, hw⟩ := P.baseW T tu
  have lw := P.base _ _ _ uv uw vw
  have five : ({l p, l q, l u, l v, l w} : Finset G).card = 5 := by
    parts
    have n : ∀ {x y : V}, l x = l y → P.t x = P.t y ∧ P.e x = P.e y := pe
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · intro h; have := n h; grind
    · exact ⟨fun h => by have := n h; grind, fun h => by have := n h; grind⟩
    · exact ⟨fun h => by have := n h; grind, fun h => by have := n h; grind, fun h => by have := n h; grind⟩
    · exact ⟨fun h => hq (h.symm.trans hp), fun h => by have := n h; grind, fun h => by have := n h; grind,
        fun h => by have := n h; grind⟩
  obtain ⟨g, hg⟩ : ∃ g, L \ {l p, l q, l u, l v, l w} = {g} := by
    rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset, h6, five]
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact hL _
  have gL : g ∈ L \ {l p, l q, l u, l v, l w} := by rw [hg]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at gL
  obtain ⟨gL, g1, g2, g3, g4, g5⟩ := gL
  obtain ⟨o, rfl⟩ := used g gL
  have mem : ∀ x, l x = l p ∨ l x = l q ∨ l x = l u ∨ l x = l v ∨ l x = l w ∨ l x = l o := by
    intro x
    by_cases h : l x ∈ ({l p, l q, l u, l v, l w} : Finset G)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    · have : l x ∈ L \ {l p, l q, l u, l v, l w} := Finset.mem_sdiff.2 ⟨hL x, h⟩
      rw [hg, Finset.mem_singleton] at this; tauto
  clear hg five used
  have lpA : P.A p := ⟨tp, P.one8 p hp⟩
  -- the label of a ray, by its part, when `o` is not in that part
  have cW : (¬P.W o) → ∀ x, P.W x → l x = c3 := by
    intro ho x hx
    rcases mem x with h | h | h | h | h | h
    all_goals first | exact h.trans hu | (have := pe h; exfalso; parts; grind)
  have cC : (¬P.C o) → ∀ x, P.C x → l x = l v := by
    intro ho x hx
    rcases mem x with h | h | h | h | h | h
    all_goals first | exact h | (have := pe h; exfalso; parts; grind)
  have cD : (¬P.D o) → ∀ x, P.D x → l x = l w := by
    intro ho x hx
    rcases mem x with h | h | h | h | h | h
    all_goals first | exact h | (have := pe h; exfalso; parts; grind)
  have cU : P.t o ≠ 1 → ∀ x, P.t x = 1 → l x = 1 ∨ l x = l q := by
    intro ho x hx
    rcases mem x with h | h | h | h | h | h
    all_goals first | exact Or.inl (h.trans hp) | exact Or.inr h | (have := pe h; exfalso; parts; grind)
  -- the 1, h, h base
  by_cases oU : P.t o = 1
  · ---- three U labels
    have oC : ¬P.C o := by parts; grind
    have oD : ¬P.D o := by parts; grind
    have key : ∀ x, P.t x = 1 → l x ≠ 1 → l v = c2 * l x := by
      intro x tx hx
      obtain ⟨y, z, xy, xz, yz⟩ := T.base x
      have b1 := P.base _ _ _ yz (P.symm _ _ xy) (P.symm _ _ xz)
      have b2 := P.base _ _ _ xy xz yz
      have : ∃ y, R y x ∧ l y = 1 := by
        obtain ⟨a, b, c, hs, ab, ac, bc, k⟩ := P.types8 xy xz yz
        have m : x ∈ ({a, b, c} : Multiset V) := by rw [hs]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
        have B1 := P.base _ _ _ bc (P.symm _ _ ab) (P.symm _ _ ac)
        have ba := P.symm _ _ ab; have ca := P.symm _ _ ac; have cb := P.symm _ _ bc
        have eq1 : ∀ s t : V, (P.C s ∧ P.C t) ∨ (P.D s ∧ P.D t) → l s * l t = 1 := by
          rintro s t (h | h)
          · rw [cC oC s h.1, cC oC t h.2, self_mul]
          · rw [cD oD s h.1, cD oD t h.2, self_mul]
        have three : P.t a = 1 → P.t b = 1 → P.t c = 1 → l a = 1 ∨ l b = 1 ∨ l c = 1 := by
          intro ta tb tc
          have cls3 : ∀ x, P.t x = 1 → l x = 1 ∨ l x = l q ∨ l x = l o := by
            intro x hx
            rcases mem x with h | h | h | h | h | h
            all_goals first
              | exact Or.inl (h.trans hp) | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) | (have := pe h; exfalso; parts; grind)
          rcases cls3 b tb with h | h | h
          · exact Or.inr (Or.inl h)
          · rcases cls3 c tc with h' | h' | h'
            · exact Or.inr (Or.inr h')
            · left; rw [← B1, h, h', self_mul]
            · exfalso
              rcases cls3 a ta with k | k | k <;> rw [h, h', k] at B1
              · exact g2 (eq_of_mul B1).symm
              · exact g1 (by rw [hp]; exact mul_eq_left.1 B1)
              · exact hq (mul_eq_right.1 B1)
          · rcases cls3 c tc with h' | h' | h'
            · exact Or.inr (Or.inr h')
            · exfalso
              rcases cls3 a ta with k | k | k <;> rw [h, h', k] at B1
              · exact g2 (eq_of_mul B1)
              · exact g1 (by rw [hp]; exact mul_eq_right.1 B1)
              · exact hq (mul_eq_left.1 B1)
            · left; rw [← B1, h, h', self_mul]
        have fin3 : P.t a = 1 → P.t b = 1 → P.t c = 1 → ∃ y, R y x ∧ l y = 1 := by
          intro ta tb tc
          rcases m with rfl | rfl | rfl <;> rcases three ta tb tc with h | h | h <;>
            first | exact (hx h).elim | exact ⟨_, by assumption, h⟩
        rcases k with k | k | k | k | k
        · exact fin3 k.1.1 k.2.1.1 k.2.2.1
        · exact fin3 k.1.1 k.2.1.1 k.2.2.1
        · have := eq1 b c (Or.inl k.2); rw [B1] at this
          rcases m with rfl | rfl | rfl
          · exact (hx this).elim
          · exact ⟨a, ab, this⟩
          · exact ⟨a, ac, this⟩
        · have := eq1 b c (Or.inr k.2); rw [B1] at this
          rcases m with rfl | rfl | rfl
          · exact (hx this).elim
          · exact ⟨a, ab, this⟩
          · exact ⟨a, ac, this⟩
        · parts; grind
      obtain ⟨y, yx, ly⟩ := this
      obtain ⟨k, k1, -, n, -, hn, ln⟩ := r1 y ly
      rcases k1 x yx with h | h
      · rw [h.2, ← ln]; exact (cC oC n hn).symm
      · parts; grind
    exact g2 (mul_left_cancel ((key o oU (fun h => g1 (h.trans hp.symm))).symm.trans (key q tq hq)))
  -- the W labels
  have oW : ¬P.W o := by
    intro ho
    obtain ⟨x, y, ox, oy, xy, hx, hy⟩ := P.baseW T ho
    have := P.base _ _ _ xy (P.symm _ _ ox) (P.symm _ _ oy)
    rw [cC (by parts; grind) x hx, cD (by parts; grind) y hy, P.base v w u vw (P.symm _ _ uv) (P.symm _ _ uw)] at this
    exact g3 this.symm
  have W3 := cW oW
  have Ul := cU oU
  obtain ⟨h, hh⟩ : ∃ h, h = l q := ⟨_, rfl⟩
  rw [← hh] at hq
  have Al : P.B q → ∀ x, P.A x → l x = 1 := by
    intro hB x hx
    rcases Ul x hx.1 with k | k
    · exact k
    · have := pe k; exfalso; parts; grind
  have Bl : ∀ x, P.B x → l x = h := by
    intro x hx
    rcases Ul x hx.1 with k | k
    · have := P.one8 x k; exfalso; parts; grind
    · exact k.trans hh.symm
  by_cases oD : P.D o
  · ---- two D labels
    have hB : P.B q := by
      rcases P.baseD T oD with ⟨x, y, xy, xo, yo, hx, hy⟩ | ⟨x, y, xy, xo, yo, hx, hy⟩
      · exfalso; apply g5
        rw [← P.base _ _ _ xy xo yo, ← lw, W3 x hx, hu, cC (by parts; grind) y hy]
      · have := pe ((Bl x hx).trans hh)
        parts; grind
    have Dl : ∀ x, P.D x → l x = l w ∨ l x = l o := by
      intro x hx
      rcases mem x with h | h | h | h | h | h
      all_goals first | exact Or.inl h | exact Or.inr h | (have := pe h; exfalso; parts; grind)
    exact P.six_D T hq (Al hB) Bl (cC (by parts; grind)) Dl W3 (by rw [← hu]; exact lw) r1
  · ---- two C labels
    have D1 := cD oD
    have hB : P.B q := by
      obtain ⟨x, -, -, hx, -⟩ := P.edgeBD hn (P.D_indep T fun r s hr hs => (D1 r hr).trans (D1 s hs).symm) 0
      have := pe ((Bl x hx).trans hh)
      parts; grind
    exact P.six_C T hq (Al hB) Bl D1 W3 (by rw [← hu]; exact lw) r1 r2

/-- **081d, sections 1 to 3**: six labels, two of them 1 and the class of 3 with only rational turns, are impossible. -/
theorem no_six [DecidableEq G] (T : Tight R) (uniq : ∀ v p q n, R v p → R v q → R p q → R v n → R p n → n = q)
    (L : Finset G) (hL : ∀ v, l v ∈ L) (used : ∀ g ∈ L, ∃ v, l v = g) (h6 : L.card = 6) (h1 : (1 : G) ∈ L) (h3 : c3 ∈ L)
    (turn1 : ∀ v y z, R v y → R v z → y ≠ z → ¬R y z → l v = 1 → l y * l z = c2)
    (turn3 : ∀ v y z, R v y → R v z → y ≠ z → ¬R y z → l v = c3 → l y * l z = 1 ∨ l y * l z = c3) : False := by
  have r1 := fun u hu => P.rule1 T uniq turn1 (u := u) hu
  have r2 := fun u hu => P.rule2 T uniq turn3 (u := u) hu
  by_cases h : ∀ v, P.t v = 1 → l v = 1
  · exact P.six_one T L hL h6.le (used _ h3) r1 r2 h
  · push Not at h
    obtain ⟨q, tq, hq⟩ := h
    exact P.six_two T L hL h6 used (used _ h1) (used _ h3) r1 r2 tq hq

end Par8
end FiveLabels
