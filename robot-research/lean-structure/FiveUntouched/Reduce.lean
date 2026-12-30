import FiveUntouched.Count

/-!
# Five untouched bases, from the two statements about numbers
-/

open scoped InnerProductSpace
open Classical Ring TriangleRules

namespace FiveUntouched

theorem run_congr {g g' : Fin 4 → ℝ} {D D' : Fin 4 → Fin 4 → ℝ} {m : Fin 4 → ℝ → ℕ} {on : Fin 4 → Prop}
    (hg : ∀ l, l ≠ 3 → g l = g' l) (hD : ∀ a b, on a → on b → a ≠ b → D a b = D' a b) {σ : Bool} {z : Fin 4}
    (hz : z ≠ 3) (oz : on z) : ∀ (L : List (Fin 4)) (X : ℝ) (a : Fin 4) (f : Bool), on a → (∀ l ∈ L, on l) →
    Run g D m σ z X a f L → Run g' D' m σ z X a f L := by
  intro L
  induction L with
  | nil =>
    rintro X a f ha - ⟨h1, h2⟩
    exact ⟨h1, by rw [← hD a z ha oz h1, ← hg z hz]; exact h2⟩
  | cons l L ih =>
    rintro X a f ha hL ⟨h1, h2, h3⟩
    have hl := hL l (List.mem_cons_self ..)
    rw [hD a l ha hl h1] at h2 h3
    exact ⟨h1, h2, ih _ l false hl (fun k hk => hL k (List.mem_cons_of_mem _ hk)) h3⟩

/-- The two orientations. -/
def e4 (e : Fin 2) : Fin 4 := e.castLE (by norm_num)

/-- Letters of the roots for the four choices. -/
def lam (e : Fin 2) (ρ q : Fin 4) : Fin 4 :=
  if par q ≠ par (e4 e) then 1
  else if ρ = 0 then 0 else if ρ = 1 then 2
  else if ρ = 2 then (if q = e4 e then 2 else 0) else (if q = e4 e then 0 else 2)

theorem lam3' : ∀ e ρ q, lam e ρ q ≠ 3 := by decide
theorem lamp' : ∀ e ρ q, par q = par (turns (e4 e) (lam e ρ q)) := by decide
theorem half' : ∀ (e : Fin 2) (ρ l : Fin 4), (ρ = 2 ∨ ρ = 3) → (l = 0 ∨ l = 2) →
    ∃ q, (lam e ρ q = l ∨ lam e ρ (q + 2) = l) ∧ ¬(lam e ρ q = l ∧ lam e ρ (q + 2) = l) ∧ par q = par (turns (e4 e) l) := by
  decide
instance (ρ l σ) : Decidable (Al ρ l σ) := by unfold Al; infer_instance
theorem al' : ∀ (e : Fin 2) (ρ q : Fin 4) (σ : Bool), (σ = true ↔ q = turns (e4 e) (lam e ρ q)) → Al ρ (lam e ρ q) σ := by
  decide
theorem idx0 : ∀ (o : Fin 3) (l : Fin 4), l ≠ 3 → idx o l = 0 → o ≠ 2 → l = 0 ∨ l = 2 := by decide

theorem Heights.half_iff {c : Fin 3 → ℝ} (h : Heights c) {i : Fin 3} (hi : c i = 1 / 2) : i = 0 ∧ c 0 = 1 / 2 := by
  have h0 := h.pos 0; have h1 := h.pos 1; have h2 := h.pos 2
  have s := h.sum; have a := h.le1; have b := h.le2
  fin_cases i
  · exact ⟨rfl, hi⟩
  · exfalso; change c 1 = 1 / 2 at hi; linarith
  · exfalso; change c 2 = 1 / 2 at hi; linarith

namespace Core
variable {V : Type} {F : Flat V} {C : Core F}

theorem half_c {i : Fin 3} (h : pd (C.P i) (C.P i) = 1) : C.c i = 1 / 2 := by unfold c; rw [h]; norm_num

/-- What a choice needs to know about a possible fourth letter. -/
structure Ext (C : Core F) (o : Fin 3) (e : Fin 2) (on3 : Prop) (a3 : P2) (G3 : V) : Prop where
  z3 : on3 → F.z G3 = 0
  p3 : on3 → pd (F.p G3) a3 = 0
  n3 : on3 → ∀ q i, pd (F.p G3) (rot q (C.P i)) ≠ 0
  pos3 : on3 → ∀ l : Fin 4, l ≠ 3 → 0 < pd a3 (rot (turns (e4 e) l) (C.P (idx o l)))
  pos33 : on3 → a3 ≠ 0
  busy : ∀ u u', F.z u = 0 → F.z u' = 0 → pd (F.p u) (F.p u') = 0 → (∀ i t, u ≠ C.h i t) → Busy F u → Busy F u' →
    on3 ∧ (u = G3 ∨ u' = G3)

def mkChoice (hn : C.Nice) {o : Fin 3} {e : Fin 2} {on3 : Prop} {a3 : P2} {G3 : V} (x : Ext C o e on3 a3 G3) (ρ : Fin 4)
    (h : C.c 0 = 1 / 2 → (ρ = 2 ∨ ρ = 3) ∧ o ≠ 2) : C.Choice where
  o := o
  e := e4 e
  on3 := on3
  a3 := a3
  G3 := G3
  lam := lam e ρ
  or := hn.or
  z3 := x.z3
  p3 := x.p3
  n3 := x.n3
  pos3 := x.pos3
  pos33 := x.pos33
  busy := x.busy
  lam3 := lam3' e ρ
  lamp := lamp' e ρ
  half := fun l h3 h1 => by
    obtain ⟨i0, c0⟩ := hn.heights.half_iff (half_c h1)
    obtain ⟨r, ho⟩ := h c0
    exact half' e ρ l r (idx0 o l h3 i0 ho)

variable [Fintype V]

/-- One order and orientation: the numbers of free rays and the words. -/
theorem lines (hn : C.Nice) {o : Fin 3} {e : Fin 2} {on3 : Prop} {a3 : P2} {G3 : V} (x : Ext C o e on3 a3 G3)
    (ho : C.c 0 = 1 / 2 → o ≠ 2) {D : Fin 4 → Fin 4 → ℝ}
    (hD : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → a ≠ b →
      pd (rot (turns (e4 e) a) (C.P (idx o a))) (rot (turns (e4 e) b) (C.P (idx o b))) ^ 2 /
        (pd (C.P (idx o a)) (C.P (idx o a)) * pd (C.P (idx o b)) (C.P (idx o b))) = D a b)
    (hD3 : on3 → ∀ b : Fin 4, b ≠ 3 → pd a3 (rot (turns (e4 e) b) (C.P (idx o b))) ^ 2 /
        (pd a3 a3 * pd (C.P (idx o b)) (C.P (idx o b))) = D 3 b ∧ D b 3 = D 3 b) :
    ∃ m, Lines C.c (fun i s => (C.fr (C.h i s)).card) o e m ∧
      (∀ X, m 3 X = ({q ∈ C.fr G3 | (if 0 < pd (F.p q) a3 then pd (F.p q) (F.p q) else (pd (F.p q) (F.p q))⁻¹) = X}).card) ∧
      Words (C.c 0 = 1 / 2) on3 (FiveUntouched.hn C.c o) D m := by
  -- `m` does not depend on the choice of the roots
  let c0 : C.Choice := mkChoice hn x 2 fun h => ⟨Or.inl rfl, ho h⟩
  refine ⟨c0.sel.m C.core, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro l h3 Z
    refine (c0.sel.sum_m C.core l Z).trans (le_of_eq ?_)
    unfold Flat.Sel.free fr
    have : c0.sel.G l = C.h (idx o l) (par (turns (e4 e) l)) := by
      show c0.G l = _; unfold Choice.G; rw [ite_eq_right h3]; rfl
    rw [this]; rfl
  · intro hc l h3 h0
    unfold Flat.Sel.m
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq h1
    unfold Flat.Sel.free at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hl : c0.sel.on l := Or.inl h3
    obtain ⟨t, ht⟩ := c0.sel.on_line hl hq.2.2
    have ea : c0.sel.a l = rot (turns (e4 e) l) (C.P 0) := by
      show c0.a l = _; unfold Choice.a; rw [ite_eq_right h3]; show rot _ (C.P (idx o l)) = _; rw [h0]; rfl
    have P1 : pd (C.P 0) (C.P 0) = 1 := by rw [C.hc, hc]; norm_num
    have q1 : pd (F.p q) (F.p q) = 1 := by
      unfold Flat.Sel.inv at h1
      split_ifs at h1
      · exact h1
      · exact inv_eq_one.1 h1
    rw [ht, ea, pd_smul_smul, pd_rot, P1, mul_one] at q1
    refine hq.1 (Or.inr (Or.inl ?_))
    rcases mul_self_eq_one_iff.1 q1 with rfl | rfl
    · refine ⟨turns (e4 e) l, 0, F.eq_of_p hq.2.1 (C.zw _ _) ?_⟩
      rw [ht, ea, C.pw, one_smul]
    · refine ⟨2 + turns (e4 e) l, 0, F.eq_of_p hq.2.1 (C.zw _ _) ?_⟩
      rw [ht, ea, C.pw, neg_smul, one_smul, ← rot_rot]; rfl
  · intro X; rfl
  · intro ρ hρ
    let c1 : C.Choice := mkChoice hn x ρ fun h => ⟨hρ h, ho h⟩
    obtain ⟨q, q', σ, L, h0, h1, h2, h3⟩ := c1.exists_run
    refine ⟨lam e ρ q, lam e ρ q', σ, L, fun l hl => (h0 l hl).1, al' e ρ q σ h1, al' e ρ q' (!σ) ?_, ?_⟩
    · rw [← show _ ↔ q' = turns (e4 e) (lam e ρ q') from h2]; cases σ <;> simp
    · have hg : ∀ l : Fin 4, l ≠ 3 → c1.g l = FiveUntouched.hn C.c o l := fun l _ => C.hc _
      have ea : ∀ l : Fin 4, l ≠ 3 → c1.sel.a l = rot (turns (e4 e) l) (C.P (idx o l)) := fun l h => by
        show c1.a l = _; unfold Choice.a; rw [ite_eq_right h]; rfl
      have ea3 : c1.sel.a 3 = a3 := by show c1.a 3 = _; unfold Choice.a; rw [ite_eq_left rfl]; rfl
      have := run_congr (on := c1.on) (g' := FiveUntouched.hn C.c o) (D' := D) hg ?_ (lam3' e ρ q') (Or.inl (lam3' e ρ q')) L _ _ true
        (Or.inl (lam3' e ρ q)) (fun l hl => (h0 l hl).1) h3
      · rw [show c1.g (c1.lam q) = _ from hg _ (lam3' e ρ q)] at this; exact this
      · intro a b ha hb hab
        unfold Flat.Sel.D
        by_cases a3' : a = 3
        · subst a3'
          have b3 : b ≠ 3 := fun h => hab h.symm
          have o3 : on3 := ha.resolve_left (by simp)
          rw [ea3, ea b b3, pd_rot (turns (e4 e) b)]; exact (hD3 o3 b b3).1
        · by_cases b3' : b = 3
          · subst b3'
            have o3 : on3 := hb.resolve_left (by simp)
            rw [ea3, ea a a3', pd_rot (turns (e4 e) a), pd_comm _ a3, mul_comm (pd (C.P _) _), (hD3 o3 a a3').1, (hD3 o3 a a3').2]
          · rw [ea a a3', ea b b3', pd_rot (turns (e4 e) a) (C.P _) (C.P _), pd_rot (turns (e4 e) b) (C.P _) (C.P _)]
            exact hD a b a3' b3' hab

/-- The squared cosines of the letters 0, 1, 2 (from `dc_core`). -/
theorem hD_core (hn : C.Nice) {o : Fin 3} {e : Fin 2} {on3 : Prop} {a3 : P2} {G3 : V} (x : Ext C o e on3 a3 G3)
    (ho : C.c 0 = 1 / 2 → o ≠ 2) (g : Fin 3) (y : ℝ) (side : Fin 2) (a b : Fin 4) (h3 : a ≠ 3) (h3' : b ≠ 3) (hab : a ≠ b) :
    pd (rot (turns (e4 e) a) (C.P (idx o a))) (rot (turns (e4 e) b) (C.P (idx o b))) ^ 2 /
        (pd (C.P (idx o a)) (C.P (idx o a)) * pd (C.P (idx o b)) (C.P (idx o b))) = dc C.c g y side o a b := by
  let c0 : C.Choice := mkChoice hn x 2 fun h => ⟨Or.inl rfl, ho h⟩
  refine Eq.trans ?_ (C.dc_core c0 h3 h3' hab g y side)
  have ea : ∀ l : Fin 4, l ≠ 3 → c0.sel.a l = rot (turns (e4 e) l) (C.P (idx o l)) := fun l h => by
    show c0.a l = _; unfold Choice.a; rw [ite_eq_right h]; rfl
  unfold Flat.Sel.D
  rw [ea a h3, ea b h3', pd_rot (turns (e4 e) a) (C.P _) (C.P _), pd_rot (turns (e4 e) b) (C.P _) (C.P _)]

/-- Two horizontal rays at a right angle, neither fixed, both in further bases. -/
def Two (C : Core F) (u u' : V) : Prop :=
  F.z u = 0 ∧ F.z u' = 0 ∧ pd (F.p u) (F.p u') = 0 ∧ (∀ i t, u ≠ C.h i t) ∧ (∀ i t, u' ≠ C.h i t) ∧ Busy F u ∧ Busy F u'

omit [Fintype V] in
theorem two_of {u u' : V} (h1 : F.z u = 0) (h2 : F.z u' = 0) (h3 : pd (F.p u) (F.p u') = 0) (h4 : ∀ i t, u ≠ C.h i t)
    (h5 : Busy F u) (h6 : Busy F u') : Two C u u' := by
  refine ⟨h1, h2, h3, h4, ?_, h5, h6⟩
  rintro i t rfl
  have hhh : pd (F.p (C.h i 0)) (F.p (C.h i 1)) = 0 := by
    obtain ⟨⟨s, -, hs⟩, t, -, ht⟩ := C.h_par i
    rw [hs, ht, pd_smul_smul, pd_self_J, mul_zero]
  rw [pd_comm] at h3
  fin_cases t
  · exact h4 i 1 (Choice.partner h2 h1 (C.zh i 1) h3 hhh)
  · exact h4 i 0 (Choice.partner h2 h1 (C.zh i 0) h3 (by rw [pd_comm]; exact hhh))

/-- Case A: no such pair. -/
theorem caseA (hA : CheckA) (hn : C.Nice) (hc : Fintype.card V ≤ 30) (hno : ∀ u u', ¬Two C u u') : False := by
  have h := hA C.c (fun i s => (C.fr (C.h i s)).card) hn.heights ?_
  · have := C.count ∅ (by simp) (by simp)
    simp only [Finset.card_empty, Finset.sum_empty, add_zero] at this
    omega
  · intro o e ho
    have x : Ext C o e False 0 F.o := ⟨False.elim, False.elim, False.elim, False.elim, False.elim,
      fun u u' h1 h2 h3 h4 h5 h6 => absurd (two_of h1 h2 h3 h4 h5 h6) (hno u u')⟩
    obtain ⟨m, h1, -, h2⟩ := lines hn x ho (D := dc C.c 0 0 0 o) (hD_core hn x ho 0 0 0) (fun h => h.elim)
    exact ⟨m, h1, h2⟩

theorem turns_sub : ∀ (e : Fin 2) (l s : Fin 4), turns (e4 e) l - (e4 e + s) = turns 0 l - s := by decide

/-- Case B: one such pair. -/
theorem caseB (hB : CheckB) (hn : C.Nice) (hc : Fintype.card V ≤ 30) {u u' : V} (h : Two C u u') : False := by
  obtain ⟨zu, zu', huu, nu, nu', bu, bu'⟩ := h
  obtain ⟨g, x, t, n, x0, x1, t0, hd⟩ := exists_dir hn (d := F.p u) (noncore_perp zu nu)
  set d := C.dir g x with hdd
  have d0 : d ≠ 0 := by
    intro h; rw [h, smul_zero] at hd; exact rot_ne (F.p_ne_of_hor zu) hd
  -- the horizontal rays of the two extra lines
  obtain ⟨H, hH, hz, hN, hb, hset⟩ : ∃ H : Fin 2 → V, (∀ k, pd (F.p (H (par k))) (rot k d) = 0) ∧ (∀ s, F.z (H s) = 0) ∧
      (∀ s i t, H s ≠ C.h i t) ∧ (∀ s, Busy F (H s)) ∧ pd (F.p (H 0)) (F.p (H 1)) = 0 := by
    have e1 : ∀ k, pd (F.p u) (rot (k + n + 1) (F.p u)) = 0 → pd (F.p u) (rot (k + 1) d) = 0 := by
      intro k hk
      have : rot (k + n + 1) (F.p u) = t • rot (k + 1) d := by
        rw [show k + n + 1 = (k + 1) + n by abel, ← rot_rot, hd, rot_smul]
      rw [this, pd_smul_right] at hk
      exact (mul_eq_zero.1 hk).resolve_left t0
    have pu : ∀ k, pd (F.p u) (rot k d) = 0 ∨ pd (F.p u') (rot k d) = 0 := by
      intro k
      have e2 : t * pd (F.p u) (rot k d) = pd (F.p u) (rot (k + n) (F.p u)) := by
        rw [← rot_rot, hd, rot_smul, pd_smul_right]
      have e3 : t * pd (F.p u') (rot k d) = pd (F.p u') (rot (k + n) (F.p u)) := by
        rw [← rot_rot, hd, rot_smul, pd_smul_right]
      have huu' : pd (F.p u') (F.p u) = 0 := by rw [pd_comm]; exact huu
      generalize k + n = r at *
      have : pd (F.p u) (rot r (F.p u)) = 0 ∨ pd (F.p u') (rot r (F.p u)) = 0 := by
        fin_cases r
        · exact Or.inr huu'
        · exact Or.inl (pd_J_self _)
        · right; show pd _ (-_) = 0; rw [pd_neg_right, huu', neg_zero]
        · left; show pd _ (-_) = 0; rw [pd_neg_right, pd_J_self, neg_zero]
      rcases this with h | h
      · left; rw [h] at e2; exact (mul_eq_zero.1 e2).resolve_left t0
      · right; rw [h] at e3; exact (mul_eq_zero.1 e3).resolve_left t0
    have neg2 : ∀ w (k : Fin 4), pd (F.p w) (rot k d) = 0 → pd (F.p w) (rot (k + 2) d) = 0 := by
      intro w k h
      rw [add_comm, ← rot_rot]; show pd _ (-_) = 0; rw [pd_neg_right, h, neg_zero]
    -- the ray for the line of `d` is not the ray for the line of `J d`
    have sep : ∀ w, F.z w = 0 → pd (F.p w) d = 0 → pd (F.p w) (J d) = 0 → False := by
      intro w hw h1 h2
      exact (ne_or (F.p_ne_of_hor hw) d0).elim (fun h => h h1) fun h => h h2
    rcases pu 0 with h0 | h0 <;> rcases pu 1 with h1 | h1
    · exact (sep u zu h0 h1).elim
    · refine ⟨![u, u'], ?_, ?_, ?_, ?_, huu⟩
      · intro k; fin_cases k
        exacts [h0, h1, neg2 u 0 h0, neg2 u' 1 h1]
      · intro s; fin_cases s; exacts [zu, zu']
      · intro s; fin_cases s; exacts [nu, nu']
      · intro s; fin_cases s; exacts [bu, bu']
    · refine ⟨![u', u], ?_, ?_, ?_, ?_, by rw [pd_comm]; exact huu⟩
      · intro k; fin_cases k
        exacts [h0, h1, neg2 u' 0 h0, neg2 u 1 h1]
      · intro s; fin_cases s; exacts [zu', zu]
      · intro s; fin_cases s; exacts [nu', nu]
      · intro s; fin_cases s; exacts [bu', bu]
    · exact (sep u' zu' h0 h1).elim
  have hset' : ∀ s s', s ≠ s' → pd (F.p (H s)) (F.p (H s')) = 0 := by
    intro s s' hs
    fin_cases s <;> fin_cases s'
    exacts [absurd rfl hs, hset, by rw [pd_comm]; exact hset, absurd rfl hs]
  have Hne : ∀ s s', s ≠ s' → H s ≠ H s' := by
    intro s s' hs e
    have := hset' s s' hs
    rw [← e] at this
    exact (pd_pos (F.p_ne_of_hor (hz s))).ne' this
  -- no other such pair
  have uniq : ∀ w w', Two C w w' → ∀ s, w = H s ∨ w' = H s := by
    rintro w w' ⟨zw, zw', hww, nw, nw', bw, bw'⟩ s
    by_contra hcon
    push Not at hcon
    obtain ⟨s', hs'⟩ : ∃ s', s ≠ s' := by fin_cases s; exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
    have a1 : w ≠ H s' := by
      rintro rfl
      exact hcon.2 (Choice.partner zw zw' (hz s) hww (hset' s' s hs'.symm))
    have a2 : w' ≠ H s' := by
      rintro rfl
      exact hcon.1 (Choice.partner zw' zw (hz s) (by rw [pd_comm]; exact hww) (hset' s' s hs'.symm))
    have a3 : w ≠ w' := by
      rintro rfl; exact (pd_pos (F.p_ne_of_hor zw)).ne' hww
    have hall : ∀ y ∈ ({w, w', H s, H s'} : Finset V), F.z y = 0 ∧ (∀ i t, y ≠ C.h i t) ∧ Busy F y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [⟨zw, nw, bw⟩, ⟨zw', nw', bw'⟩, ⟨hz s, hN s, hb s⟩, ⟨hz s', hN s', hb s'⟩]
    have hcard : ({w, w', H s, H s'} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [a3, hcon.1, a1]), Finset.card_insert_of_notMem (by simp [hcon.2, a2]),
        Finset.card_pair (Hne s s' hs')]
    have := C.count {w, w', H s, H s'} (fun y hy => (hall y hy).1) (fun y hy => (hall y hy).2.1)
    have h2 := Finset.card_nsmul_le_sum ({w, w', H s, H s'} : Finset V) (fun y => (C.fr y).card) 2
      fun y hy => busy_two (hall y hy).1 (hall y hy).2.1 (hall y hy).2.2
    rw [hcard] at this h2
    simp only [smul_eq_mul] at h2
    omega
  let iv : P2 → V → ℝ := fun a q => if 0 < pd (F.p q) a then pd (F.p q) (F.p q) else (pd (F.p q) (F.p q))⁻¹
  have h := hB C.c g x (fun i s => (C.fr (C.h i s)).card) (fun s => (C.fr (H s)).card)
    (fun s X => ({q ∈ C.fr (H s) | iv (rot (e4 s) d) q = X}).card) hn.heights x0 x1
    (fun s => busy_two (hz s) (hN s) (hb s)) ?_ ?_
  · have hcard : ({H 0, H 1} : Finset V).card = 2 := Finset.card_pair (Hne 0 1 (by decide))
    have := C.count {H 0, H 1} (by simp [hz]) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact hN _)
    rw [hcard, Finset.sum_pair (Hne 0 1 (by decide))] at this
    rw [Fin.sum_univ_two (fun s => (C.fr (H s)).card)] at h
    omega
  · intro s Z
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun X _ => Finset.filter_subset _ _)
    · intro X _ Y _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      exact fun q _ h1 h2 => hne (h1.symm.trans h2)
  · intro o e side ho
    set r := e4 e + shift o g side with hr
    have X : Ext C o e True (rot r d) (H (par r)) := by
      refine ⟨fun _ => hz _, fun _ => hH r, fun _ => noncore_perp (hz _) (hN _), fun _ l h3 => ?_, fun _ => rot_ne d0,
        fun w w' h1 h2 h3 h4 h5 h6 => ⟨trivial, uniq w w' (two_of h1 h2 h3 h4 h5 h6) _⟩⟩
      rw [pd_rot_rot, hr, turns_sub]
      exact dir_pos hn x0 x1 o side h3
    obtain ⟨m, h1, h2, h3⟩ := lines hn X ho (D := dc C.c g x side o) (hD_core hn X ho g x side) (by
      intro _ b h3
      have e1 : dc C.c g x side o 3 b = ang C.c g x (idx o b) (par (turns 0 b - shift o g side)) := by
        unfold dc; rw [ite_eq_left rfl]
      have e2 : dc C.c g x side o b 3 = ang C.c g x (idx o b) (par (turns 0 b - shift o g side)) := by
        unfold dc; rw [ite_eq_right h3, ite_eq_left rfl]
      refine ⟨?_, by rw [e1, e2]⟩
      rw [e1, ← C.ang_eq, pd_rot_rot, pd_rot, hr, turns_sub])
    refine ⟨m, h1, ?_, h3⟩
    -- the direction of the line of letter 3
    have hs : rot r d = rot (e4 (par r)) d ∨ rot r d = -rot (e4 (par r)) d := by
      generalize r = r
      fin_cases r
      exacts [Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl]
    rcases hs with hs | hs
    · left; intro X; rw [h2, hs]; rfl
    · right; intro X
      rw [h2, hs]
      congr 1
      refine Finset.filter_congr fun q hq => ?_
      simp only [fr, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have q0 : F.p q ≠ 0 := F.p_ne fun e => hq.1 (Or.inl e)
      have hne : pd (F.p q) (rot (e4 (par r)) d) ≠ 0 := by
        intro h0
        have h4 := hH r
        rw [hs, pd_neg_right, neg_eq_zero] at h4
        have g0 := F.p_ne_of_hor (hz (par r))
        have e1 := orth_J g0 (by rw [pd_comm]; exact h4)
        have k0 : pd (rot (e4 (par r)) d) (J (F.p (H (par r)))) / pd (F.p (H (par r))) (F.p (H (par r))) ≠ 0 := by
          intro h; rw [h, zero_smul] at e1; exact rot_ne d0 e1
        rw [e1, pd_smul_right] at h0
        have h5 := (mul_eq_zero.1 h0).resolve_left k0
        have h6 : pd (F.p q) (F.p (H (par r))) = 0 := by rw [pd_comm]; exact hq.2.2
        exact (ne_or q0 g0).elim (fun h => h h6) fun h => h h5
      show (if 0 < pd (F.p q) (-_) then _ else _) = X ↔ (if 0 < pd (F.p q) (rot (e4 (par r)) d) then _ else _) = X⁻¹
      rw [pd_neg_right]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ite_eq_left (by linarith), ite_eq_right h.not_gt, inv_inj]
      · rw [ite_eq_right (by linarith), ite_eq_left h, inv_eq_iff_eq_inv]

end Core

/-- If fewer than five bases are untouched by `v`, there are the four of an orbit, in sorted order. -/
theorem exists_nice_core {V : Type} [Fintype V] {x : V → E} (hx : IsKS x) {v : V} (hlt : (untouched x v).card < 5) :
    ∃ (F : Flat V) (C : Core F), C.Nice ∧ F.o = v ∧ ∀ u w, ⟪x u, x w⟫_ℝ = 0 ↔ pd (F.p u) (F.p w) + F.z u * F.z w = 0 := by
  have h4 : (untouched x v).card = 4 := by
    refine le_antisymm (by omega) ?_
    have hem : IsEmbedding (orthGraph x) x := ⟨hx.ne_zero, hx.not_parallel, fun v w h => h.2⟩
    have hR : Realizes x ((orthGraph x).cliqueFinset 3) := realizes_triangles hem
    have hU : VectorUncolourable x ((orthGraph x).cliqueFinset 3) := by
      intro c hc
      obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx.uncolourable c hc
      refine ⟨{u, v, w}, ?_, ?_⟩
      · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
        exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩
      · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
    refine (planeRule x _ (x v) hR hU (hx.ne_zero v)).trans (Finset.card_le_card fun t ht => ?_)
    simp only [Finset.mem_filter] at ht
    exact Finset.mem_filter.2 ⟨ht.1, fun u hu => by rw [real_inner_comm]; exact ht.2 u hu⟩
  obtain ⟨F, a, r, rfl, -, -, -, -, hor⟩ := exists_flat hx v
  obtain ⟨C0⟩ := exists_core hx hor h4
  obtain ⟨F', C, hn, e1, e2, e3⟩ := Core.exists_nice C0
  exact ⟨F', C, hn, e1, fun u w => by rw [e2, e3]; exact hor u w⟩

/-- **math-model 024d from the two statements about numbers.** -/
theorem five_of_checks (hA : CheckA) (hB : CheckB) : FiveUntouched30 := by
  intro V _ x hx hcard v
  by_contra hlt
  push Not at hlt
  obtain ⟨F, C, hn, -, -⟩ := exists_nice_core hx hlt
  by_cases h : ∃ u u', Core.Two C u u'
  · obtain ⟨u, u', h⟩ := h; exact Core.caseB hB hn hcard h
  · push Not at h; exact Core.caseA hA hn hcard h

section through
variable {V : Type} [Fintype V] {x : V → E} {F : Flat V} (C : Core F)
  (hor : ∀ u w, ⟪x u, x w⟫_ℝ = 0 ↔ pd (F.p u) (F.p w) + F.z u * F.z w = 0)
include hor

/-- Two horizontal rays at a right angle form a base with the centre. -/
theorem base_through {a b : V} (ha : F.z a = 0) (hb : F.z b = 0) (hab : pd (F.p a) (F.p b) = 0) :
    ({F.o, a, b} : Finset V) ∈ ({t ∈ bases x | F.o ∈ t} : Finset (Finset V)) := by
  have oa : F.o ≠ a := fun h => by rw [← h, F.zo] at ha; norm_num at ha
  have ob : F.o ≠ b := fun h => by rw [← h, F.zo] at hb; norm_num at hb
  have ab : a ≠ b := by rintro rfl; exact (pd_pos (F.p_ne_of_hor ha)).ne' hab
  have k1 : ⟪x F.o, x a⟫_ℝ = 0 := (hor _ _).2 (by rw [F.po, ha]; simp [pd])
  have k2 : ⟪x F.o, x b⟫_ℝ = 0 := (hor _ _).2 (by rw [F.po, hb]; simp [pd])
  have k3 : ⟪x a, x b⟫_ℝ = 0 := (hor _ _).2 (by rw [hab, ha]; simp)
  rw [Finset.mem_filter]
  refine ⟨?_, by simp⟩
  unfold bases
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  exact ⟨⟨oa, k1⟩, ⟨ob, k2⟩, ⟨ab, k3⟩⟩

omit [Fintype V] hor in
theorem h_perp_h (i : Fin 3) : pd (F.p (C.h i 0)) (F.p (C.h i 1)) = 0 := by
  obtain ⟨⟨s, -, hs⟩, t, -, ht⟩ := C.h_par i
  rw [hs, ht, pd_smul_smul, pd_self_J, mul_zero]

omit [Fintype V] hor in
theorem h_ne_o (i : Fin 3) (s : Fin 2) : C.h i s ≠ F.o := fun h => by have := C.zh i s; rw [h, F.zo] at this; norm_num at this

omit [Fintype V] hor in
/-- The three bases of the horizontal pairs are different. -/
theorem base_inj : Function.Injective fun i : Fin 3 => ({F.o, C.h i 0, C.h i 1} : Finset V) := by
  intro i j h
  by_contra hij
  have : C.h i 0 ∈ ({F.o, C.h j 0, C.h j 1} : Finset V) := by
    have h : ({F.o, C.h i 0, C.h i 1} : Finset V) = {F.o, C.h j 0, C.h j 1} := h
    rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  exacts [h_ne_o C _ _ h, C.h_ne hij _ _ h, C.h_ne hij _ _ h]

/-- With at most three bases through the centre there is no further pair. -/
theorem no_two (hv : ({t ∈ bases x | F.o ∈ t}).card ≤ 3) (u u' : V) : ¬Core.Two C u u' := by
  rintro ⟨zu, zu', huu, nu, nu', -, -⟩
  let g : Option (Fin 3) → Finset V := fun
    | none => {F.o, u, u'}
    | some i => {F.o, C.h i 0, C.h i 1}
  have hg : ∀ k, g k ∈ ({t ∈ bases x | F.o ∈ t} : Finset (Finset V)) := by
    rintro (_ | i)
    · exact base_through hor zu zu' huu
    · exact base_through hor (C.zh i 0) (C.zh i 1) (h_perp_h C i)
  have hinj : Function.Injective g := by
    have k1 : ∀ i, g none ≠ g (some i) := by
      intro i h
      have : C.h i 0 ∈ g none := by rw [h]; show _ ∈ ({_, _, _} : Finset V); simp
      change C.h i 0 ∈ ({F.o, u, u'} : Finset V) at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      exacts [h_ne_o C _ _ h, nu _ _ h.symm, nu' _ _ h.symm]
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (k1 j)
    · exact absurd h.symm (k1 i)
    · exact congrArg some (base_inj C h)
  have := Finset.card_le_card (Finset.image_subset_iff.2 fun k (_ : k ∈ Finset.univ) => hg k)
  rw [Finset.card_image_of_injective _ hinj] at this
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin] at this
  omega
end through

/-- **math-model 024c** (for at most three bases through `v`), from the first statement about numbers. -/
theorem five_three_of_check (hA : CheckA) : FiveUntouchedThree := by
  intro V _ x hx hcard v hv
  by_contra hlt
  push Not at hlt
  obtain ⟨F, C, hn, rfl, hor⟩ := exists_nice_core hx hlt
  exact Core.caseA hA hn hcard (no_two C hor hv)

end FiveUntouched
