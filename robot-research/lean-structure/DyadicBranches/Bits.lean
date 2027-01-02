import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Real.Basic

/-!
# Choosing one of three directions at every marked point (section 3)

Only distances between marked points and the direction of each other marked point are used.
-/

namespace DyadicBranches

/-- Marked points with a distance, and for each ordered pair the direction (one of three) in which the second point is seen from the first.
Two points are seen in different directions exactly if the path between them passes the observer. -/
structure Star (M : Type) where
  d : M → M → ℝ
  dir : M → M → Fin 3
  pos : ∀ {m n}, m ≠ n → 0 < d m n
  self : ∀ m, d m m = 0
  symm : ∀ m n, d m n = d n m
  tri : ∀ m n k, d m k ≤ d m n + d n k
  split : ∀ {m u w}, u ≠ m → w ≠ m → (dir m u ≠ dir m w ↔ d u m + d m w = d u w)

variable {M V : Type} [Finite M] (A : Star M)

/-- A choice along a finite rooted order. -/
theorem choose_down (rk : M → ℝ) (r : M) (par : M → M) (hp : ∀ t, t ≠ r → rk (par t) < rk t) (a : Fin 3) (R : M → Fin 3 → Fin 3 → Prop) (hR : ∀ t b, ∃ c, R t b c) :
    ∃ i : M → Fin 3, i r = a ∧ ∀ t, t ≠ r → R t (i (par t)) (i t) := by
  classical
  choose g hg using hR
  haveI : IsTrans M fun s t => rk s < rk t := ⟨fun _ _ _ => lt_trans⟩
  haveI : Std.Irrefl fun s t : M => rk s < rk t := ⟨fun _ => lt_irrefl _⟩
  have wf : WellFounded fun s t : M => rk s < rk t := Finite.wellFounded_of_trans_of_irrefl _
  let i : M → Fin 3 := wf.fix fun t rec => if h : t = r then a else g t (rec (par t) (hp t h))
  have e : ∀ t, i t = if h : t = r then a else g t (i (par t)) := fun t => wf.fix_eq _ t
  refine ⟨i, by rw [e]; simp, fun t h => ?_⟩
  rw [e t, dite_eq_right h]; exact hg _ _

/-- **The bit test succeeds** if all links sit at one marked point `r` and avoid the direction `a` there. -/
theorem bits (used : V → M → Prop) (r : M) (a : Fin 3)
    (links : ∀ x m u w, used x u → used x w → u ≠ m → w ≠ m → A.dir m u ≠ A.dir m w → m = r ∧ A.dir m u ≠ a ∧ A.dir m w ≠ a) :
    ∃ i : M → Fin 3, ∀ x t u, used x t → used x u → t ≠ u → (A.dir t u = i t ↔ A.dir u t = i u) := by
  classical
  -- the last marked point before `t`, seen from `r`
  have best : ∀ X : Set M, X.Nonempty → ∃ s ∈ X, ∀ s' ∈ X, A.d r s' ≤ A.d r s := fun X hX => X.toFinite.exists_maximalFor (A.d r) X hX |>.elim fun s h => ⟨s, h.1, fun s' hs' => (le_total (A.d r s') (A.d r s)).elim id fun k => h.2 hs' k⟩
  let X : M → Set M := fun t => {s | s ≠ t ∧ A.d r s + A.d s t = A.d r t}
  let top : Set M → M := fun X => if h : X.Nonempty then (best X h).choose else r
  have Xn : ∀ {t}, t ≠ r → (X t).Nonempty := fun {t} h => ⟨r, h.symm, by rw [A.self, zero_add]⟩
  have top1 : ∀ {t}, t ≠ r → top (X t) ∈ X t := fun {t} h => by simp only [top]; rw [dite_eq_left (Xn h)]; exact (best _ (Xn h)).choose_spec.1
  have top2 : ∀ {t}, t ≠ r → ∀ s ∈ X t, A.d r s ≤ A.d r (top (X t)) := fun {t} h => by simp only [top]; rw [dite_eq_left (Xn h)]; exact (best _ (Xn h)).choose_spec.2
  obtain ⟨i, i0, hi⟩ := choose_down (A.d r) r (fun t => top (X t)) (fun t h => by
      have := top1 h; have := A.pos this.1; have := (top1 h).2; linarith) a (fun t b c => c = A.dir t r ↔ A.dir (top (X t)) t = b) fun t b => by
    by_cases h : A.dir (top (X t)) t = b
    · exact ⟨A.dir t r, by simp [h]⟩
    · obtain ⟨c, hc⟩ := exists_ne (A.dir t r); exact ⟨c, by simp [h, hc]⟩
  refine ⟨i, ?_⟩
  -- `t` lies on the way from `r` to `u`, nothing in between
  have down : ∀ {t u}, t ≠ u → (∀ s, s ≠ t → s ≠ u → A.dir s t = A.dir s u) → A.d r t + A.d t u = A.d r u → (A.dir t u = i t ↔ A.dir u t = i u) := by
    intro t u ne clear' b
    have ur : u ≠ r := fun e => by rw [e] at b ne; have := A.pos ne; have := A.symm t r; rw [A.self] at b; linarith
    have ut : A.dir u r = A.dir u t := by
      by_cases tr : t = r
      · rw [tr]
      by_contra n
      have := (A.split ur.symm ne).1 n
      have := A.pos ne; have := A.symm t u; linarith
    have p : top (X u) = t := by
      by_contra n
      have m := top1 ur
      have le := top2 ur t ⟨ne, b⟩
      have eq := clear' _ n m.1
      have sr : top (X u) ≠ r := fun e => by
        rw [e, A.self] at le
        by_cases tr : t = r
        · exact n (by rw [e, tr])
        · have := A.pos (Ne.symm tr); linarith
      have sp := (A.split (Ne.symm sr) m.1.symm).2 m.2
      rw [← eq] at sp
      have := (A.split (Ne.symm sr) (Ne.symm n)).1 sp
      have := A.pos n; linarith
    have := hi u ur
    beta_reduce at this
    rw [p] at this
    rw [← this, ← ut]; exact eq_comm
  intro x t u h1 h2 ne
  by_cases mid : ∃ s, s ≠ t ∧ s ≠ u ∧ A.dir s t ≠ A.dir s u
  · obtain ⟨s, st, su, ds⟩ := mid
    obtain ⟨rfl, a1, a2⟩ := links x s t u h1 h2 st.symm su.symm ds
    have key : ∀ {t u}, used x t → used x u → t ≠ s → u ≠ s → A.dir s t ≠ A.dir s u → A.dir s t ≠ a → A.dir t u ≠ i t := by
      intro t u h1 h2 ts us ds a1 e
      have b := (A.split ts us).1 ds
      have p : top (X t) = s := by
        by_contra n
        have m := top1 ts
        have sp := (A.split (Ne.symm n) m.1.symm).2 m.2
        by_cases h : top (X t) = u
        · have := m.2; rw [h] at this; have := A.pos us; have := A.symm u s; have := A.symm t u; have := A.symm t s; linarith
        by_cases q : A.dir (top (X t)) t = A.dir (top (X t)) u
        · rw [q] at sp
          have g := (A.split (Ne.symm n) (Ne.symm h)).1 sp
          have := A.tri t (top (X t)) u; have := m.2; have := A.pos n; have := A.symm t (top (X t)); have := A.symm t s; have := A.symm (top (X t)) s; linarith
        · exact n (links x _ t u h1 h2 m.1.symm (Ne.symm h) q).1
      have k := hi t ts
      beta_reduce at k
      rw [p, i0] at k
      have tr : A.dir t s = A.dir t u := by
        by_contra n
        by_cases tu : t = u
        · exact ds (by rw [tu])
        have := (A.split (Ne.symm ts) (Ne.symm tu)).1 n
        have := A.pos ts; have := A.symm t s; linarith
      exact a1 (k.1 (by rw [tr, e]))
    exact iff_of_false (key h1 h2 st.symm su.symm ds a1) (key h2 h1 su.symm st.symm (Ne.symm ds) a2)
  · have cl : ∀ s, s ≠ t → s ≠ u → A.dir s t = A.dir s u := fun s a b => by by_contra n; exact mid ⟨s, a, b, n⟩
    by_cases b : A.d r t + A.d t u = A.d r u
    · exact down ne cl b
    by_cases b' : A.d r u + A.d u t = A.d r t
    · exact (down (Ne.symm ne) (fun s a b => (cl s b a).symm) b').symm
    have tr : t ≠ r := fun e => b (by rw [e, A.self, zero_add])
    have ur : u ≠ r := fun e => b' (by rw [e, A.self, zero_add])
    have dt : A.dir t r = A.dir t u := by by_contra n; exact b ((A.split tr.symm (Ne.symm ne)).1 n)
    have du : A.dir u r = A.dir u t := by by_contra n; exact b' ((A.split ur.symm ne).1 n)
    have sub : ∀ {t u}, t ≠ u → (∀ s, s ≠ t → s ≠ u → A.dir s t = A.dir s u) → ¬ A.d r u + A.d u t = A.d r t → ∀ s ∈ X t, s ∈ X u := by
      intro t u ne cl b' s hs
      have su : s ≠ u := fun e => b' (by rw [← e]; exact hs.2)
      refine ⟨su, ?_⟩
      by_cases sr : s = r
      · rw [sr, A.self, zero_add]
      have := (A.split (Ne.symm sr) hs.1.symm).2 hs.2
      rw [cl s hs.1 su] at this
      exact (A.split (Ne.symm sr) su.symm).1 this
    have XX : X t = X u := Set.Subset.antisymm (sub ne cl b') (sub (Ne.symm ne) (fun s a b => (cl s b a).symm) b)
    have k := hi t tr; have l := hi u ur
    beta_reduce at k l
    have m := top1 tr
    have m' := (top1 ur).1
    rw [← XX] at l m'
    rw [← cl _ m.1 m'] at l
    rw [← dt, ← du, eq_comm, k, ← l, eq_comm]
end DyadicBranches
