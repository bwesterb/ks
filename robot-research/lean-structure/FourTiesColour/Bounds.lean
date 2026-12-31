import FourTiesColour.Tasks

/-!
# From a finished problem to a line of the table

`priv` and `cent`: what remains is to sort the extra neighbours by kind (centres first) and to read off the tables.
-/

open WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (Pairing jc js F2)
open MarkedComparisons (rew pen)

namespace FourTiesColour

/-- The kinds present, centres first; the class of a kind is its place in the list. -/
def Kinds (m q : ℕ) (kc : List Bool) (cs : List ℕ) : Prop :=
  ∀ s : Fin m → Bool, (Finset.univ.filter fun i => s i = true).card = q → (∀ i, kc[kc.idxOf (s i)]? = some (s i)) ∧
    ((∀ i j, i ≤ j → kc.idxOf (s i) ≤ kc.idxOf (s j)) → List.ofFn (fun i => kc.idxOf (s i)) = cs)

instance (m q : ℕ) (kc : List Bool) (cs : List ℕ) : Decidable (Kinds m q kc cs) := by unfold Kinds; exact inferInstance

theorem cnt_perm {m : ℕ} (s : Fin m → Bool) (σ : Equiv.Perm (Fin m)) : cnt (s ∘ σ) = cnt s := by
  unfold cnt
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun i _ j _ h => σ.injective h) fun j hj =>
    ⟨σ.symm j, by simpa using hj, by simp⟩

theorem sum_mult {m : ℕ} (s : Fin m → Bool) : ∑ i, mult (s i) = m + cnt s := by
  have : ∀ i, mult (s i) = 1 + if s i = true then 1 else 0 := fun i => by unfold mult; cases s i <;> norm_num
  simp only [this, Finset.sum_add_distrib, cnt, Finset.card_filter]
  simp

theorem kinds_sort {m q : ℕ} {kc : List Bool} {cs : List ℕ} (K : Kinds m q kc cs) {s : Fin m → Bool} (hq : cnt s = q)
    (σ : Equiv.Perm (Fin m)) (h : Monotone ((fun i => kc.idxOf (s i)) ∘ σ)) : List.ofFn ((fun i => kc.idxOf (s i)) ∘ σ) = cs :=
  (K (s ∘ σ) ((cnt_perm s σ).trans hq)).2 fun _ _ hij => h hij

theorem kinds_get {m q : ℕ} {kc : List Bool} {cs : List ℕ} (K : Kinds m q kc cs) {s : Fin m → Bool} (hq : cnt s = q)
    (f : Bool → List ℕ × ℕ) (i : Fin m) : (kc.map f).getD (kc.idxOf (s i)) ([], 0) = f (s i) := by
  have := (K s hq).1 i
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, this]; rfl

/-- The table and the multiplicity of a kind, at a private ray and at a centre. -/
def kp (b : Bool) : List ℕ × ℕ := if b then (tB, 2) else (tA, 1)
def kz (b : Bool) : List ℕ × ℕ := if b then (tA, 2) else (tC, 1)

theorem priv {t : Task} {m q cap : ℕ} [NeZero m] {ρ : ℝ} (kc : List Bool) {s : Fin m → Bool} (hq : cnt s = q)
    (hL : Dn (fun x => 10 ^ 7 * PromotedCentres.glow ρ 1 (x * hh 384)) t.sem.L) (K : Kinds m q kc t.cs) (hc : t.cl = kc.map kp)
    (hok : t.OK 0 0) (hopt : (t.opts.all fun o => okO m o) = true) (h1 : t.cen = false) (h2 : t.z = false) (h3 : t.lim = 384)
    (h4 : t.ex = 9) (hcap : t.cap = 384 * cap + 931392 * (m + q)) : PrivateBound ρ s (cap : ℝ) := by
  have g := kinds_get K hq kp
  refine private_of_task h1 h2 hL (c := fun i => kc.idxOf (s i)) (fun i => ?_) (fun i => ?_) (kinds_sort K hq)
    (fun o ho => List.all_eq_true.1 hopt o ho) hok ?_ h3 h4
  · show Up _ (tab 384 (t.cl.getD (kc.idxOf (s i)) ([], 0)).1)
    rw [hc, g i]; cases s i
    · exact u_A
    · exact u_B
  · show (((t.cl.getD (kc.idxOf (s i)) ([], 0)).2 : ℕ) : ℝ) = _
    rw [hc, g i]; cases s i <;> norm_num [kp, mult]
  · rw [hcap, sum_mult, hq]; push_cast; ring

theorem pe_sym {H : List ℕ} (hl : H.length = 193) (hs : H.reverse = H) : PE 192 (tab 384 H) := by
  have key : ∀ i, i ≤ 192 → H.getD (192 - i) 0 = H.getD i 0 := by
    intro i hi
    have h1 : i < H.length := by omega
    have h2 : 192 - i < H.length := by omega
    have h3 : i < H.reverse.length := by rw [List.length_reverse]; exact h1
    calc H.getD (192 - i) 0 = H[192 - i] := List.getD_eq_getElem _ _ h2
      _ = H[H.length - 1 - i] := by congr 1; omega
      _ = H.reverse[i] := (List.getElem_reverse h3).symm
      _ = H.reverse.getD i 0 := (List.getD_eq_getElem _ _ h3).symm
      _ = H.getD i 0 := by rw [hs]
  refine ⟨fun k => ?_, (pe384_tab H).even⟩
  have e : fold 384 (k + (192 : ℕ)) = 192 - fold 384 k := by unfold fold; omega
  unfold tab
  rw [e]
  exact key _ (by unfold fold; omega)

theorem pe_Z : PE 192 (tab 384 tZ) := pe_sym (by decide +kernel) (by decide +kernel)

theorem cent {t : Task} {m q cap : ℕ} [NeZero m] (kc : List Bool) {s : Fin m → Bool} (hq : cnt s = q) (hL : t.L = tZ)
    (K : Kinds m q kc t.cs) (hc : t.cl = kc.map kz) (hok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1))
    (hopt : (t.opts.all fun o => okO m o) = true) (h1 : t.cen = true) (h2 : t.z = false) (h3 : t.lim = 384)
    (h4 : t.ex = 9) (hcap : t.cap = 384 * cap + 1862784 * (m + q)) : CentreBound s (cap : ℝ) := by
  have g := kinds_get K hq kz
  have eL : t.sem.L = tab 384 tZ := by show tab 384 t.L = _; rw [hL]
  refine centre_of_task h1 h2 (by rw [eL]; exact d_Z) (by rw [eL]; exact pe_Z) (c := fun i => kc.idxOf (s i)) (fun i => ?_)
    (fun i => ?_) (kinds_sort K hq) (fun o ho => List.all_eq_true.1 hopt o ho) hok h3 h4 ?_
  · show Up _ (tab 384 (t.cl.getD (kc.idxOf (s i)) ([], 0)).1)
    rw [hc, g i]; cases s i
    · exact u_C
    · exact u_A
  · show (((t.cl.getD (kc.idxOf (s i)) ([], 0)).2 : ℕ) : ℝ) = _
    rw [hc, g i]; cases s i <;> norm_num [kz, mult]
  · rw [hcap, sum_mult, hq]; push_cast; ring

end FourTiesColour
