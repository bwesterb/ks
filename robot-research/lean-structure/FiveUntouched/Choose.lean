import FiveUntouched.Check

/-!
# Choices of words and the least costs
-/


namespace FiveUntouched
namespace Chk

def mx (a b : ℕ) : ℕ := bif Nat.ble a b then b else a
theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  cases h : Nat.ble a b
  · have : ¬a ≤ b := fun h' => by rw [← Nat.ble_eq, h] at h'; simp at h'
    show a = _; omega
  · rw [Nat.ble_eq] at h; show b = _; omega

abbrev Occ := Mono × List Step

/-- For every line of `ls`: pairs that are surely different, and their total cost. -/
abbrev St := List (List (Mono × ℕ) × ℕ)

def addS (poss : Mono → Bool) (s : Step) : List (Fin 4) → St → St
  | k :: ls, q :: st => bif Nat.beq k.val s.1.val then
      (bif q.1.all (fun U => !poss (mul s.2.1 (inv U.1))) then (s.2 :: q.1, Nat.add s.2.2 q.2) :: st else q :: st)
      else q :: addS poss s ls st
  | _, st => st

def addW (poss : Mono → Bool) (ls : List (Fin 4)) : List Step → St → St
  | [], st => st
  | s :: w, st => addW poss ls w (addS poss s ls st)

def spend : List (Fin 4) → St → List ℕ
  | l :: ls, q :: st => mx (bif Nat.beq l.val 3 then 2 else 0) q.2 :: spend ls st
  | _, _ => []

def leV : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: a, y :: b => Nat.ble x y && leV a b
  | _, _ => false

def tot : List ℕ → ℕ
  | [] => 0
  | x :: a => Nat.add x (tot a)

def dfs (poss : Mono → Bool) (ls : List (Fin 4)) (cap : ℕ) : List (List Occ) → List Mono → St → List (List ℕ) → List (List ℕ)
  | [], _, st, acc => spend ls st :: acc
  | O :: Os, ch, st, acc => O.foldl (fun acc w =>
      bif ch.all (fun u => poss (mul w.1 u) && poss (mul w.1 (inv u))) then
        let st' := addW poss ls w.2 st
        let v := spend ls st'
        bif Nat.ble (tot v) cap then
          bif acc.any (fun u => leV u v) then acc else dfs poss ls cap Os (w.1 :: ch) st' acc
        else acc
      else acc) acc

/-- As `dfs`, but the pairs on line 3 (the last of `ls`) are kept, and only equal results are dropped. -/
abbrev XV := List ℕ × List (Mono × ℕ)

def cut (ls : List (Fin 4)) (st : St) : XV := (spend ls (st.take 3), (st.drop 3).flatMap fun q => q.1)

def dfsX (poss : Mono → Bool) (ls : List (Fin 4)) (cap : ℕ) : List (List Occ) → List Mono → St → List XV → List XV
  | [], _, st, acc => bif acc.any (fun u => decide (u = cut ls st)) then acc else cut ls st :: acc
  | O :: Os, ch, st, acc => O.foldl (fun acc w =>
      bif ch.all (fun u => poss (mul w.1 u) && poss (mul w.1 (inv u))) then
        let st' := addW poss ls w.2 st
        bif Nat.ble (tot (spend ls st')) cap then dfsX poss ls cap Os (w.1 :: ch) st' acc else acc
      else acc) acc

/-- Which roots a choice allows. -/
def alb (ρ l : Fin 4) (σ : Bool) : Bool :=
  l == 1 || (ρ == 0 && l == 0) || (ρ == 1 && l == 2) || (ρ == 2 && (l == 0 || l == 2) && σ) ||
    (ρ == 3 && (l == 0 || l == 2) && !σ)

theorem alb_iff {ρ l : Fin 4} {σ : Bool} (h : Al ρ l σ) : alb ρ l σ = true := by
  unfold Al at h; unfold alb; revert ρ l σ; decide

abbrev Wd := Fin 4 × Fin 4 × List Step × Mono

def occ (ws : List Wd) (ρ : Fin 4) : List Occ := ws.flatMap fun w =>
  (if alb ρ w.1 true && alb ρ w.2.1 false then [(w.2.2.2, w.2.2.1)] else []) ++
    (if alb ρ w.1 false && alb ρ w.2.1 true then [(w.2.2.2, w.2.2.1.map fun s => (s.1, inv s.2.1, s.2.2))] else [])

def three : List (Fin 4) := [0, 1, 2]

def allWords (D : Fin 4 → Fin 4 → Mono) (G : Fin 4 → Mono) (ls : List (Fin 4)) (cap : ℕ) : List Wd :=
  three.flatMap fun a => three.flatMap fun z => (words D G ls cap a z).map fun w => (a, z, w)

def prep (poss unit : Mono → Bool) (hl : Fin 4 → Bool) (rhos : List (Fin 4)) (ws : List Wd) : List (List Occ) :=
  let ws' := ws.filter fun w => poss w.2.2.2 && !(w.2.2.1.any fun s => hl s.1 && unit s.2.1 && Nat.ble 1 s.2.2)
  rhos.map (occ ws')

def vecs (poss unit : Mono → Bool) (hl : Fin 4 → Bool) (rhos : List (Fin 4)) (ls : List (Fin 4)) (cap : ℕ) (ws : List Wd) :
    List (List ℕ) :=
  let Os := prep poss unit hl rhos ws
  if Os.any (fun O => O.isEmpty) then [] else dfs poss ls cap Os [] (ls.map fun _ => ([], 0)) []

def vecsX (poss unit : Mono → Bool) (hl : Fin 4 → Bool) (rhos : List (Fin 4)) (ls : List (Fin 4)) (cap : ℕ) (ws : List Wd) : List XV :=
  let Os := prep poss unit hl rhos ws
  if Os.any (fun O => O.isEmpty) then [] else dfsX poss ls cap Os [] (ls.map fun _ => ([], 0)) []

section
variable {poss : Mono → Bool} {f : List ℝ} (hf : Pos f) (hp : ∀ a, val f a = 1 → poss a = true)
  {m : Fin 4 → ℝ → ℕ} {n : Fin 4 → ℕ} {ls : List (Fin 4)}
include hf hp

/-- The occurrences that are really there. -/
def OK (f : List ℝ) (m : Fin 4 → ℝ → ℕ) (w : Occ) : Prop := val f w.1 = 1 ∧ ∀ s ∈ w.2, s.2.2 ≤ m s.1 (val f s.2.1)

/-- Componentwise bound. -/
def Dom (n : Fin 4 → ℕ) (ls : List (Fin 4)) (v : List ℕ) : Prop := List.Forall₂ (fun x l => x ≤ n l) v ls

/-- The state is a lower bound: on every line different values with total cost at most what is there. -/
def Inv (f : List ℝ) (m : Fin 4 → ℝ → ℕ) (ls : List (Fin 4)) (st : St) : Prop :=
  List.Forall₂ (fun l q => (q.1.map fun p => val f p.1).Nodup ∧ (∀ p ∈ q.1, p.2 ≤ m l (val f p.1)) ∧ q.2 ≤ (q.1.map Prod.snd).sum) ls st

theorem addS_inv {s : Step} (hs : s.2.2 ≤ m s.1 (val f s.2.1)) {st : St} (h : Inv f m ls st) : Inv f m ls (addS poss s ls st) := by
  unfold Inv at *
  induction h with
  | nil => exact .nil
  | @cons l q ls st h1 h2 ih =>
    simp only [addS, Bool.cond_eq_ite]
    split_ifs with e1 e2
    · have e : l = s.1 := Fin.ext (Nat.eq_of_beq_eq_true e1)
      refine .cons ⟨?_, ?_, ?_⟩ h2
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hin => ?_, h1.1⟩
        obtain ⟨U, hU, e⟩ := List.mem_map.1 hin
        have h3 := List.all_eq_true.1 e2 U hU
        rw [hp _ (by rw [val_mul hf, val_inv, ← e, mul_inv_cancel₀ (val_pos hf _).ne'])] at h3
        simp at h3
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rw [e]; exact hs
        · exact h1.2.1 p hp
      · rw [List.map_cons, List.sum_cons]; exact Nat.add_le_add_left h1.2.2 _
    · exact .cons h1 h2
    · exact .cons h1 ih

theorem addW_inv : ∀ {w : List Step} {st : St}, (∀ s ∈ w, s.2.2 ≤ m s.1 (val f s.2.1)) → Inv f m ls st → Inv f m ls (addW poss ls w st) := by
  intro w
  induction w with
  | nil => intro st _ h; exact h
  | cons s w ih => intro st hw h; exact ih (fun s hs => hw s (by simp [hs])) (addS_inv hf hp (hw s (by simp)) h)

omit hf hp in
theorem spend_dom (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (h3 : 3 ∈ ls → 2 ≤ n 3) {st : St}
    (h : Inv f m ls st) : Dom n ls (spend ls st) := by
  unfold Inv at h
  unfold Dom
  induction h with
  | nil => exact .nil
  | @cons l q ls st h1 h2 ih =>
    refine .cons ?_ (ih (fun l hl => hb l (by simp [hl])) fun h => h3 (by simp [h]))
    rw [mx_eq]
    refine Nat.max_le.2 ⟨?_, ?_⟩
    · rw [Bool.cond_eq_ite]
      split_ifs with h
      · have : l = 3 := Fin.ext (Nat.eq_of_beq_eq_true h)
        subst this; exact h3 (by simp)
      · exact Nat.zero_le _
    · refine h1.2.2.trans ?_
      refine le_trans ?_ (hb l (by simp) (q.1.map fun p => val f p.1).toFinset)
      rw [List.sum_toFinset _ h1.1, List.map_map]
      exact List.sum_le_sum h1.2.1

omit hf hp in
theorem leV_dom {u v : List ℕ} (h : leV u v = true) (hv : Dom n ls v) : Dom n ls u := by
  unfold Dom at *
  induction hv generalizing u with
  | nil =>
    cases u with
    | nil => exact .nil
    | cons x u => simp [leV] at h
  | cons h1 h2 ih =>
    cases u with
    | nil => simp [leV] at h
    | cons x u =>
      simp only [leV, Bool.and_eq_true, Nat.ble_eq] at h
      exact .cons (h.1.trans h1) (ih h.2)

omit hf hp in
theorem dom_tot : ∀ {ls : List (Fin 4)} {v : List ℕ}, Dom n ls v → tot v ≤ (ls.map n).sum := by
  intro ls v h
  unfold Dom at h
  induction h with
  | nil => simp [tot]
  | cons h1 h2 ih => simp only [tot, List.map_cons, List.sum_cons]; exact add_le_add h1 ih

omit hf hp in
/-- Nothing is lost in the list of vectors. -/
theorem dfs_mono {cap : ℕ} : ∀ (Os : List (List Occ)) (ch : List Mono) (st : St) (acc : List (List ℕ)),
    ∀ u ∈ acc, u ∈ dfs poss ls cap Os ch st acc := by
  intro Os
  induction Os with
  | nil => intro ch st acc u hu; exact List.mem_cons_of_mem _ hu
  | cons O Os ih =>
    intro ch st acc
    simp only [dfs, Bool.cond_eq_ite]
    induction O generalizing acc with
    | nil => exact fun u hu => hu
    | cons w O ihO =>
      simp only [List.foldl_cons]
      split_ifs
      · exact ihO _
      · exact fun u hu => ihO _ u (ih _ _ _ u hu)
      · exact ihO _
      · exact ihO _

theorem dfs_sound (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (h3 : 3 ∈ ls → 2 ≤ n 3) {cap : ℕ}
    (hcap : (ls.map n).sum ≤ cap) : ∀ (Os : List (List Occ)) (ch : List Mono) (st : St) (acc : List (List ℕ)),
    (∀ e ∈ ch, val f e = 1) → Inv f m ls st → (∀ O ∈ Os, ∃ w ∈ O, OK f m w) → ∃ u ∈ dfs poss ls cap Os ch st acc, Dom n ls u := by
  intro Os
  induction Os with
  | nil => intro ch st acc _ hi _; exact ⟨_, List.mem_cons_self .., spend_dom hb h3 hi⟩
  | cons O Os ih =>
    intro ch st acc hc hi hO
    obtain ⟨w, hw, hOK⟩ := hO O (by simp)
    simp only [dfs, Bool.cond_eq_ite]
    have hO' : ∀ O ∈ Os, ∃ w ∈ O, OK f m w := fun O h => hO O (by simp [h])
    clear hO
    induction O generalizing acc with
    | nil => simp at hw
    | cons w' O ihO =>
      simp only [List.foldl_cons]
      have keep : ∀ (acc' : List (List ℕ)), ∀ u ∈ acc', u ∈ dfs poss ls cap (O :: Os) ch st acc' := dfs_mono _ _ _
      simp only [dfs, Bool.cond_eq_ite] at keep
      by_cases e : w' = w
      · subst e
        have hi' := addW_inv hf hp hOK.2 hi
        have hd := spend_dom hb h3 hi'
        have c1 : ch.all (fun u => poss (mul w'.1 u) && poss (mul w'.1 (inv u))) = true := by
          rw [List.all_eq_true]
          intro u hu
          rw [hp _ (by rw [val_mul hf, hOK.1, hc u hu, one_mul]),
            hp _ (by rw [val_mul hf, val_inv, hOK.1, hc u hu, inv_one, one_mul])]; rfl
        have c2 : Nat.ble (tot (spend ls (addW poss ls w'.2 st))) cap = true := by rw [Nat.ble_eq]; exact (dom_tot hd).trans hcap
        rw [ite_eq_left c1, ite_eq_left c2]
        split_ifs with h5
        · obtain ⟨u, hu, h6⟩ := List.any_eq_true.1 h5
          exact ⟨u, keep _ u hu, leV_dom h6 hd⟩
        · obtain ⟨u, hu, h6⟩ := ih (w'.1 :: ch) _ acc (by
            intro u hu
            rcases List.mem_cons.1 hu with rfl | hu
            · exact hOK.1
            · exact hc u hu) hi' hO'
          exact ⟨u, keep _ u hu, h6⟩
      · have hw' : w ∈ O := (List.mem_cons.1 hw).resolve_left fun h => e h.symm
        split_ifs <;> exact ihO _ hw'

/-- What a kept result says. -/
def OKX (f : List ℝ) (m : Fin 4 → ℝ → ℕ) (n : Fin 4 → ℕ) (u : XV) : Prop :=
  Dom n [0, 1, 2] u.1 ∧ (u.2.map fun p => val f p.1).Nodup ∧ ∀ p ∈ u.2, p.2 ≤ m 3 (val f p.1)

omit hf hp in
theorem dfsX_mono {cap : ℕ} : ∀ (Os : List (List Occ)) (ch : List Mono) (st : St) (acc : List XV),
    ∀ u ∈ acc, u ∈ dfsX poss ls cap Os ch st acc := by
  intro Os
  induction Os with
  | nil =>
    intro ch st acc u hu
    simp only [dfsX, Bool.cond_eq_ite]
    split_ifs
    · exact hu
    · exact List.mem_cons_of_mem _ hu
  | cons O Os ih =>
    intro ch st acc
    simp only [dfsX, Bool.cond_eq_ite]
    induction O generalizing acc with
    | nil => exact fun u hu => hu
    | cons w O ihO =>
      simp only [List.foldl_cons]
      split_ifs
      · exact fun u hu => ihO _ u (ih _ _ _ u hu)
      · exact ihO _
      · exact ihO _

omit hf hp in
theorem cut_ok (hb : ∀ l ∈ [0, 1, 2, 3], ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) {st : St} (h : Inv f m [0, 1, 2, 3] st) :
    OKX f m n (cut [0, 1, 2, 3] st) := by
  unfold Inv at h
  match st, h with
  | [a, b, c, d], .cons h0 (.cons h1 (.cons h2 (.cons h3 .nil))) =>
    refine ⟨?_, ?_, ?_⟩
    · exact spend_dom (ls := [0, 1, 2]) (st := [a, b, c]) (fun l hl => hb l (by revert hl; revert l; decide))
        (fun h => absurd h (by decide)) (.cons h0 (.cons h1 (.cons h2 .nil)))
    · show ((d.1 ++ []).map _).Nodup; rw [List.append_nil]; exact h3.1
    · show ∀ p ∈ d.1 ++ [], _; rw [List.append_nil]; exact h3.2.1

theorem dfsX_sound (hls : ls = [0, 1, 2, 3]) (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (h3 : 3 ∈ ls → 2 ≤ n 3) {cap : ℕ}
    (hcap : (ls.map n).sum ≤ cap) : ∀ (Os : List (List Occ)) (ch : List Mono) (st : St) (acc : List XV),
    (∀ e ∈ ch, val f e = 1) → Inv f m ls st → (∀ O ∈ Os, ∃ w ∈ O, OK f m w) → ∃ u ∈ dfsX poss ls cap Os ch st acc, OKX f m n u := by
  intro Os
  induction Os with
  | nil =>
    intro ch st acc _ hi _
    have hk : OKX f m n (cut ls st) := by subst hls; exact cut_ok hb hi
    simp only [dfsX, Bool.cond_eq_ite]
    split_ifs with h
    · obtain ⟨u, hu, e⟩ := List.any_eq_true.1 h
      rw [decide_eq_true_eq] at e; subst e; exact ⟨_, hu, hk⟩
    · exact ⟨_, List.mem_cons_self .., hk⟩
  | cons O Os ih =>
    intro ch st acc hc hi hO
    obtain ⟨w, hw, hOK⟩ := hO O (by simp)
    simp only [dfsX, Bool.cond_eq_ite]
    have hO' : ∀ O ∈ Os, ∃ w ∈ O, OK f m w := fun O h => hO O (by simp [h])
    clear hO
    induction O generalizing acc with
    | nil => simp at hw
    | cons w' O ihO =>
      simp only [List.foldl_cons]
      have keep : ∀ (acc' : List XV), ∀ u ∈ acc', u ∈ dfsX poss ls cap (O :: Os) ch st acc' := dfsX_mono _ _ _
      simp only [dfsX, Bool.cond_eq_ite] at keep
      by_cases e : w' = w
      · subst e
        have hi' := addW_inv hf hp hOK.2 hi
        have hd := spend_dom hb h3 hi'
        have c1 : ch.all (fun u => poss (mul w'.1 u) && poss (mul w'.1 (inv u))) = true := by
          rw [List.all_eq_true]
          intro u hu
          rw [hp _ (by rw [val_mul hf, hOK.1, hc u hu, one_mul]),
            hp _ (by rw [val_mul hf, val_inv, hOK.1, hc u hu, inv_one, one_mul])]; rfl
        have c2 : Nat.ble (tot (spend ls (addW poss ls w'.2 st))) cap = true := by rw [Nat.ble_eq]; exact (dom_tot hd).trans hcap
        rw [ite_eq_left c1, ite_eq_left c2]
        obtain ⟨u, hu, h6⟩ := ih (w'.1 :: ch) _ acc (by
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hOK.1
          · exact hc u hu) hi' hO'
        exact ⟨u, keep _ u hu, h6⟩
      · have hw' : w ∈ O := (List.mem_cons.1 hw).resolve_left fun h => e h.symm
        split_ifs <;> exact ihO _ hw'

variable {unit : Mono → Bool} {hl : Fin 4 → Bool} {rhos : List (Fin 4)} {cap : ℕ} {D : Fin 4 → Fin 4 → Mono} {G : Fin 4 → Mono}
  {g : Fin 4 → ℝ} {D' : Fin 4 → Fin 4 → ℝ}

/-- Every choice of roots has a word in the prepared lists. -/
theorem prep_sound (hu : ∀ l a, hl l = true → unit a = true → val f a = 1) (hl1 : ∀ l, hl l = true → m l 1 = 0)
    (hG : ∀ l, l ≠ 3 → g l = val f (G l)) (hD : ∀ a ∈ ls, ∀ b ∈ ls, a ≠ b → D' a b = val f (D a b)) (h012 : ∀ l : Fin 4, l ≠ 3 → l ∈ ls)
    (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (hnd : ls.Nodup) (hcap : (ls.map n).sum ≤ cap)
    (hW : ∀ ρ ∈ rhos, ∃ (a z : Fin 4) (σ : Bool) (L : List (Fin 4)),
      (∀ l ∈ L, l ∈ ls) ∧ Al ρ a σ ∧ Al ρ z (!σ) ∧ Run g D' m σ z (g a) a true L) :
    ∀ O ∈ prep poss unit hl rhos (allWords D G ls cap), ∃ w ∈ O, OK f m w := by
  have al3 : ∀ {ρ l : Fin 4} {σ : Bool}, Al ρ l σ → l ≠ 3 := by unfold Al; decide
  have mem3 : ∀ {l : Fin 4}, l ≠ 3 → l ∈ three := by unfold three; decide
  unfold prep
  simp only
  set ws' := (allWords D G ls cap).filter fun w => poss w.2.2.2 && !(w.2.2.1.any fun s => hl s.1 && unit s.2.1 && Nat.ble 1 s.2.2) with hws
  have key : ∀ ρ ∈ rhos, ∃ w ∈ occ ws' ρ, OK f m w := by
    intro ρ hρ
    obtain ⟨a, z, σ, L, k1, k2, k3, k4⟩ := hW ρ hρ
    obtain ⟨w, hw, t1, t2⟩ := words_complete (cap := cap) hf (fun l _ h => hG l h) hD hb (by rwa [List.sum_toFinset _ hnd])
      (h012 a (al3 k2)) (h012 z (al3 k3)) (al3 k2) (al3 k3) k1 k4
    have hin : (a, z, w) ∈ ws' := by
      rw [hws, List.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold allWords
        exact List.mem_flatMap.2 ⟨a, mem3 (al3 k2), List.mem_flatMap.2 ⟨z, mem3 (al3 k3), List.mem_map.2 ⟨w, hw, rfl⟩⟩⟩
      · rw [Bool.and_eq_true, Bool.not_eq_true', hp _ t1]
        refine ⟨rfl, ?_⟩
        rw [List.any_eq_false]
        intro s hs h
        simp only [Bool.and_eq_true, Nat.ble_eq] at h
        have := t2 s hs
        rw [hu _ _ h.1.1 h.1.2, show sg σ 1 = 1 by unfold sg; split_ifs <;> simp, hl1 _ h.1.1] at this
        omega
    cases σ with
    | true =>
      refine ⟨(w.2, w.1), List.mem_flatMap.2 ⟨_, hin, List.mem_append_left _ ?_⟩, t1, t2⟩
      rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨alb_iff k2, alb_iff k3⟩)]; simp
    | false =>
      refine ⟨(w.2, w.1.map fun s => (s.1, inv s.2.1, s.2.2)), List.mem_flatMap.2 ⟨_, hin, List.mem_append_right _ ?_⟩, t1, ?_⟩
      · rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨alb_iff k2, alb_iff k3⟩)]; simp
      · intro s hs
        obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
        have := t2 s' hs'
        simp only [val_inv]; exact this
  intro O hO
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hO
  exact key ρ hρ

theorem ne_empty {Os : List (List Occ)} (h : ∀ O ∈ Os, ∃ w ∈ O, OK f m w) : ¬(Os.any (fun O => O.isEmpty) = true) := by
  intro h'
  obtain ⟨O, hO, h'⟩ := List.any_eq_true.1 h'
  obtain ⟨w, hw, -⟩ := h O hO
  rw [List.isEmpty_iff] at h'; rw [h'] at hw; simp at hw

omit hf hp in
theorem inv_nil : Inv f m ls (ls.map fun _ => ([], 0)) := by
  unfold Inv
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro l _; simp

theorem vecs_sound {ws : List Wd} (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (h3 : 3 ∈ ls → 2 ≤ n 3) (hcap : (ls.map n).sum ≤ cap)
    (h : ∀ O ∈ prep poss unit hl rhos ws, ∃ w ∈ O, OK f m w) : ∃ v ∈ vecs poss unit hl rhos ls cap ws, Dom n ls v := by
  unfold vecs
  simp only
  rw [ite_eq_right (ne_empty hf hp h)]
  exact dfs_sound hf hp hb h3 hcap _ _ _ _ (by simp) inv_nil h

theorem vecsX_sound {ws : List Wd} (hls : ls = [0, 1, 2, 3]) (hb : ∀ l ∈ ls, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ n l) (h3 : 3 ∈ ls → 2 ≤ n 3)
    (hcap : (ls.map n).sum ≤ cap) (h : ∀ O ∈ prep poss unit hl rhos ws, ∃ w ∈ O, OK f m w) :
    ∃ v ∈ vecsX poss unit hl rhos ls cap ws, OKX f m n v := by
  unfold vecsX
  simp only
  rw [ite_eq_right (ne_empty hf hp h)]
  exact dfsX_sound hf hp hls hb h3 hcap _ _ _ _ (by simp) inv_nil h
end

end Chk
end FiveUntouched
