import FiveUntouched.Box

/-!
# No further pair: twelve free rays are needed (math-model 024c), by a kernel computation
-/


namespace FiveUntouched
namespace Chk

/-- A tree of boxes: at a leaf the orders used and the cost limit for one orientation. -/
inductive T where
  | l (os : List (Fin 3)) (cap : ℕ)
  | s (k : ℕ) (a b : T)

def treeA : T := (.s 0 (.s 1 (.s 0 (.l [1] 5) (.l [2] 5)) (.s 0 (.s 1 (.l [1] 5) (.s 0 (.l [1] 5) (.l [1] 5))) (.s 1 (.s 0 (.l [1] 5) (.l [1] 5)) (.l [2] 5)))) (.s 1 (.s 0 (.s 1 (.l [1] 5) (.s 0 (.l [2] 5) (.l [1] 5))) (.s 1 (.l [1] 5) (.s 0 (.l [1] 5) (.l [1] 5)))) (.s 0 (.s 1 (.s 0 (.l [1] 5) (.l [1] 5)) (.s 0 (.s 1 (.l [2] 5) (.l [2] 5)) (.s 1 (.s 0 (.l [2] 5) (.s 1 (.l [1] 5) (.s 0 (.l [0] 5) (.l [0] 5)))) (.s 0 (.s 1 (.l [2] 5) (.s 0 (.l [1] 5) (.s 1 (.l [1] 5) (.l [2] 5)))) (.s 1 (.s 0 (.s 1 (.l [0] 5) (.s 0 (.l [1] 5) (.l [0] 5))) (.s 1 (.l [0] 5) (.l [0] 5))) (.s 0 (.s 1 (.l [1] 5) (.s 0 (.s 1 (.l [1] 5) (.l [0, 1] 7)) (.s 1 (.l [0, 1] 7) (.l [0, 1] 7)))) (.s 1 (.s 0 (.l [0] 5) (.l [0] 5)) (.s 0 (.s 1 (.l [0] 5) (.l [0, 1] 7)) (.l [0] 5))))))))) (.s 1 (.s 0 (.l [1] 5) (.l [1] 5)) (.s 0 (.s 1 (.s 0 (.s 1 (.l [1] 5) (.s 0 (.s 1 (.l [1] 5) (.s 0 (.l [2] 5) (.l [1] 5))) (.s 1 (.l [1] 5) (.l [1] 5)))) (.s 1 (.l [1] 5) (.s 0 (.l [1] 5) (.l [0] 5)))) (.s 0 (.s 1 (.s 0 (.s 1 (.s 0 (.l [1] 5) (.l [1] 5)) (.s 0 (.l [1] 5) (.l [1] 5))) (.s 1 (.l [1] 5) (.l [2] 5))) (.s 0 (.s 1 (.l [0] 5) (.l [0] 5)) (.l [2] 5))) (.s 1 (.s 0 (.l [2] 5) (.l [2] 5)) (.l [2] 5)))) (.s 1 (.s 0 (.s 1 (.l [1] 5) (.l [2] 5)) (.l [0] 5)) (.l [2] 5)))))))

def treeH : T := (.s 0 (.s 0 (.l [1] 5) (.l [1] 5)) (.s 0 (.s 0 (.l [1] 5) (.l [1] 5)) (.s 0 (.s 0 (.l [1] 5) (.s 0 (.l [1] 5) (.l [1] 5))) (.s 0 (.l [0] 5) (.l [0] 5)))))

def hlA (half : Bool) (o : Fin 3) (l : Fin 4) : Bool := half && (!(l == 3) && idx o l == 0)
def rhosA (half : Bool) : List (Fin 4) := if half then [2, 3] else [2, 3, 0, 1]

def W5 : List (List Wd) := eval% (List.finRange 3).map fun o => allWords (DD o) (GG o) three 5
def W7 : List (List Wd) := eval% (List.finRange 3).map fun o => allWords (DD o) (GG o) three 7
/-- The lists of words, written out. -/
def WA (cap : ℕ) (o : Fin 3) : List Wd := bif Nat.beq cap 5 then W5.getD o.val [] else bif Nat.beq cap 7 then W7.getD o.val [] else
  allWords (DD o) (GG o) three cap
set_option maxRecDepth 100000 in
theorem WA_eq (cap : ℕ) (o : Fin 3) : WA cap o = allWords (DD o) (GG o) three cap := by
  have h5 : ∀ o : Fin 3, W5.getD o.val [] = allWords (DD o) (GG o) three 5 := by
    intro o; revert o; rw [Fin.forall_fin_succ, Fin.forall_fin_two]; refine ⟨?_, ?_, ?_⟩ <;> kernel_refl
  have h7 : ∀ o : Fin 3, W7.getD o.val [] = allWords (DD o) (GG o) three 7 := by
    intro o; revert o; rw [Fin.forall_fin_succ, Fin.forall_fin_two]; refine ⟨?_, ?_, ?_⟩ <;> kernel_refl
  unfold WA
  rw [Bool.cond_eq_ite, Bool.cond_eq_ite]
  split_ifs with a b
  · rw [Nat.eq_of_beq_eq_true a, h5]
  · rw [Nat.eq_of_beq_eq_true b, h7]
  · rfl

def VA (half : Bool) (b : List (ℕ × ℕ)) (cap : ℕ) (o : Fin 3) : List (List ℕ) :=
  vecs (possB b (!half)) unitB (hlA half o) (rhosA half) three cap (WA cap o)

def keysA (o : Fin 3) (e : Fin 4) : List ℕ := three.map fun l => 2 * (idx o l).val + (par (turns e l)).val

def leafA (half : Bool) (b : List (ℕ × ℕ)) (os : List (Fin 3)) (cap : ℕ) : Bool :=
  Nat.ble 11 (2 * cap + 1) && (!half || os.all fun o => !(o == 2)) &&
    os.all (fun o => (VA half b cap o).all fun v => Nat.ble (12 - (cap + 1)) (tot v)) &&
    jn 11 (os.flatMap fun o => [(keysA o 0, VA half b cap o), (keysA o 1, VA half b cap o)]) [0, 0, 0, 0, 0, 0]

def runA : T → ℕ → ℕ → ℕ → ℕ → Bool
  | .l os cap, rl, rh, tl, th => leafA false (bx rl rh tl th []) os cap
  | .s k a b, rl, rh, tl, th =>
      if k == 0 then runA a rl ((rl + rh) / 2) tl th && runA b ((rl + rh) / 2) rh tl th
      else runA a rl rh tl ((tl + th) / 2) && runA b rl rh ((tl + th) / 2) th

/-- The boxes with `c 0 = 1/2`, i.e. `r = 1/(1+t)`. -/
def runH : T → ℕ → ℕ → Bool
  | .l os cap, tl, th => leafA true (bx (S * S / (S + th)) (S * S / (S + tl) + 1) tl th []) os cap
  | .s _ a b, tl, th => runH a tl ((tl + th) / 2) && runH b ((tl + th) / 2) th

theorem three_ne : ∀ l ∈ three, l ≠ 3 := by unfold three; decide
theorem mem_three : ∀ l : Fin 4, l ≠ 3 → l ∈ three := by unfold three; decide

theorem keys_le {N : Fin 3 → Fin 2 → ℕ} {n : ℕ → ℕ} (hn : ∀ i s, n (2 * i.val + s.val) = N i s) (o : Fin 3) (e : Fin 4) {ls : List (Fin 4)} {v : List ℕ}
    (h : Dom (fun l => N (idx o l) (par (turns e l))) ls v) :
    List.Forall₂ (fun v k => v ≤ n k) v (ls.map fun l => 2 * (idx o l).val + (par (turns e l)).val) := by
  rw [List.forall₂_map_right_iff]
  exact h.imp fun a b h => by rw [hn]; exact h

theorem split_sum (N : Fin 3 → Fin 2 → ℕ) (o : Fin 3) :
    (three.map fun l => N (idx o l) (par (turns 0 l))).sum + (three.map fun l => N (idx o l) (par (turns 1 l))).sum = ∑ i, ∑ s, N i s := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases o
  · show N 0 0 + (N 1 1 + (N 2 0 + 0)) + (N 0 1 + (N 1 0 + (N 2 1 + 0))) = _; ring
  · show N 1 0 + (N 2 1 + (N 0 0 + 0)) + (N 1 1 + (N 2 0 + (N 0 1 + 0))) = _; ring
  · show N 2 0 + (N 0 1 + (N 1 0 + 0)) + (N 2 1 + (N 0 0 + (N 1 1 + 0))) = _; ring

theorem leafA_sound {c : Fin 3 → ℝ} {N : Fin 3 → Fin 2 → ℕ} (hc : Heights c)
    (h : ∀ (o : Fin 3) (e : Fin 2), (c 0 = 1 / 2 → o ≠ 2) →
      ∃ m, Lines c N o e m ∧ Words (c 0 = 1 / 2) False (hn c o) (dc c 0 0 0 o) m)
    (hT : ∑ i, ∑ s, N i s ≤ 11) {half : Bool} (hh : half = true ↔ c 0 = 1 / 2) {b : List (ℕ × ℕ)} (hb : Bd (ff c []) b)
    {os : List (Fin 3)} {cap : ℕ} (hl : leafA half b os cap = true) : False := by
  have he : Pos ([] : List ℝ) := by intro x hx; simp at hx
  have hf := ff_pos hc he
  unfold leafA at hl
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  have ho : ∀ o ∈ os, c 0 = 1 / 2 → o ≠ 2 := by
    intro o hos hc2
    rw [hh.2 hc2] at h2
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h2
    simpa using h2 o hos
  -- vectors for one orientation
  have key : ∀ o ∈ os, ∀ e : Fin 2, (three.map fun l => N (idx o l) (par (turns (e.castLE (by norm_num)) l))).sum ≤ cap →
      ∃ v ∈ VA half b cap o, Dom (fun l => N (idx o l) (par (turns (e.castLE (by norm_num)) l))) three v := by
    intro o hos e hcap
    obtain ⟨m, m1, m2⟩ := h o e (ho o hos)
    unfold VA; rw [WA_eq]
    have hp : ∀ a, val (ff c []) a = 1 → possB b (!half) a = true := possB_sound hf hb (fun h hp => by
        have := hh.2 ((half_prod hc).1 hp); rw [this] at h; simp at h)
    have hbd : ∀ l ∈ three, ∀ Z : Finset ℝ, ∑ X ∈ Z, m l X ≤ N (idx o l) (par (turns (e.castLE (by norm_num)) l)) :=
      fun l hl => m1.bound l (three_ne l hl)
    refine vecs_sound hf hp (m := m) hbd (by unfold three; intro h; exact absurd h (by decide)) hcap ?_
    refine prep_sound hf hp (m := m) (g := hn c o) (D' := dc c 0 0 0 o) ?_ ?_ (fun l _ => val_GG hc he o l) ?_ (by unfold three; decide) hbd
      (by unfold three; decide) hcap ?_
    · intro l a hl ha
      simp only [hlA, Bool.and_eq_true] at hl
      exact unitB_sound hf ((half_prod hc).2 (hh.1 hl.1)) a ha
    · intro l hl
      simp only [hlA, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hl
      exact m1.half (hh.1 hl.1) l hl.2.1 hl.2.2
    · intro a ha b' hb' _
      exact val_DD hc he 0 0 0 o (three_ne a ha) (three_ne b' hb')
    · intro ρ hρ
      obtain ⟨a, z, σ, L, k1, k2, k3, k4⟩ := m2 ρ fun h5 => by
        rw [hh.2 h5] at hρ; simpa [rhosA] using hρ
      exact ⟨a, z, σ, L, fun l hl => (k1 l hl).elim (mem_three l) False.elim, k2, k3, k4⟩
  have sp := split_sum N
  have key2 : ∀ o ∈ os, ∀ e : Fin 2, ∃ v ∈ VA half b cap o, Dom (fun l => N (idx o l) (par (turns (e.castLE (by norm_num)) l))) three v := by
    intro o hos e
    refine key o hos e ?_
    by_contra hgt
    have hs := sp o
    obtain ⟨e', he'⟩ : ∃ e' : Fin 2, (three.map fun l => N (idx o l) (par (turns (e.castLE (by norm_num)) l))).sum +
        (three.map fun l => N (idx o l) (par (turns (e'.castLE (by norm_num)) l))).sum = ∑ i, ∑ s, N i s := by
      fin_cases e
      · exact ⟨1, hs⟩
      · exact ⟨0, by rw [add_comm]; exact hs⟩
    obtain ⟨v, hv, hd⟩ := key o hos e' (by omega)
    have a1 := h3 o hos v hv
    have a2 := dom_tot hd
    omega
  let n : ℕ → ℕ := fun k => N ⟨k / 2 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  have hn : ∀ (i : Fin 3) (s : Fin 2), n (2 * i.val + s.val) = N i s := by
    intro i s
    show N ⟨(2 * i.val + s.val) / 2 % 3, _⟩ ⟨(2 * i.val + s.val) % 2, _⟩ = N i s
    congr 1
    · apply Fin.ext; show (2 * i.val + s.val) / 2 % 3 = i.val; omega
    · apply Fin.ext; show (2 * i.val + s.val) % 2 = s.val; omega
  have := jn_sound (n := n) h4 (by simp [DomN]) (by
    intro p hp
    obtain ⟨o, hos, hp⟩ := List.mem_flatMap.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · obtain ⟨v, hv, hd⟩ := key2 o hos 0; exact ⟨v, hv, keys_le hn o 0 hd⟩
    · obtain ⟨v, hv, hd⟩ := key2 o hos 1; exact ⟨v, hv, keys_le hn o 1 hd⟩)
  have e6 : ∑ k ∈ Finset.range 6, n k = ∑ i, ∑ s, N i s := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    show N 0 0 + N 0 1 + N 1 0 + N 1 1 + N 2 0 + N 2 1 = _; ring
  simp only [List.length_cons, List.length_nil] at this
  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 = 6 from rfl, e6] at this
  omega

theorem bd0 : Bd [] [] := by simp [Bd]

theorem mid {a : ℝ} {l h : ℕ} (hb : B a l h) (k : ℕ) : B a l k ∨ B a k h := by
  unfold B at *
  rcases le_total (a * S) k with h | h
  · exact Or.inl ⟨hb.1, h⟩
  · exact Or.inr ⟨h, hb.2⟩

theorem runA_sound {c : Fin 3 → ℝ} {P : Prop} (hc : Heights c)
    (hl : ∀ {b : List (ℕ × ℕ)}, Bd (ff c []) b → ∀ {os cap}, leafA false b os cap = true → P) :
    ∀ (t : T) {rl rh tl th : ℕ}, runA t rl rh tl th = true → B (c 1 / c 0) rl rh → B (c 2 / c 1) tl th → P := by
  intro t
  induction t with
  | l os cap => intro rl rh tl th h h1 h2; exact hl (bd_ff hc h1 h2 bd0) h
  | s k a b iha ihb =>
    intro rl rh tl th h h1 h2
    simp only [runA] at h
    split_ifs at h <;> rw [Bool.and_eq_true] at h
    · exact (mid h1 ((rl + rh) / 2)).elim (fun h3 => iha h.1 h3 h2) fun h3 => ihb h.2 h3 h2
    · exact (mid h2 ((tl + th) / 2)).elim (fun h3 => iha h.1 h1 h3) fun h3 => ihb h.2 h1 h3

theorem runH_sound {c : Fin 3 → ℝ} {P : Prop} (hc : Heights c) (h2 : c 0 = 1 / 2)
    (hl : ∀ {b : List (ℕ × ℕ)}, Bd (ff c []) b → ∀ {os cap}, leafA true b os cap = true → P) :
    ∀ (t : T) {tl th : ℕ}, runH t tl th = true → B (c 2 / c 1) tl th → P := by
  have h1' := hc.pos 1; have h0 := hc.pos 0; have h2' := hc.pos 2
  have e : c 1 / c 0 = (1 + c 2 / c 1)⁻¹ := eq_inv_of_mul_eq_one_left ((half_prod hc).2 h2)
  intro t
  induction t with
  | l os cap =>
    intro tl th h h3
    refine hl (bd_ff hc ?_ h3 bd0) h
    rw [e]
    exact B_inv (by positivity) (Nat.add_pos_left (by decide) _) (B_add B_one h3)
  | s k a b iha ihb =>
    intro tl th h h3
    simp only [runH, Bool.and_eq_true] at h
    exact (mid h3 ((tl + th) / 2)).elim (iha h.1) (ihb h.2)

set_option maxRecDepth 100000 in
theorem treeA_ok : runA treeA 0 1073741824 0 1073741824 = true := by kernel_refl
set_option maxRecDepth 100000 in
theorem treeH_ok : runH treeH 0 1073741824 = true := by kernel_refl

theorem checkA : CheckA := by
  intro c N hc h
  by_contra hT
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2
  have hS := S_pos
  have b1 : B (c 1 / c 0) 0 S := by
    refine ⟨by simp; positivity, ?_⟩
    have : c 1 / c 0 ≤ 1 := (div_le_one h0).2 hc.le1
    nlinarith
  have b2 : B (c 2 / c 1) 0 S := by
    refine ⟨by simp; positivity, ?_⟩
    have : c 2 / c 1 ≤ 1 := (div_le_one h1).2 hc.le2
    nlinarith
  by_cases hh : c 0 = 1 / 2
  · exact runH_sound hc hh (fun hb _ _ hl => leafA_sound hc h (by omega) (by simp [hh]) hb hl) treeH treeH_ok b2
  · exact runA_sound hc (fun hb _ _ hl => leafA_sound hc h (by omega) (by simpa using hh) hb hl) treeA treeA_ok b1 b2

end Chk
end FiveUntouched
