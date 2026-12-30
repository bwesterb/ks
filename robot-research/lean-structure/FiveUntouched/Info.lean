import FiveUntouched.Board

/-!
# Every choice needs a word
-/

open Classical Ring

namespace FiveUntouched

theorem f4a (q : Fin 4) : q - (q + 2) = 2 := by revert q; decide
theorem f4b (q : Fin 4) : q + 2 + 2 = q := by revert q; decide
theorem f4c (q : Fin 4) : q + 2 - q = 2 := by revert q; decide
theorem f4d (q : Fin 4) : par (q + 2) = par q := by revert q; decide

namespace Core
variable {V : Type} {F : Flat V} {C : Core F}

/-- A fixed ray in a base with two slopes is one of the twelve orbit rays. -/
theorem core_pair {h q q' : V} (k : F.Pair h q q') (hq : C.core q) : ∃ n i, q = C.w n i := by
  rcases hq with rfl | h1 | ⟨i, t, rfl⟩
  · have := k.opp; rw [F.po] at this; simp [pd] at this
  · exact h1
  · have := k.zq; rw [C.zh] at this; norm_num at this

namespace Choice
variable (c : C.Choice)

theorem core_letter {l : Fin 4} (hl : c.on l) {n : Fin 4} {i : Fin 3} (h : pd (F.p (c.G l)) (F.p (C.w n i)) = 0) :
    l ≠ 3 ∧ i = idx c.o l ∧ par n = par (turns c.e l) := by
  rw [C.pw] at h
  have h3 : l ≠ 3 := by
    rintro rfl
    have := hl.resolve_left (by simp)
    unfold G at h; rw [ite_eq_left rfl] at h
    exact c.n3 this n i h
  have e : c.G l = C.h (idx c.o l) (par (turns c.e l)) := by unfold G; rw [ite_eq_right h3]
  have hu : c.G l = C.h i (par n) :=
    Flat.hor_eq (c.zG hl) (C.zh _ _) (rot_ne (q := n) (C.P0 i)) h ((C.h_perp _ _ _).2 rfl)
  rw [e] at hu
  have hi : i = idx c.o l := by
    by_contra hne
    exact C.h_ne (fun h => hne h.symm) _ _ hu
  subst hi
  refine ⟨h3, rfl, ?_⟩
  have := C.h_ne' (idx c.o l)
  generalize par n = a at *; generalize par (turns c.e l) = b at *
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hu this | exact absurd hu.symm this

theorem par_eq {a b : Fin 4} (h : par a = par b) : a = b ∨ a = b + 2 := by revert a b; decide

theorem info : c.sel.Info C.core (C.lt c.o) := by
  have ltr : ∀ q, C.lt c.o (C.w q (idx c.o (c.lam q))) = c.lam q := fun q => by
    rw [C.lt_w, letr_idx _ _ (c.lam3 q)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro r ⟨q, rfl⟩; rw [ltr]; exact Or.inl (c.lam3 q)
  · rintro r ⟨q, rfl⟩
    rw [ltr, C.pw]
    show ∃ t : ℝ, rot q (C.P (idx c.o (c.lam q))) = t • c.a (c.lam q)
    unfold a
    rw [ite_eq_right (c.lam3 q)]
    rcases par_eq (c.lamp q) with h | h
    · exact ⟨1, by rw [← h, one_smul]⟩
    · refine ⟨-1, ?_⟩
      nth_rewrite 1 [h]
      rw [add_comm, ← rot_rot, neg_smul, one_smul]; rfl
  · rintro r ⟨q, rfl⟩ b ⟨q', rfl⟩ hl e
    rw [ltr, ltr] at hl
    rw [C.pw, C.pw, hl, pd_rot_rot] at e
    have hp : par q = par q' := by rw [c.lamp q, c.lamp q', hl]
    rcases par_eq hp with h | h
    · rw [h, sub_self] at e
      have := pd_self_nonneg (C.P (idx c.o (c.lam q')))
      change pd (C.P (idx c.o (c.lam q'))) (C.P (idx c.o (c.lam q'))) = -1 at e
      linarith
    · rw [h, f4a] at e
      change pd _ (-_) = -1 at e
      rw [pd_neg_right, neg_inj] at e
      obtain ⟨n, h1, h2, h3⟩ := c.half _ (c.lam3 q') e
      rw [← c.lamp q'] at h3
      rw [h] at hl
      rcases par_eq h3 with rfl | rfl
      · exact h2 ⟨rfl, hl⟩
      · exact h2 ⟨hl, by rw [f4b]⟩
  · rintro l q q' hl k hq
    obtain ⟨n, i, rfl⟩ := core_pair k hq
    obtain ⟨h3, rfl, hp⟩ := c.core_letter hl k.hq
    by_cases he : c.lam n = l
    · left; exact ⟨n, by rw [he]⟩
    · right
      refine ⟨_, ⟨n, rfl⟩, ?_, ?_⟩
      · rw [C.pw, C.pw, pd_rot]
        refine C.prod _ _ fun h => he ?_
        have := congrArg (letr c.o) h
        rwa [letr_idx _ _ (c.lam3 n), letr_idx _ _ h3] at this
      · rw [ltr]
        have h1 := c.lam3 n
        have h2 := c.lamp n
        rw [hp] at h2
        have : ∀ (e l m : Fin 4), l ≠ 3 → m ≠ 3 → m ≠ l → par (turns e l) = par (turns e m) →
            (m = 0 ∧ l = 2) ∨ (m = 2 ∧ l = 0) := by decide
        exact this c.e l (c.lam n) h3 h1 he h2
  · rintro l q q' hl k hq hq'
    obtain ⟨n, i, rfl⟩ := core_pair k hq
    obtain ⟨n', i', rfl⟩ := core_pair k.symm hq'
    obtain ⟨h3, rfl, hp⟩ := c.core_letter hl k.hq
    obtain ⟨-, rfl, hp'⟩ := c.core_letter hl k.hq'
    have o := k.opp
    rw [C.pw, C.pw, pd_rot_rot] at o
    rcases par_eq (hp'.trans hp.symm) with h | h
    · rw [h, sub_self] at o
      have := pd_self_nonneg (C.P (idx c.o l))
      change pd (C.P (idx c.o l)) (C.P (idx c.o l)) = -1 at o
      linarith
    · rw [h, f4c] at o
      change pd _ (-_) = -1 at o
      rw [pd_neg_right, neg_inj] at o
      obtain ⟨m, h1, -, h4⟩ := c.half l h3 o
      have key : ∀ m, par m = par (turns c.e l) → c.lam m = l → m = n ∨ m = n' := by
        intro m hm _
        rcases par_eq (hm.trans hp.symm) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h'.trans h.symm)
      have fin : ∀ m, par m = par (turns c.e l) → c.lam m = l → C.w n (idx c.o l) ∈ c.sel.R ∨ C.w n' (idx c.o l) ∈ c.sel.R := by
        intro m hm hl'
        rcases key m hm hl' with rfl | rfl
        · exact Or.inl ⟨_, by rw [hl']⟩
        · exact Or.inr ⟨_, by rw [hl']⟩
      rcases h1 with h1 | h1
      · exact fin m h4 h1
      · exact fin (m + 2) ((f4d m).trans h4) h1

variable [Fintype V]

/-- Squared lengths of the roots. -/
noncomputable def g (l : Fin 4) : ℝ := pd (C.P (idx c.o l)) (C.P (idx c.o l))

/-- **Every choice needs a word**: `q` and `q'` are the untouched bases of the two roots at its ends. -/
theorem exists_run : ∃ (q q' : Fin 4) (σ : Bool) (L : List (Fin 4)), (∀ l ∈ L, c.on l ∧ Busy F (c.sel.G l)) ∧
    (σ = true ↔ q = turns c.e (c.lam q)) ∧ (σ = false ↔ q' = turns c.e (c.lam q')) ∧
    Run c.g c.sel.D (c.sel.m C.core) σ (c.lam q') (c.g (c.lam q)) (c.lam q) true L := by
  have ltr : ∀ q, C.lt c.o (C.w q (idx c.o (c.lam q))) = c.lam q := fun q => by
    rw [C.lt_w, letr_idx _ _ (c.lam3 q)]
  have sgn : ∀ q τ, c.sel.Sg τ (C.lt c.o (C.w q (idx c.o (c.lam q)))) (C.w q (idx c.o (c.lam q))) →
      (τ = true ↔ q = turns c.e (c.lam q)) := by
    intro q τ h
    rw [ltr] at h
    unfold Flat.Sel.Sg at h
    have ea : c.sel.a (c.lam q) = rot (turns c.e (c.lam q)) (C.P (idx c.o (c.lam q))) := by
      show c.a (c.lam q) = _
      unfold a; rw [ite_eq_right (c.lam3 q)]
    rw [ea, C.pw, pd_rot_rot] at h
    have hp := pd_pos (C.P0 (idx c.o (c.lam q)))
    rcases par_eq (c.lamp q) with e | e
    · rw [show turns c.e (c.lam q) - q = 0 by rw [← e, sub_self]] at h
      change if τ = true then 0 < pd (C.P _) (C.P _) else pd (C.P _) (C.P _) < 0 at h
      refine ⟨fun _ => e, fun _ => ?_⟩
      cases τ
      · simp at h; exact absurd h hp.not_gt
      · rfl
    · have e' : turns c.e (c.lam q) - q = 2 := by
        generalize turns c.e (c.lam q) = t at e; subst e; exact f4a t
      rw [e'] at h
      change if τ = true then 0 < pd (C.P _) (-C.P _) else pd (C.P _) (-C.P _) < 0 at h
      rw [pd_neg_right] at h
      have hne : q ≠ turns c.e (c.lam q) := by
        intro h'; rw [← h', sub_self] at e'; exact absurd e' (by decide)
      refine ⟨fun hτ => ?_, fun h' => absurd h' hne⟩
      subst hτ; simp at h; exact absurd h hp.not_gt
  obtain ⟨r, ⟨q', rfl⟩, b, ⟨q, rfl⟩, σ, L, h0, h1, h2, h3⟩ := c.sel.exists_run c.info (g := c.g) (by
    rintro r ⟨q, rfl⟩
    rw [ltr, C.pw, pd_rot]; rfl)
  rw [ltr, ltr] at h3
  refine ⟨q, q', σ, L, h0, sgn q σ h1, ?_, h3⟩
  have := sgn q' (!σ) h2
  rw [← this]; cases σ <;> simp

end Choice
end Core
end FiveUntouched
