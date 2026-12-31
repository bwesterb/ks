import SecondSphere.Swap

/-! # Seven untouched bases: the tools (052h, sections 4 to 6) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

lemma NoCN.ne (H : Sys G) {A C : V} {s : Finset V} (hA : Mark G x A s) (n : NoCN G A C) : A ≠ C := by
  rintro rfl
  obtain ⟨u, v, -, us, -, uA, -⟩ := hA.others
  exact n u (H.rest hA us uA).2.symm (H.rest hA us uA).2.symm

/-- **All bases of a group with one mark `M` can be covered together**: from each a member that is not joined to `C`.  So a contradiction follows, if every remaining mark other
than `C` is joined to a member of its base that is joined to `M` too.  Used for the reversal at `h` (section 4), for a double group with one mark (section 6) and for section 5. -/
theorem Sys.cover (H : Sys G) (K : Spec G x B) {b0 M C : V} (hb : b0 ∈ B) (Mb : G.Adj M b0) (hM : ∀ t ∈ grp G x B b0, Mark G x M t) (CM : C ≠ M) (Cb : ¬G.Adj C b0)
    (hr : ∀ T ∈ Rem G x B, ∀ m, Mark G x m T → (∃ w ∈ T, w ≠ m ∧ G.Adj M w) ∨ m = C) : False := by
  obtain ⟨t0, ht0⟩ := Finset.card_pos.1 (H.grp_card K hb)
  have MB : M ∉ B := K.nB (hM t0 ht0) (mem_grp.1 ht0).2.1
  have pick : ∀ t, ∃ z, t ∈ grp G x B b0 → z ∈ t ∧ z ≠ M ∧ ¬G.Adj C z ∧ (b0 ∈ t → z = b0) := fun t => by
    by_cases ht : t ∈ grp G x B b0
    · by_cases bt : b0 ∈ t
      · exact ⟨b0, fun _ => ⟨bt, Mb.ne', Cb, fun _ => rfl⟩⟩
      · obtain ⟨u, v, uv, ut, vt, uM, vM, -⟩ := (hM t ht).others
        by_cases cu : G.Adj C u
        · by_cases cv : G.Adj C v
          · exfalso
            have Ct := H.two (hM t ht).un ut vt uv cu cv
            -- `C` would be a fourth member
            have := H.sq cu.symm (H.rest (hM t ht) vt vM |>.2.symm |> fun _ => (unt_adj (hM t ht).un vt Ct cv.ne')) (H.rest (hM t ht) ut uM).2.symm (H.rest (hM t ht) vt vM).2.symm uv
            exact CM this
          · exact ⟨v, fun _ => ⟨vt, vM, cv, fun h => absurd h bt⟩⟩
        · exact ⟨u, fun _ => ⟨ut, uM, cu, fun h => absurd h bt⟩⟩
    · exact ⟨b0, fun h => absurd h ht⟩
  choose z hz using pick
  let Y : Finset V := (grp G x B b0).image z ∪ (if b0 ∈ fr G x then {b0} else ∅)
  have memY : ∀ y, y ∈ Y ↔ (∃ t ∈ grp G x B b0, z t = y) ∨ (b0 ∈ fr G x ∧ y = b0) := fun y => by
    simp only [Y, Finset.mem_union, Finset.mem_image]
    split_ifs with h <;> simp [h]
  have fz : ∀ t ∈ grp G x B b0, z t ∈ fr G x ∧ G.Adj M (z t) := fun t ht => H.rest (hM t ht) (hz t ht).1 (hz t ht).2.1
  have nbY : ∀ y ∈ Y, y ∈ fr G x ∧ G.Adj M y := fun y hy => by
    rcases (memY y).1 hy with ⟨t, ht, rfl⟩ | ⟨h, rfl⟩
    exacts [fz t ht, ⟨h, Mb⟩]
  -- a neighbour of `z t` and `M` lies in `t`
  have inn : ∀ t ∈ grp G x B b0, ∀ y, G.Adj M y → G.Adj y (z t) → y ∈ t := fun t ht y a b =>
    H.two (hM t ht).un (hM t ht).mem (hz t ht).1 (hz t ht).2.1.symm a.symm b
  have ind : ∀ y ∈ Y, ∀ y' ∈ Y, ¬G.Adj y y' := by
    have half : ∀ y ∈ Y, ∀ t ∈ grp G x B b0, ¬G.Adj y (z t) := by
      intro y hy t ht a
      have yt := inn t ht y (nbY y hy).2 a
      rcases (memY y).1 hy with ⟨t', ht', rfl⟩ | ⟨h, rfl⟩
      · obtain rfl := H.same (hM t' ht').un (hM t ht).un (hz t' ht').2.1 (hz t' ht').1 (hM t' ht').mem yt (hM t ht).mem
        exact a.ne rfl
      · exact a.ne ((hz t ht).2.2.2 yt).symm
    intro y hy y' hy' a
    rcases (memY y').1 hy' with ⟨t, ht, rfl⟩ | ⟨h, rfl⟩
    · exact half y hy t ht a
    · rcases (memY y).1 hy with ⟨t, ht, rfl⟩ | ⟨h, rfl⟩
      · exact half _ hy' t ht a.symm
      · exact a.ne rfl
  have hit : (∃ y ∈ Y, y ∈ B) ∨ ∃ h', Mark G x h' B ∧ ∀ h t, Mark G x h t → G.Adj h h' → ∃ y ∈ Y, y ∈ t := by
    rcases s_or_f K.un hb with h | h
    · refine .inr ⟨b0, ⟨K.un, h, hb⟩, fun m t hm a => ?_⟩
      have ht : t ∈ grp G x B b0 := mem_grp.2 ⟨hm.un, fun e => by subst e; exact a.ne (H.mark hm ⟨K.un, h, hb⟩), m, hm, a⟩
      exact ⟨z t, (memY _).2 (.inl ⟨t, ht, rfl⟩), (hz t ht).1⟩
    · exact .inl ⟨b0, (memY _).2 (.inr ⟨h, rfl⟩), hb⟩
  obtain ⟨T, m, hm, d, y, hy, a⟩ := H.star K Y (fun y hy => (nbY y hy).1) ind (fun y hy => (nbY y hy).2) hit
  have My := (nbY y hy).2
  have Tg : T ∉ grp G x B b0 := fun h => d (z T) ((memY _).2 (.inl ⟨T, h, rfl⟩)) (hz T h).1
  by_cases TB : T = B
  · subst TB
    rcases s_or_f K.un hb with h | h
    · obtain rfl := H.mark hm ⟨K.un, h, hb⟩
      exact H.no_third (hM t0 ht0).s hm.s Mb (nbY y hy).1 My.symm a
    · exact d b0 ((memY _).2 (.inr ⟨h, rfl⟩)) hb
  by_cases r : T ∈ Rem G x B
  · rcases hr T r m hm with ⟨w, wT, wm, Mw⟩ | rfl
    · have mM : m ≠ M := fun e => (mem_Rem.1 r).2.2 m hm b0 hb (e ▸ Mb)
      exact d y hy (H.sq a.symm My (H.rest hm wT wm).2 Mw mM ▸ wT)
    · rcases (memY y).1 hy with ⟨t, ht, rfl⟩ | ⟨h, rfl⟩
      · exact (hz t ht).2.2.1 a.symm
      · exact Cb a.symm
  · rw [mem_Rem] at r; push Not at r
    obtain ⟨m', hm', b, bB, c⟩ := r hm.un TB
    obtain rfl := H.mark hm' hm
    by_cases e : b = b0
    · subst e; exact Tg (mem_grp.2 ⟨hm.un, TB, m', hm, c⟩)
    · exact H.other K MB (K.nB hm TB) Mb c hb bB e My a.symm

/-! ### Free edges -/

/-- `w` is joined to the other end of a free edge at `y`. -/
def Touch (G : SimpleGraph V) (x y w : V) : Prop := ∃ m ∈ qs G x y, ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m' ∧ G.Adj m' w

lemma Touch.pos {y w : V} (h : Touch G x y w) : 1 ≤ (qs G x y).card := by obtain ⟨m, hm, -⟩ := h; exact Finset.card_pos.2 ⟨m, hm⟩

/-- **Not both numbers are one**: if the free edges at `y` and `y'` touch the same two vertices, there are at least three. -/
lemma Sys.q_three (H : Sys G) (uB : B ∈ unt G x) {y y' w w' : V} (hy : y ∈ B) (hy' : y' ∈ B) (ne : y ≠ y') (ww : w ≠ w') (h1 : Touch G x y w) (h2 : Touch G x y w')
    (h1' : Touch G x y' w) (h2' : Touch G x y' w') : 3 ≤ (qs G x y).card + (qs G x y').card := by
  by_contra hn
  have p := h1.pos
  have p' := h1'.pos
  have one : ∀ y, (qs G x y).card = 1 → Touch G x y w → Touch G x y w' → ∃ m ∈ qs G x y, ∃ m' ∈ second G x, G.Adj m m' ∧ G.Adj m' w ∧ G.Adj m' w' := by
    rintro y c ⟨m, hm, m1, s1, e1, f1, a1⟩ ⟨m2, hm2, m3, s3, e3, f3, a3⟩
    obtain rfl := Finset.card_le_one.1 c.le m hm m2 hm2
    obtain rfl := matching H.h4 H.nr (mem_qs.1 hm).1 s1 s3 e1 e3
    exact ⟨m, hm, m1, s1, e1, a1, a3⟩
  obtain ⟨m, hm, m1, s1, e1, a1, a2⟩ := one y (by omega) h1 h2
  obtain ⟨n, hn', n1, t1, e2, b1, b2⟩ := one y' (by omega) h1' h2'
  obtain ⟨sm, fm, my, -⟩ := mem_qs.1 hm
  obtain ⟨sn, fn, ny, -⟩ := mem_qs.1 hn'
  have : m1 ≠ n1 := fun e => by
    subst e
    obtain rfl := matching H.h4 H.nr s1 sm sn e1.symm e2.symm
    exact fm B ⟨uB, sm, H.two uB hy hy' ne my ny⟩
  exact ww (H.sq a1 b1 a2 b2 this)

/-- Two different marks with a common neighbour are not joined to different alternatives of one base, and one mark is joined to at most one: **if all obstructing marks have the
common neighbour `c`, one alternative is not obstructed.** -/
lemma Sys.unobstructed (H : Sys G) {s : Finset V} {A c : V} (hA : Mark G x A s) (ob : ∀ w ∈ s, w ≠ A → Obs G x B A w → ∃ M, M ∈ second G x ∧ M ≠ A ∧ G.Adj c M ∧ G.Adj M w) :
    ∃ w ∈ s, w ≠ A ∧ ¬Obs G x B A w := by
  obtain ⟨w, w', ww, ws, ws', wA, wA', -⟩ := hA.others
  by_contra hn
  push Not at hn
  obtain ⟨M, sM, MA, cM, a⟩ := ob w ws wA (hn w ws wA)
  obtain ⟨M', sM', MA', cM', a'⟩ := ob w' ws' wA' (hn w' ws' wA')
  have no : ∀ M, M ∈ second G x → M ≠ A → G.Adj M w → G.Adj M w' → False := fun M sM MA a b => MA (H.mark ⟨hA.un, sM, H.two hA.un ws ws' ww a b⟩ hA)
  exact H.path3 sM sM' (H.rest hA ws wA).1 (H.rest hA ws' wA').1 (fun e => no M sM MA a (e ▸ a')) a (unt_adj hA.un ws ws' ww) a'.symm (fun h => no M sM MA a h)
    (fun h => no M' sM' MA' h a') cM cM'

/-- **A lone blocker**: if `A` blocks at the single base `t`, no other remaining mark has a common neighbour with `A`, and `A` blocks at every single base, the second step at `A` can only be
obstructed by free edges and by marks of groups that are not single. -/
lemma Sys.lone (H : Sys G) (K : Spec G x B) {y : V} {t : Finset V} {R : V} (O : One G x B y t R) {sA : Finset V} {A : V} (rA : sA ∈ Rem G x B) (mA : Mark G x A sA)
    (n : ∀ s ∈ Rem G x B, ∀ C, Mark G x C s → s ≠ sA → NoCN G A C) (bl : Blk G A sA R t) {w : V} (ws : w ∈ sA) (wA : w ≠ A) (no : ¬Obs G x B A w) : Touch G x y w := by
  obtain ⟨u, ut, uR, a, us⟩ := bl
  refine (H.step2 K O ut uR rA mA a us (fun s' A' hs' hA' a' _ => ?_) ws wA).resolve_left no
  by_contra e
  exact n s' hs' A' hA' e u a.symm a'.symm

lemma Sys.lone_obs (H : Sys G) (K : Spec G x B) {sA : Finset V} {A : V} (rA : sA ∈ Rem G x B) (mA : Mark G x A sA)
    (n : ∀ s ∈ Rem G x B, ∀ C, Mark G x C s → s ≠ sA → NoCN G A C) {w : V} (ws : w ∈ sA) (wA : w ≠ A) (h : Obs G x B A w) :
    ∃ b ∈ B, ∃ M T, Mark G x M T ∧ T ≠ B ∧ G.Adj M b ∧ G.Adj M w ∧ M ≠ A ∧ ∀ R, One G x B b T R → ¬Blk G A sA R T := by
  obtain ⟨M, T, hM, TB, MA, Mw⟩ := h
  have Aw := (H.rest mA ws wA).2
  by_cases r : T ∈ Rem G x B
  · exact (n T r M hM (fun e => MA (by subst e; exact H.mark hM mA)) w Aw.symm Mw.symm).elim
  · rw [mem_Rem] at r; push Not at r
    obtain ⟨m, hm, b, bB, a⟩ := r hM.un TB
    obtain rfl := H.mark hm hM
    refine ⟨b, bB, m, T, hM, TB, a, Mw, MA, fun R O' bl => ?_⟩
    obtain rfl := H.mark hM O'.mR
    exact H.blk_eq O' rA mA bl Mw Aw ws

end SecondSphere
