import SevenStarts.Statement
import TakeOver.Numbers

/-! # The graph lemma: every new start gives at least three vertices -/

namespace SevenStarts

open Classical NoFourfold

section
variable {V : Type} {G : SimpleGraph V}

lemma Built.mono {K L : Set V} (h : ∀ v ∈ K, Built G L v) {v : V} (hv : Built G K v) : Built G L v := by
  induction hv with
  | known hv => exact h _ hv
  | step _ _ ab va vb iha ihb => exact Built.step iha ihb ab va vb

/-- Closed under the step. -/
def Closed (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ v, a ≠ b → G.Adj v a → G.Adj v b → v ∈ S

lemma Closed.built {S : Finset V} (h : Closed G S) {v : V} (hv : Built G S v) : v ∈ S := by
  induction hv with
  | known hv => exact hv
  | step _ _ ab va vb iha ihb => exact h _ iha _ ihb _ ab va vb

variable [Fintype V]

/-- The set built from `K`. -/
noncomputable def cl (G : SimpleGraph V) (K : Set V) : Finset V := Finset.univ.filter (Built G K)

lemma mem_cl {K : Set V} {v : V} : v ∈ cl G K ↔ Built G K v := by simp [cl]

lemma closed_cl (K : Set V) : Closed G (cl G K) := fun _ ha _ hb _ ab va vb =>
  mem_cl.2 (Built.step (mem_cl.1 ha) (mem_cl.1 hb) ab va vb)

omit [Fintype V] in
lemma three_new {S S' : Finset V} (hS : S ⊆ S') {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ S' \ S) (hb : b ∈ S' \ S) (hc : c ∈ S' \ S) : S.card + 3 ≤ S'.card := by
  have h : ({a, b, c} : Finset V) ⊆ S' \ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h1 := Finset.card_le_card h
  rw [Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩, Finset.card_sdiff_of_subset hS] at h1
  omega

/-- **One start gives at least three vertices** (math-model 034, "One starting ray gives at least three
rays"). -/
theorem one_start (hG : Rich G) {S : Finset V} (hS : Closed G S) (h0 : S.Nonempty)
    (h1 : S ≠ Finset.univ) : ∃ v ∉ S, S.card + 3 ≤ (cl G (insert v S)).card := by
  obtain ⟨z0, hz0⟩ := h0
  obtain ⟨x0, hx0⟩ : ∃ x, x ∉ S := by
    by_contra h; push Not at h; exact h1 (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨p⟩ := hG.connected.preconnected z0 x0
  obtain ⟨d, -, zS, xS⟩ := p.exists_boundary_dart (S : Set V) hz0 hx0
  set z := d.fst
  set x := d.snd
  have zx : G.Adj z x := d.adj
  replace zS : z ∈ S := zS
  replace xS : x ∉ S := xS
  have sub : ∀ v, S ⊆ cl G (insert v S) := fun v u hu => mem_cl.2 (.known (Or.inr hu))
  have self : ∀ v, v ∈ cl G (insert v S) := fun v => mem_cl.2 (.known (Or.inl rfl))
  -- a triangle with exactly one known vertex
  have one : ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → a ∈ S →
      ∃ v ∉ S, S.card + 3 ≤ (cl G (insert v S)).card := by
    intro a b xa xb ab aS
    have bS : b ∉ S := fun bS => xS (hS a aS b bS x ab.ne xa xb)
    obtain ⟨w, xw, wa, wb⟩ := hG.three x a b
    have wS : w ∉ S := fun wS => xS (hS a aS w wS x wa.symm xa xw)
    have hx := closed_cl (G := G) (insert w S) a (sub w aS) w (self w) x wa.symm xa xw
    have hb := closed_cl (G := G) (insert w S) a (sub w aS) x hx b xa.ne' ab.symm xb.symm
    exact ⟨w, wS, three_new (sub w) xw.ne' wb xb.ne (Finset.mem_sdiff.2 ⟨self w, wS⟩)
      (Finset.mem_sdiff.2 ⟨hx, xS⟩) (Finset.mem_sdiff.2 ⟨hb, bS⟩)⟩
  obtain ⟨a, b, xa, xb, ab⟩ := hG.in_triangle x
  by_cases aS : a ∈ S
  · exact one a b xa xb ab aS
  by_cases bS : b ∈ S
  · exact one b a xb xa ab.symm bS
  have hx := closed_cl (G := G) (insert a S) z (sub a zS) a (self a) x (by rintro rfl; exact aS zS)
    zx.symm xa
  have hb := closed_cl (G := G) (insert a S) x hx a (self a) b xa.ne xb.symm ab.symm
  exact ⟨a, aS, three_new (sub a) xa.ne' ab.ne xb.ne (Finset.mem_sdiff.2 ⟨self a, aS⟩)
    (Finset.mem_sdiff.2 ⟨hx, xS⟩) (Finset.mem_sdiff.2 ⟨hb, bS⟩)⟩

omit [Fintype V] in
/-- **An interior neighbour** (math-model 033, "Getting rid of the planes"; here for any graph without a ring
of four): a vertex outside `B` joined to a member of `B` has an interior neighbour. -/
theorem interior_neighbour (hG : Rich G) (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B)
    {h e : V} (hh : h ∉ B) (he : e ∈ B) (adj : G.Adj h e) : ∃ v, G.Adj h v ∧ Interior G B v := by
  -- the only neighbour of `h` in `B` is `e`
  have only : ∀ f ∈ B, G.Adj h f → f = e := by
    intro f hf hf'
    by_contra hne
    obtain ⟨k, ek, fk, rfl⟩ := TakeOver.third hB he hf (Ne.symm hne)
    rcases hN h e k f adj ek fk.symm hf'.symm with h1 | h1
    · exact hh (h1 ▸ by simp)
    · exact hne h1.symm
  -- a neighbour of `h` that is not interior is `e` or joined to `e`
  have bad : ∀ v, G.Adj h v → v ≠ e → ¬Interior G B v → G.Adj v e := by
    intro v hv ve hi
    have vB : v ∉ B := fun vB => ve (only v vB hv)
    unfold Interior at hi
    push Not at hi
    obtain ⟨f, fB, vf⟩ := hi vB
    by_cases fe : f = e
    · exact fe ▸ vf
    · exfalso
      rcases hN h e f v adj (hB.isClique he fB (Ne.symm fe)) vf.symm hv.symm with h1 | h1
      · exact hh (h1 ▸ fB)
      · exact ve h1.symm
  obtain ⟨v, hv, ve, -⟩ := hG.three h e e
  by_cases hi : Interior G B v
  · exact ⟨v, hv, hi⟩
  obtain ⟨w, hw, we, wv⟩ := hG.three h e v
  by_cases hj : Interior G B w
  · exact ⟨w, hw, hj⟩
  exfalso
  rcases hN h v e w hv (bad v hv ve hi) (bad w hw we hj).symm hw.symm with h1 | h1
  · exact hh (h1 ▸ he)
  · exact wv h1.symm

/-- One start gives three vertices, and it can be chosen interior. -/
theorem one_interior (hG : Rich G) (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B)
    {S : Finset V} (hS : Closed G S) (hBS : B ⊆ S) (h1 : S ≠ Finset.univ) :
    ∃ v ∉ S, Interior G B v ∧ S.card + 3 ≤ (cl G (insert v S)).card := by
  have h0 : S.Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
    exact ⟨b, hBS hb⟩
  obtain ⟨h, hS', hc⟩ := one_start hG hS h0 h1
  by_cases hi : Interior G B h
  · exact ⟨h, hS', hi, hc⟩
  have hB' : h ∉ B := fun hb => hS' (hBS hb)
  unfold Interior at hi
  push Not at hi
  obtain ⟨e, he, adj⟩ := hi hB'
  obtain ⟨v, hv, hvi⟩ := interior_neighbour hG hN hB hB' he adj
  have ev : e ≠ v := by rintro rfl; exact hvi.1 he
  have vS : v ∉ S := fun vS => hS' (hS e (hBS he) v vS h ev adj hv)
  refine ⟨v, vS, hvi, hc.trans (Finset.card_le_card fun u hu => ?_)⟩
  refine mem_cl.2 ((mem_cl.1 hu).mono fun w hw => ?_)
  rcases hw with rfl | hw
  · exact .step (.known (Or.inr (hBS he))) (.known (Or.inl rfl)) ev adj hv
  · exact .known (Or.inr hw)

/-- **The procedure.**  `P s S`: any statement about the set `S` reached after `s` starts.  If the starts can
be chosen with property `I` and `P` goes on from step to step, then it holds at the end. -/
theorem procedure {K : Set V} (I : V → Prop) (P : ℕ → Finset V → Prop)
    (good : ∀ S : Finset V, Closed G S → K ⊆ (S : Set V) → S ≠ Finset.univ →
      ∃ v ∉ S, I v ∧ S.card + 3 ≤ (cl G (insert v S)).card)
    (h0 : P 0 (cl G K))
    (hs : ∀ (s : ℕ) (S S' : Finset V), K ⊆ (S : Set V) → Closed G S → Closed G S' → S ⊆ S' → S.card + 3 ≤ S'.card →
      P s S → P (s + 1) S') :
    ∃ D : Finset V, (∀ v ∈ D, I v ∧ ¬Built G K v) ∧ (∀ v, Built G (K ∪ D) v) ∧ P D.card Finset.univ := by
  have key : ∀ m, ∀ D : Finset V, (∀ v ∈ D, I v ∧ ¬Built G K v) → P D.card (cl G (K ∪ D)) →
      Fintype.card V - (cl G (K ∪ D)).card = m →
      ∃ D : Finset V, (∀ v ∈ D, I v ∧ ¬Built G K v) ∧ (∀ v, Built G (K ∪ D) v) ∧
        P D.card Finset.univ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro D hD hP hm
      by_cases hu : cl G (K ∪ D) = Finset.univ
      · exact ⟨D, hD, fun v => mem_cl.1 (hu ▸ Finset.mem_univ v), hu ▸ hP⟩
      have hK : K ⊆ (cl G (K ∪ D) : Set V) := fun v hv => Finset.mem_coe.2 (mem_cl.2 (.known (Or.inl hv)))
      obtain ⟨v, vS, hv, hc⟩ := good _ (closed_cl _) hK hu
      have e : cl G (insert v (cl G (K ∪ D) : Set V)) = cl G (K ∪ (insert v D : Finset V)) := by
        ext u
        rw [mem_cl, mem_cl]
        constructor
        · refine Built.mono fun w hw => ?_
          rcases hw with rfl | hw
          · exact .known (Or.inr (by simp))
          · refine (mem_cl.1 (Finset.mem_coe.1 hw)).mono fun y hy => .known ?_
            rcases hy with hy | hy
            · exact Or.inl hy
            · exact Or.inr (by simp only [Finset.coe_insert]; exact Or.inr hy)
        · refine Built.mono fun w hw => .known ?_
          rcases hw with hw | hw
          · exact Or.inr (hK hw)
          · simp only [Finset.coe_insert] at hw
            rcases hw with rfl | hw
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_coe.2 (mem_cl.2 (.known (Or.inr hw))))
      have vD : v ∉ D := fun h => vS (mem_cl.2 (.known (Or.inr h)))
      have sub : cl G (K ∪ D) ⊆ cl G (insert v (cl G (K ∪ D) : Set V)) := fun u hu =>
        mem_cl.2 (.known (Or.inr hu))
      have hP' := hs _ _ _ hK (closed_cl _) (closed_cl _) sub hc hP
      rw [e] at hP' hc
      have le := Finset.card_le_univ (cl G (K ∪ (insert v D : Finset V)))
      refine ih _ ?_ (insert v D) ?_ ?_ rfl
      · omega
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨hv, fun h => vS (mem_cl.2 (h.mono fun y hy => .known (Or.inl hy)))⟩
        · exact hD w hw
      · rw [Finset.card_insert_of_notMem vD]; exact hP'
  have e : cl G (K ∪ ((∅ : Finset V) : Set V)) = cl G K := by simp
  exact key _ ∅ (by simp) (by rw [e]; exact h0) rfl

omit [Fintype V] in
/-- A triangle is closed when there is no ring of four. -/
lemma closed_base (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B) : Closed G B := by
  intro a ha b hb v ab va vb
  obtain ⟨c, ac, bc, rfl⟩ := TakeOver.third hB ha hb ab
  rcases hN v a c b va ac bc.symm vb.symm with h | h
  · simp [h]
  · exact absurd h ab

lemma cl_of_closed {S : Finset V} (h : Closed G S) : cl G S = S := by
  ext v; rw [mem_cl]; exact ⟨fun hv => h.built hv, fun hv => .known hv⟩

end

/-- **The graph lemma** (math-model 034). -/
theorem graph_lemma : GraphLemma := by
  intro V _ G hG K hK
  obtain ⟨D, h1, h2, h3⟩ := procedure (G := G) (K := K) (fun _ => True)
    (fun s S => 3 * s + (cl G K).card ≤ S.card)
    (fun S hS hKS hu => by
      obtain ⟨k, hk⟩ := hK
      obtain ⟨v, a, b⟩ := one_start hG hS ⟨k, hKS hk⟩ hu
      exact ⟨v, a, trivial, b⟩)
    (by simp) (fun s S S' _ _ _ _ h h' => by omega)
  refine ⟨D, fun v hv => (h1 v hv).2, h2, ?_⟩
  have : {v | Built G K v}.ncard = (cl G K).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [mem_cl]
  rw [this]; exact h3

/-- **Interior starts** (math-model 034 with 033). -/
theorem interior_starts : InteriorStarts := by
  intro V _ G hG hN B hB
  obtain ⟨D, h1, h2, h3⟩ := procedure (G := G) (K := (B : Set V)) (Interior G B)
    (fun s S => 3 * s + 3 ≤ S.card)
    (fun S hS hKS hu => one_interior hG hN hB hS (Finset.coe_subset.1 hKS) hu)
    (by rw [cl_of_closed (closed_base hN hB), hB.card_eq])
    (fun s S S' _ _ _ _ h h' => by omega)
  exact ⟨D, fun v hv => (h1 v hv).1, h2, h3⟩

end SevenStarts
