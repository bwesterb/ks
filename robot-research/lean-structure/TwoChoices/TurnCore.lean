import TwoChoices.Bases
import TwoChoices.Angles

/-!
# Turns on a contradictory walk: the general theorem of math-model 009

Setting of `Core.lean`.  A clause is *touched* by `p` if its loss is 0, that is, `p` lies in the plane of
its two options.
-/

open scoped InnerProductSpace
open Real Relation

namespace TwoChoices

variable {ι V : Type*} {A : V → V → Prop} {a b : ι → V}
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {x : V → H}

theorem sq_normalise (p w : H) : sq 𝕜 (((‖p‖ : ℝ)⁻¹ : 𝕜) • p) w = sq 𝕜 p w := by
  by_cases hp : p = 0
  · subst hp; simp
  have hn : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hp
  unfold sq
  rw [inner_smul_left, norm_mul, norm_smul]
  simp only [map_inv₀, RCLike.conj_ofReal, norm_inv, RCLike.norm_ofReal, abs_norm]
  field_simp

/-- `y` is an option of a touched clause; `o` is the other option (the *mate*). -/
def TouchedPair (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (a b : ι → V) (p : H) (o y : V) : Prop := ∃ i, clauseLoss 𝕜 x a b p i = 0 ∧ Clause a b i o y

/-- `u → y`: `u` excludes the mate of `y`, and `u ≠ y`. -/
def Turns (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (A : V → V → Prop) (a b : ι → V) (p : H) (u y : V) : Prop :=
  u ≠ y ∧ ∃ o, TouchedPair 𝕜 x a b p o y ∧ A u o

/-- Every path of arrows between options of touched clauses has at most `d` vertices. -/
def TurnsAtMost (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (A : V → V → Prop) (a b : ι → V) (p : H) (d : ℕ) : Prop :=
  ∀ l : List V, (∀ y ∈ l, ∃ o, TouchedPair 𝕜 x a b p o y) → l.IsChain (Turns 𝕜 x A a b p) → l.length ≤ d

theorem walk_turn (hx : Fits 𝕜 x A a b) {p : H} (hp : p ≠ 0) {l : Lit V} {P}
    (h : IsWalk (Step A a b) l P (opp l)) :
    π / 2 ≤ (P.map fun e => turn (1 - sq 𝕜 p (x e.1.1) - sq 𝕜 p (x e.2.1))).sum := by
  obtain ⟨w, w0, w1, w2, w3⟩ := h.toFun
  rw [w3 fun e => turn (1 - sq 𝕜 p (x e.1.1) - sq 𝕜 p (x e.2.1))]
  have h1 : ‖((‖p‖ : ℝ)⁻¹ : 𝕜) • p‖ = 1 := by
    have hn : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hp
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]; field_simp
  have := oddWalk_turn (𝕜 := 𝕜) (odd_of_walk h) h1 (fun i => x (w i).1)
    (by simp only [w0, w1, opp_fst]) (fun i hi => step_orth hx.orth hx.options (w2 i hi))
  simpa only [sq_normalise] using this

open Classical in
/-- Along a walk without excursions over touched clauses, the touched clauses come in runs of at most `d`. -/
theorem runs {p : H} (g : ι → ℝ) (hg : g = clauseLoss 𝕜 x a b p) {d : ℕ}
    (hd : ∀ c : List V, (∀ y ∈ c, ∃ o, TouchedPair 𝕜 x a b p o y) →
      c.IsChain (fun y u => Turns 𝕜 x A a b p u y) → c.length ≤ d) :
    ∀ (L : List (Lit V × Lit V)) (s t : Lit V), IsWalk (Step A a b) s L t → s.2 = true →
    (∀ L₁ L₂ o y i, L = L₁ ++ ((y, true), (o, false)) :: ((o, false), (y, true)) :: L₂ →
      Clause a b i o y → g i ≠ 0) →
    ∀ c : List V, (∀ y ∈ c, ∃ o, TouchedPair 𝕜 x a b p o y) →
      c.IsChain (fun y u => Turns 𝕜 x A a b p u y) → (∀ y ∈ c.head?, y = s.1) →
      (labels a b L).countP (fun i => g i = 0) + c.length ≤
        d + d * (labels a b L).countP (fun i => ¬g i = 0)
  | [], s, t, _, _, _, c, hc1, hc2, _ => by simpa [labels] using hd c hc1 hc2
  | [e], s, t, h, hs, _, c, hc1, hc2, _ => by
    have : e.1.2 = true := by rw [h.1]; exact hs
    rw [labels_cons_neg this]; simpa [labels] using hd c hc1 hc2
  | e :: f :: L, s, t, h, hs, hno, c, hc1, hc2, hc3 => by
    obtain ⟨rfl, h1, h2, h3, h4⟩ := h
    have he : e.2.2 = false ∧ A e.1.1 e.2.1 := by
      rcases h1 with ⟨-, h, h'⟩ | ⟨h, -⟩
      · exact ⟨h, h'⟩
      · rw [hs] at h; simp at h
    have hf1 : f.1.2 = false := by rw [h2]; exact he.1
    have hf2 : f.2.2 = true := by
      rcases h3 with ⟨h, -⟩ | ⟨-, h, -⟩
      · rw [hf1] at h; simp at h
      · exact h
    obtain ⟨i, hi, hcl⟩ := lab_pos hf1 h3
    rw [labels_cons_neg hs, labels_cons_pos hi]
    have hno' : ∀ L₁ L₂ o y i, L = L₁ ++ ((y, true), (o, false)) :: ((o, false), (y, true)) :: L₂ →
        Clause a b i o y → g i ≠ 0 := fun L₁ L₂ o y i hL => hno (e :: f :: L₁) L₂ o y i (by rw [hL]; rfl)
    have ih := runs g hg hd L f.2 t h4 hf2 hno'
    have hclen := hd c hc1 hc2
    by_cases hz : g i = 0
    · have hp : TouchedPair 𝕜 x a b p f.1.1 f.2.1 := ⟨i, by rw [← hg]; exact hz, hcl⟩
      have := ih (f.2.1 :: c) (by
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨_, hp⟩
          · exact hc1 y hy) (by
          match c, hc2, hc3 with
          | [], _, _ => exact List.isChain_singleton _
          | u :: c, hc2, hc3 =>
            refine List.isChain_cons_cons.2 ⟨?_, hc2⟩
            have hu : u = e.1.1 := hc3 u rfl
            refine ⟨fun huy => ?_, f.1.1, hp, by rw [hu, h2]; exact he.2⟩
            refine hno [] L f.1.1 f.2.1 i ?_ hcl hz
            have e1 : e = ((f.2.1, true), (f.1.1, false)) :=
              Prod.ext (Prod.ext (hu.symm.trans huy) hs) (Prod.ext (by rw [h2]) he.1)
            have e2 : f = ((f.1.1, false), (f.2.1, true)) := Prod.ext (Prod.ext rfl hf1) (Prod.ext rfl hf2)
            rw [List.nil_append, ← e1, ← e2]) (by simp)
      simp only [List.countP_cons, hz, List.length_cons] at this ⊢
      simp at this ⊢; omega
    · have := ih [] (by simp) List.isChain_nil (by simp)
      simp only [List.countP_cons, hz, List.length_nil] at this ⊢
      simp at this ⊢
      rw [mul_add]; omega

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Turn budget** (math-model 009), general form: a contradiction among the clauses, total loss
`M ≤ 1/2` at `p`.  `U` = number of clauses with positive loss, `N = T` or, with a bound `d` for the paths, `min(T, U(1+d))`. -/
theorem turn_core [Fintype ι] (hx : Fits 𝕜 x A a b)
    (h : ∃ l, ReflTransGen (Step A a b) l (opp l) ∧ ReflTransGen (Step A a b) (opp l) l)
    {p : H} (hp : p ≠ 0) (hM : ∑ i, clauseLoss 𝕜 x a b p i ≤ 1 / 2) {d N : ℕ}
    (hN : N = Fintype.card ι ∨ TurnsAtMost 𝕜 x A a b p d ∧
      N = min (Fintype.card ι) ((Finset.univ.filter fun i => clauseLoss 𝕜 x a b p i ≠ 0).card * (1 + d))) :
    (0 < (Finset.univ.filter fun i => clauseLoss 𝕜 x a b p i ≠ 0).card ∧ 0 < N) ∧ π / 2 ≤ ∑ i, turn (clauseLoss 𝕜 x a b p i) + N * turn ((∑ i, clauseLoss 𝕜 x a b p i) / N) := by
  set g := clauseLoss 𝕜 x a b p with hg
  have hg0 : ∀ i, 0 ≤ g i := clauseLoss_nonneg hx hp
  set X : V → ℝ := fun v => sq 𝕜 p (x v) with hX
  -- closed walks that still cost 180 degrees and use each clause at most twice
  let Q : List (Lit V × Lit V) → Prop := fun L => (∃ s, IsWalk (Step A a b) s L s) ∧
    π ≤ (L.map fun e => turn (1 - X e.1.1 - X e.2.1)).sum ∧ ∀ i, (labels a b L).count i ≤ 2
  have hex : ∃ n L, Q L ∧ L.length = n := by
    obtain ⟨l₀, h1, h2⟩ := h
    obtain ⟨l, P, R, hP, hR, hc⟩ := exists_two_walks h1 h2
    refine ⟨_, P ++ R, ⟨⟨l, isWalk_append.2 ⟨_, hP, hR⟩⟩, ?_, hc⟩, rfl⟩
    have a1 := walk_turn hx hp hP
    have a2 := walk_turn hx hp (l := opp l) (P := R) (by rwa [opp_opp])
    rw [List.map_append, List.sum_append]; linarith
  obtain ⟨L₀, hL₀, hn⟩ := Nat.find_spec hex
  have hmin : ∀ L', Q L' → L₀.length ≤ L'.length := fun L' h' => hn ▸ Nat.find_min' hex ⟨L', h', rfl⟩
  -- the walk uses an untouched clause
  have hcl : ∀ {s L}, IsWalk (Step A a b) s L s →
      (L.map fun e => 1 - X e.1.1 - X e.2.1).sum = 2 * ((labels a b L).map g).sum := by
    intro s L hw
    have := walk_loss hw X
    rw [this]; ring_nf; rfl
  have hunt : ∃ i ∈ labels a b L₀, g i ≠ 0 := by
    by_contra! hz
    obtain ⟨⟨s, hw⟩, hc, -⟩ := hL₀
    have h1 := hcl hw
    have h2 : ((labels a b L₀).map g).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hz i hi
    rw [h2, mul_zero] at h1
    have h3 : ∀ e ∈ L₀, 1 - X e.1.1 - X e.2.1 = 0 := by
      intro e he
      have h4 : ∀ y ∈ L₀.map (fun e => 1 - X e.1.1 - X e.2.1), 0 ≤ y := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact edge_nonneg hp (step_orth hx.orth hx.options (hw.rel e he))
      have h5 := List.single_le_sum h4 _ (List.mem_map_of_mem he)
      exact le_antisymm (h1 ▸ h5) (h4 _ (List.mem_map_of_mem he))
    have h4 : (L₀.map fun e => turn (1 - X e.1.1 - X e.2.1)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      rw [h3 e he, turn_zero]
    rw [h4] at hc; linarith [pi_pos]
  obtain ⟨i₀, hi₀, hgi₀⟩ := hunt
  -- start with such a clause
  obtain ⟨e, he, hel⟩ := List.mem_filterMap.1 hi₀
  obtain ⟨L₁, L₂, hL12⟩ := List.append_of_mem he
  obtain ⟨⟨s, hw₀⟩, hcost₀, hcount₀⟩ := id hL₀
  rw [hL12] at hw₀
  obtain ⟨u, hw1, hw2⟩ := isWalk_append.1 hw₀
  have hue : e.1 = u := hw2.1
  have hperm : (e :: (L₂ ++ L₁)).Perm L₀ := by
    rw [hL12, ← List.cons_append]; exact List.perm_append_comm
  have hw : IsWalk (Step A a b) u (e :: (L₂ ++ L₁)) u := by
    rw [← List.cons_append]; exact isWalk_append.2 ⟨s, hw2, hw1⟩
  have hpos : e.1.2 = false := by
    by_contra h'
    rw [lab_neg (by simpa using h')] at hel; simp at hel
  set L := e :: (L₂ ++ L₁) with hL
  have hQ : Q L := ⟨⟨u, hw⟩, by rw [(hperm.map _).sum_eq]; exact hcost₀,
    fun i => by rw [(labels_perm hperm).count_eq]; exact hcount₀ i⟩
  have hno : ∀ M₁ M₂ o y i, L = M₁ ++ ((y, true), (o, false)) :: ((o, false), (y, true)) :: M₂ →
      Clause a b i o y → g i ≠ 0 := by
    intro M₁ M₂ o y i hM hcl' hz
    obtain ⟨⟨s', hw'⟩, hcost, hcount⟩ := id hQ
    rw [hM] at hw' hcost hcount
    obtain ⟨m, k1, k2⟩ := isWalk_append.1 hw'
    obtain ⟨k3, -, k4, -, k5⟩ := k2
    have hXz : 1 - X y - X o = 0 := by
      rw [← hz]
      rcases hcl' with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5, h6] <;> simp only [hg, hX, clauseLoss] <;> ring
    have hXz' : 1 - X o - X y = 0 := by linarith
    have := hmin (M₁ ++ M₂) ⟨⟨s', isWalk_append.2 ⟨m, k1, by rw [← k3]; exact k5⟩⟩, ?_, fun j => ?_⟩
    · have hl := hperm.length_eq
      rw [hM] at hl
      simp only [List.length_append, List.length_cons] at hl this; omega
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hXz, hXz', turn_zero,
        zero_add] at hcost ⊢
      exact hcost
    · refine le_trans (List.Sublist.count_le j ?_) (hcount j)
      exact List.Sublist.filterMap _ (List.Sublist.append_left
        ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) _)
  -- count
  have hstep := hw.2.1
  have hrest := hw.2.2
  have he2 : e.2.2 = true := by
    rcases hstep with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [hpos] at h; simp at h
    · exact h
  have hlabL : labels a b L = i₀ :: labels a b (L₂ ++ L₁) := labels_cons_pos hel _
  have hrun := fun hd' => runs (p := p) (d := d) g hg hd' (L₂ ++ L₁) e.2 u hrest he2
    (fun M₁ M₂ o y i hM => hno (e :: M₁) M₂ o y i (by rw [hL, hM]; rfl)) [] (by simp) List.isChain_nil (by simp)
  set Λ := labels a b L with hΛ
  set U := (Finset.univ.filter fun i => g i ≠ 0).card with hU
  have htot : Λ.length = Λ.countP (fun i => g i = 0) + Λ.countP (fun i => ¬g i = 0) := by
    have := List.length_eq_countP_add_countP (fun i => decide (g i = 0)) (l := Λ)
    simpa using this
  have hU2 : Λ.countP (fun i => ¬g i = 0) ≤ 2 * U := by
    rw [List.countP_eq_length_filter, length_labels]
    have : ∀ i, (Λ.filter fun i => ¬g i = 0).count i ≤ if g i ≠ 0 then 2 else 0 := by
      intro i
      by_cases hi : g i = 0
      · simp [List.count_eq_zero, hi]
      · rw [ite_eq_left hi]
        exact (List.Sublist.count_le i List.filter_sublist).trans (hQ.2.2 i)
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrun' : TurnsAtMost 𝕜 x A a b p d → Λ.countP (fun i => g i = 0) ≤ d * Λ.countP (fun i => ¬g i = 0) := by
    intro hd
    have hd' : ∀ c : List V, (∀ y ∈ c, ∃ o, TouchedPair 𝕜 x a b p o y) →
        c.IsChain (fun y u => Turns 𝕜 x A a b p u y) → c.length ≤ d := by
      intro c h1 h2
      have := hd c.reverse (by simpa using h1) (List.isChain_reverse.2 h2)
      simpa using this
    have hrun := hrun hd'
    rw [hlabL]
    simp only [List.countP_cons, hgi₀, List.length_nil] at hrun ⊢
    simp at hrun ⊢
    rw [mul_add]; omega
  have hlen1 : Λ.length ≤ 2 * Fintype.card ι := by
    rw [length_labels]
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => hQ.2.2 i).trans (le_of_eq ?_)
    rw [Finset.card_univ, smul_eq_mul, mul_comm]
  have hlen2 : TurnsAtMost 𝕜 x A a b p d → Λ.length ≤ 2 * (U * (1 + d)) := by
    intro hd
    have hrun' := hrun' hd
    rw [htot]
    calc _ ≤ d * Λ.countP (fun i => ¬g i = 0) + Λ.countP (fun i => ¬g i = 0) := by omega
      _ = (1 + d) * Λ.countP (fun i => ¬g i = 0) := by ring
      _ ≤ (1 + d) * (2 * U) := by gcongr
      _ = _ := by ring
  have hlenN : Λ.length ≤ 2 * N := by
    rcases hN with hN | ⟨hd, hN⟩
    · rw [hN]; exact hlen1
    · have := hlen2 hd
      rw [hN]; omega
  have hΛ0 : 0 < Λ.length := by rw [hlabL]; simp
  have hN0 : 0 < N := by omega
  refine ⟨⟨Finset.card_pos.2 ⟨i₀, by simpa using hgi₀⟩, hN0⟩, ?_⟩
  -- the negative steps
  set neg := L.filter fun e => e.1.2 with hneg
  have hsum1 : ((labels a b L).map g).sum ≤ 2 * ∑ i, g i := by
    rw [sum_labels, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hQ.2.2 i) (hg0 i)
  have hsum2 : ((labels a b L).map fun i => turn (g i)).sum ≤ 2 * ∑ i, turn (g i) := by
    rw [sum_labels, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hQ.2.2 i) (turn_nonneg _)
  have s1 := walk_split hw X id
  have s2 := walk_split hw X turn
  have s3 := walk_split hw X fun _ => 1
  have s4 := hcl hw
  simp only [id] at s1
  have hnegsum : (neg.map fun e => 1 - X e.1.1 - X e.2.1).sum = ((labels a b L).map g).sum := by
    have : ((labels a b L).map fun i => 1 - X (a i) - X (b i)).sum = ((labels a b L).map g).sum := rfl
    linarith
  have hneglen : neg.length = Λ.length := by
    have h1 := walk_length hw
    simp at s3
    have h2 : L.length = Λ.length + neg.length := by exact_mod_cast s3
    have h3 : (L.length : ℤ) = 2 * Λ.length := by rw [h1]; ring
    omega
  have havg := list_turn_le (neg.map fun e => 1 - X e.1.1 - X e.2.1) (by
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      exact edge_nonneg hp (step_orth hx.orth hx.options (hw.rel e (List.mem_filter.1 he).1)))
    (by rw [hnegsum]; linarith) (m := 2 * N) (by rw [List.length_map, hneglen]; exact hlenN) (by omega)
  rw [List.map_map, hnegsum] at havg
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hle : turn (((labels a b L).map g).sum / ((2 * N : ℕ) : ℝ)) ≤ turn ((∑ i, g i) / N) := by
    apply turn_mono
    push_cast
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hcost := hQ.2.1
  rw [s2] at hcost
  have e1 : ((labels a b L).map fun i => turn (1 - X (a i) - X (b i))).sum
      = ((labels a b L).map fun i => turn (g i)).sum := rfl
  have e2 : (neg.map (turn ∘ fun e => 1 - X e.1.1 - X e.2.1)).sum
      = (neg.map fun e => turn (1 - X e.1.1 - X e.2.1)).sum := rfl
  rw [e1] at hcost
  rw [e2] at havg
  have h7 : ((2 * N : ℕ) : ℝ) * turn (((labels a b L).map g).sum / ((2 * N : ℕ) : ℝ))
      ≤ 2 * (N * turn ((∑ i, g i) / N)) := by
    push_cast at hle ⊢
    rw [mul_assoc]; gcongr
  linarith

end TwoChoices
