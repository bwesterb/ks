import NineRequired.Select
import NineRequired.Rows
import NineRequired.FourPairs

/-!
# From bases to sign models

Five impossible sets of bases (`Conf.no_A` … `Conf.no_D`, `Conf.no_4`), and the case distinction of 027c.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace NineRequired

variable {V : Type} {x : V → E} {v : V}

/-- Two bases are in contact. -/
def InC (x : V → E) (v : V) (A B : Finset V) : Prop := ∃ a b, Contact x v A B a b

/-- A base is touched: one of its rays is orthogonal to `v`. -/
def Touched (x : V → E) (v : V) (t : Finset V) : Prop := ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0

theorem InC.symm {A B : Finset V} (h : InC x v A B) : InC x v B A := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨b, a, h.disj.symm, h.memB, h.memA, h.actB, h.actA, by rw [real_inner_comm]; exact h.orth⟩

/-- Unit vectors on the side of `v`. -/
noncomputable def yy (x : V → E) (v a : V) : E := ((if 0 ≤ ⟪x v, x a⟫_ℝ then 1 else -1) * ‖x a‖⁻¹ : ℝ) • x a

theorem yy_coef (hx : IsRays x) (a : V) : ((if 0 ≤ ⟪x v, x a⟫_ℝ then 1 else -1) * ‖x a‖⁻¹ : ℝ) ≠ 0 := by
  have := inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero a))
  split_ifs
  · simpa using this
  · simpa using this

theorem yy_norm (hx : IsRays x) (a : V) : ‖yy x v a‖ = 1 := by
  have := norm_ne_zero_iff.2 (hx.ne_zero a)
  unfold yy
  rw [norm_smul, norm_mul, norm_inv, norm_norm]
  split_ifs <;> simp [this]

theorem yy_inner (hx : IsRays x) (a b : V) : ⟪yy x v a, yy x v b⟫_ℝ = 0 ↔ ⟪x a, x b⟫_ℝ = 0 := by
  unfold yy
  rw [real_inner_smul_left, real_inner_smul_right]
  exact ⟨fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (yy_coef hx a))).resolve_left (yy_coef hx b), fun h => by rw [h, mul_zero, mul_zero]⟩

theorem yy_pos (hx : IsRays x) {a : V} (h : ⟪x v, x a⟫_ℝ ≠ 0) : 0 < ⟪x v, yy x v a⟫_ℝ := by
  have := inv_pos.2 (norm_pos_iff.2 (hx.ne_zero a))
  unfold yy
  rw [real_inner_smul_right]
  split_ifs with h1
  · rw [one_mul]; exact mul_pos this (lt_of_le_of_ne h1 h.symm)
  · push Not at h1
    nlinarith [mul_pos this (neg_pos.2 h1)]

theorem yy_zero {a : V} (h : ⟪x v, x a⟫_ℝ = 0) : ⟪x v, yy x v a⟫_ℝ = 0 := by
  unfold yy; rw [real_inner_smul_right, h, mul_zero]

theorem yy_rays (hx : IsRays x) : BowTies.IsRays (yy x v) := by
  refine ⟨fun a => smul_ne_zero (yy_coef hx a) (hx.ne_zero a), fun a b hab r h => ?_⟩
  have ca := yy_coef (v := v) hx a; have cb := yy_coef (v := v) hx b
  unfold yy at h
  generalize ((if 0 ≤ ⟪x v, x a⟫_ℝ then 1 else -1) * ‖x a‖⁻¹ : ℝ) = α at *
  generalize ((if 0 ≤ ⟪x v, x b⟫_ℝ then 1 else -1) * ‖x b‖⁻¹ : ℝ) = β at *
  refine hx.not_parallel a b hab (β⁻¹ * (r * α)) ?_
  rw [mul_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ cb, one_smul]

/-- The rays of a touched base. -/
theorem labelT (hx : IsRays x) {t : Finset V} (ht : IsBase x t) (hv : v ∉ t) (h : Touched x v t) :
    ∃ (q : ℕ → V) (h : V), h ∈ t ∧ ⟪x v, x h⟫_ℝ = 0 ∧ (∀ s < 2, q s ∈ t ∧ ⟪x v, x (q s)⟫_ℝ ≠ 0 ∧ q s ≠ h) ∧ q 0 ≠ q 1 ∧
      ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 → ∃ s < 2, q s = a := by
  classical
  obtain ⟨h, hh, h0⟩ := h
  have hc : (t.erase h).card = 2 := by rw [Finset.card_erase_of_mem hh, ht.card_eq]
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 hc
  have ma : a ∈ t.erase h := by rw [e]; simp
  have mb : b ∈ t.erase h := by rw [e]; simp
  rw [Finset.mem_erase] at ma mb
  refine ⟨fun s => if s = 0 then a else b, h, hh, h0, fun s hs => ?_, by simpa using hab, fun c hc hca => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨ma.2, fun h1 => ma.1 (separate hx ht hv ma.2 hh h1 h0), ma.1⟩
    · exact ⟨mb.2, fun h1 => mb.1 (separate hx ht hv mb.2 hh h1 h0), mb.1⟩
  · have : c ∈ t.erase h := Finset.mem_erase.2 ⟨fun h1 => hca (h1 ▸ h0), hc⟩
    rw [e, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩

/-- The rays of a base. -/
theorem labelG {t : Finset V} (ht : IsBase x t) : ∃ q : ℕ → V, (∀ s < 3, q s ∈ t) ∧ (∀ s < 3, ∀ s' < 3, q s = q s' → s = s') ∧
    ∀ a ∈ t, ∃ s < 3, q s = a := by
  classical
  let e := t.equivFinOfCardEq ht.card_eq
  refine ⟨fun s => if h : s < 3 then (e.symm ⟨s, h⟩).val else (e.symm 0).val, fun s hs => ?_, fun s hs s' hs' h => ?_, fun a ha => ?_⟩
  · simp only [hs, dite_true]; exact (e.symm _).2
  · simp only [hs, hs', dite_true] at h
    exact congrArg Fin.val (e.symm.injective (Subtype.ext h))
  · exact ⟨(e ⟨a, ha⟩).val, Fin.is_lt _, by simp⟩

/-- Rays at a right angle, neither in the base of the other: the bases are disjoint. -/
theorem disj_of_orth (hx : IsRays x) {A B : Finset V} (hA : IsBase x A) (hB : IsBase x B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (haB : a ∉ B) (hbA : b ∉ A) (h : ⟪x a, x b⟫_ℝ = 0) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro z zA zB
  have hbz : b ≠ z := fun h => hbA (h ▸ zA)
  have h2 : ⟪x b, x z⟫_ℝ = 0 := (hB.isClique hb zB hbz).2
  have h1 : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  exact haB (separate hx hA hbA ha zA h1 h2 ▸ zB)

/-- **Different touched bases share no ray that is not orthogonal to `v`.** -/
theorem touched_share (hx : IsRays x) {A B : Finset V} (hA : IsBase x A) (hB : IsBase x B) (vA : v ∉ A) (_ : v ∉ B)
    (tA : Touched x v A) (tB : Touched x v B) (hAB : A ≠ B) {a : V} (ha : a ∈ A) (ha' : a ∈ B) : ⟪x v, x a⟫_ℝ = 0 := by
  classical
  by_contra hact
  obtain ⟨h, hh, h0⟩ := tA
  obtain ⟨k, hk, k0⟩ := tB
  have ah : a ≠ h := fun e => hact (e ▸ h0)
  have ak : a ≠ k := fun e => hact (e ▸ k0)
  have o1 := (hA.isClique ha hh ah).2
  have o2 := (hB.isClique ha' hk ak).2
  have hk' : h = k := by
    by_contra hne
    exact BowTies.no_ring_of_four (bowRays hx) (a := v) (b := h) (c := a) (d := k) (fun e => vA (e ▸ ha)) hne h0
      (hA.isClique hh ha ah.symm).2 o2 (by change ⟪x k, x v⟫_ℝ = 0; rw [real_inner_comm]; exact k0)
  subst hk'
  refine hAB (Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by rw [hA.card_eq, hB.card_eq]))
  by_contra hcB
  have h1 : a ≠ c := fun e => hcB (e ▸ ha')
  have h2 : h ≠ c := fun e => hcB (e ▸ hk)
  exact ah (separate hx hB hcB ha' hk (hA.isClique hc ha h1.symm).2 (hA.isClique hc hh h2.symm).2)

/-- **The model of a set of bases**: `T i`, `i < b`, are touched, the members of `G` are full; every contact with a full one exists. -/
theorem model (hx : IsRays x) {b f : ℕ} (T : ℕ → Finset V) (hT : ∀ i < b, IsBase x (T i) ∧ v ∉ T i ∧ Touched x v (T i))
    (inj : ∀ i < b, ∀ j < b, i ≠ j → T i ≠ T j) (G : Finset (Finset V)) (hG : ∀ t ∈ G, IsBase x t ∧ ¬Touched x v t) (hc : G.card = f)
    (tg : ∀ i < b, ∀ B ∈ G, InC x v (T i) B) (gg : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B) :
    ∃ (p : ℕ → ℕ → V) (g : Fin f → ℕ → V), SignModel (yy x v) (x v) b f p g fun i j => InC x v (T i) (T j) := by
  classical
  let e := (G.equivFinOfCardEq hc).symm
  have he : ∀ j, IsBase x (e j).val ∧ ¬Touched x v (e j).val := fun j => hG _ (e j).2
  have hq : ∀ i, ∃ (q : ℕ → V) (h : V), i < b → h ∈ T i ∧ ⟪x v, x h⟫_ℝ = 0 ∧ (∀ s < 2, q s ∈ T i ∧ ⟪x v, x (q s)⟫_ℝ ≠ 0 ∧ q s ≠ h) ∧
      q 0 ≠ q 1 ∧ ∀ a ∈ T i, ⟪x v, x a⟫_ℝ ≠ 0 → ∃ s < 2, q s = a := by
    intro i
    by_cases hi : i < b
    · obtain ⟨q, h, H⟩ := labelT hx (hT i hi).1 (hT i hi).2.1 (hT i hi).2.2
      exact ⟨q, h, fun _ => H⟩
    · exact ⟨fun _ => v, v, fun h => absurd h hi⟩
  choose p h hp using hq
  choose g g1 g2 g3 using fun j => labelG (he j).1
  have gact : ∀ j, ∀ a ∈ (e j).val, ⟪x v, x a⟫_ℝ ≠ 0 := fun j a ha h0 => (he j).2 ⟨a, ha, h0⟩
  have ggc : ∀ j k, j ≠ k → InC x v (e j).val (e k).val := fun j k hjk =>
    gg _ (e j).2 _ (e k).2 fun h => hjk (e.injective (Subtype.ext h))
  have porth : ∀ i < b, ⟪x (p i 0), x (p i 1)⟫_ℝ = 0 := fun i hi => by
    obtain ⟨-, -, h3, h4, -⟩ := hp i hi
    exact ((hT i hi).1.isClique (h3 0 (by norm_num)).1 (h3 1 (by norm_num)).1 h4).2
  have pne : ∀ i < b, ∀ s < 2, ∀ i' < b, ∀ s' < 2, p i s = p i' s' → i = i' ∧ s = s' := by
    intro i hi s hs i' hi' s' hs' heq
    obtain ⟨-, -, h3, h4, -⟩ := hp i hi
    obtain ⟨-, -, k3, -, -⟩ := hp i' hi'
    have hii : i = i' := by
      by_contra hne
      exact (h3 s hs).2.1 (touched_share hx (hT i hi).1 (hT i' hi').1 (hT i hi).2.1 (hT i' hi').2.1 (hT i hi).2.2 (hT i' hi').2.2
        (inj i hi i' hi' hne) (h3 s hs).1 (by rw [heq]; exact (k3 s' hs').1))
    subst hii
    refine ⟨rfl, ?_⟩
    interval_cases s <;> interval_cases s' <;> first | rfl | exact absurd heq h4 | exact absurd heq.symm h4
  refine ⟨p, g, ⟨yy_rays hx, yy_norm hx, fun i hi s hs => yy_pos hx ((hp i hi).2.2.1 s hs).2.1, fun j s hs => yy_pos hx (gact j _ (g1 j s hs)),
    fun i hi => (yy_inner hx _ _).2 (porth i hi), fun i hi => ?_, fun j s hs t ht hst => ?_, pne, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hp i hi
    have cl := (hT i hi).1.isClique
    have k0 := h3 0 (by norm_num); have k1 := h3 1 (by norm_num)
    refine ext_inner_right ℝ fun c => ?_
    rw [expand (yy_norm (v := v) hx (p i 0)) (yy_norm hx (p i 1)) (yy_norm hx (h i)) ((yy_inner hx _ _).2 (porth i hi))
      ((yy_inner hx _ _).2 (cl k0.1 h1 k0.2.2).2) ((yy_inner hx _ _).2 (cl k1.1 h1 k1.2.2).2) (x v) c, yy_zero h2, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm c, real_inner_comm c]
    ring
  · exact (yy_inner hx _ _).2 ((he j).1.isClique (g1 j s hs) (g1 j t ht) fun h => hst (g2 j s hs t ht h)).2
  · intro j s hs j' s' hs' heq
    have hjj : j = j' := by
      by_contra hne
      obtain ⟨a, b', hab⟩ := ggc j j' hne
      exact Finset.disjoint_left.1 hab.disj (g1 j s hs) (heq ▸ g1 j' s' hs')
    subst hjj
    exact ⟨rfl, g2 j s hs s' hs' heq⟩
  · intro i hi s hs j t ht heq
    obtain ⟨a, b', hab⟩ := tg i hi _ (e j).2
    exact Finset.disjoint_left.1 hab.disj ((hp i hi).2.2.1 s hs).1 (heq ▸ g1 j t ht)
  · intro i hi j
    obtain ⟨a, b', hab⟩ := tg i hi _ (e j).2
    obtain ⟨s, hs, rfl⟩ := (hp i hi).2.2.2.2 a hab.memA hab.actA
    obtain ⟨t, ht, rfl⟩ := g3 j b' hab.memB
    exact ⟨s, hs, t, ht, (yy_inner hx _ _).2 hab.orth⟩
  · intro j k hjk
    obtain ⟨a, b', hab⟩ := ggc j k hjk
    obtain ⟨s, hs, rfl⟩ := g3 j a hab.memA
    obtain ⟨t, ht, rfl⟩ := g3 k b' hab.memB
    exact ⟨s, hs, t, ht, (yy_inner hx _ _).2 hab.orth⟩
  · intro i hi j hj _ hC
    obtain ⟨a, b', hab⟩ := hC
    obtain ⟨s, hs, rfl⟩ := (hp i hi).2.2.2.2 a hab.memA hab.actA
    obtain ⟨t, ht, rfl⟩ := (hp j hj).2.2.2.2 b' hab.memB hab.actB
    exact ⟨s, hs, t, ht, (yy_inner hx _ _).2 hab.orth⟩
  · intro i hi j hj hij hC s hs t ht h0
    have h0 := (yy_inner hx _ _).1 h0
    obtain ⟨m1, a1, -⟩ := (hp i hi).2.2.1 s hs
    obtain ⟨m2, a2, -⟩ := (hp j hj).2.2.1 t ht
    have sh := fun (a : V) (h1 : a ∈ T i) (h2 : a ∈ T j) => touched_share hx (hT i hi).1 (hT j hj).1 (hT i hi).2.1 (hT j hj).2.1
      (hT i hi).2.2 (hT j hj).2.2 (inj i hi j hj hij) h1 h2
    exact hC ⟨_, _, disj_of_orth hx (hT i hi).1 (hT j hj).1 m1 m2 (fun h => a1 (sh _ m1 h)) (fun h => a2 (sh _ h m2)) h0, m1, m2, a1, a2, h0⟩

/-- A list of bases that miss `v`. -/
structure Conf (x : V → E) (v : V) (F : Finset (Finset V)) : Prop where
  rays : IsRays x
  base : ∀ t ∈ F, IsBase x t ∧ v ∉ t

open Classical in
/-- The touched and the full bases of `F`. -/
noncomputable def tou (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Finset V) := F.filter (Touched x v)

open Classical in
noncomputable def ful (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Finset V) := F.filter fun t => ¬Touched x v t

namespace Conf
variable {F G : Finset (Finset V)} (H : Conf x v F)
include H

theorem build {b f : ℕ} (T : ℕ → Finset V) (hT : ∀ i < b, T i ∈ tou x v F) (inj : ∀ i < b, ∀ j < b, i ≠ j → T i ≠ T j)
    (hG : G ⊆ ful x v F) (hc : G.card = f) (tg : ∀ i < b, ∀ B ∈ G, InC x v (T i) B) (gg : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B) :
    ∃ (p : ℕ → ℕ → V) (g : Fin f → ℕ → V), SignModel (yy x v) (x v) b f p g fun i j => InC x v (T i) (T j) := by
  classical
  refine model H.rays T (fun i hi => ?_) inj G (fun t ht => ?_) hc tg gg
  · have h := Finset.mem_filter.1 (hT i hi)
    exact ⟨(H.base _ h.1).1, (H.base _ h.1).2, h.2⟩
  · have h := Finset.mem_filter.1 (hG ht)
    exact ⟨(H.base _ h.1).1, h.2⟩

/-- Three touched bases with their contacts. -/
theorem three {f : ℕ} {a b c : Finset V} (ha : a ∈ tou x v F) (hb : b ∈ tou x v F) (hc : c ∈ tou x v F) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (hG : G ⊆ ful x v F) (hc' : G.card = f) (tg : ∀ t ∈ tou x v F, ∀ B ∈ G, InC x v t B)
    (gg : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B) :
    ∃ (p : ℕ → ℕ → V) (g : Fin f → ℕ → V), SignModel (yy x v) (x v) 3 f p g fun i j => InC x v ([a, b, c].getD i ∅) ([a, b, c].getD j ∅) := by
  have m : ∀ i < 3, [a, b, c].getD i ∅ ∈ tou x v F := by intro i hi; interval_cases i <;> assumption
  refine H.build _ m ?_ hG hc' (fun i hi => tg _ (m i hi)) gg
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ab
    | exact ac
    | exact bc
    | exact ab.symm
    | exact ac.symm
    | exact bc.symm

theorem four {f : ℕ} {a b c d : Finset V} (ha : a ∈ tou x v F) (hb : b ∈ tou x v F) (hc : c ∈ tou x v F) (hd : d ∈ tou x v F) (ab : a ≠ b)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (hG : G ⊆ ful x v F) (hc' : G.card = f)
    (tg : ∀ t ∈ tou x v F, ∀ B ∈ G, InC x v t B) (gg : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B) :
    ∃ (p : ℕ → ℕ → V) (g : Fin f → ℕ → V),
      SignModel (yy x v) (x v) 4 f p g fun i j => InC x v ([a, b, c, d].getD i ∅) ([a, b, c, d].getD j ∅) := by
  have m : ∀ i < 4, [a, b, c, d].getD i ∅ ∈ tou x v F := by intro i hi; interval_cases i <;> assumption
  refine H.build _ m ?_ hG hc' (fun i hi => tg _ (m i hi)) gg
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ab
    | exact ac
    | exact ad
    | exact bc
    | exact bd
    | exact cd
    | exact ab.symm
    | exact ac.symm
    | exact ad.symm
    | exact bc.symm
    | exact bd.symm
    | exact cd.symm

/-- **Four touched bases are not pairwise in contact.** -/
theorem no_4 {S : Finset (Finset V)} (hS : S ⊆ tou x v F) (hc : S.card = 4) (h : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → InC x v A B) : False := by
  classical
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.1 hc
  have ma : a ∈ ({a, b, c, d} : Finset (Finset V)) := by simp
  have mb : b ∈ ({a, b, c, d} : Finset (Finset V)) := by simp
  have mc : c ∈ ({a, b, c, d} : Finset (Finset V)) := by simp
  have md : d ∈ ({a, b, c, d} : Finset (Finset V)) := by simp
  obtain ⟨p, g, M⟩ := H.four (G := ∅) (f := 0) (hS ma) (hS mb) (hS mc) (hS md) ab ac ad bc bd cd (by simp) (by simp) (by simp) (by simp)
  refine no_four M fun i hi j hj hij => ?_
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact h _ ma _ mb ab
    | exact h _ ma _ mc ac
    | exact h _ ma _ md ad
    | exact h _ mb _ mc bc
    | exact h _ mb _ md bd
    | exact h _ mc _ md cd
    | exact h _ mb _ ma ab.symm
    | exact h _ mc _ ma ac.symm
    | exact h _ md _ ma ad.symm
    | exact h _ mc _ mb bc.symm
    | exact h _ md _ mb bd.symm
    | exact h _ md _ mc cd.symm

/-- **Five touched bases, at most one missing contact.** -/
theorem five (hb : (tou x v F).card = 5) {r s : Finset V}
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬InC x v A B → (A = r ∧ B = s) ∨ (A = s ∧ B = r)) : False := by
  classical
  have sub : tou x v F ⊆ F := Finset.filter_subset _ _
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := (tou x v F).erase r) (n := 4) (by
    have := Finset.pred_card_le_card_erase (s := tou x v F) (a := r); omega)
  have hS' := hS.trans (Finset.erase_subset _ _)
  refine H.no_4 hS' hc fun A hA B hB hAB => ?_
  by_contra hcon
  rcases hm A (sub (hS' hA)) B (sub (hS' hB)) hAB hcon with ⟨h, -⟩ | ⟨-, h⟩
  · exact (Finset.mem_erase.1 (hS hA)).1 h
  · exact (Finset.mem_erase.1 (hS hB)).1 h

omit H in
/-- Full bases without a missing contact: drop `e`. -/
theorem drop {k : ℕ} (hk : k + 1 ≤ (ful x v F).card) (e : Finset V) : ∃ G ⊆ ful x v F, G.card = k ∧ e ∉ G := by
  classical
  obtain ⟨G, hG, hc⟩ := Finset.exists_subset_card_eq (s := (ful x v F).erase e) (n := k) (by
    have := Finset.pred_card_le_card_erase (s := ful x v F) (a := e); omega)
  exact ⟨G, hG.trans (Finset.erase_subset _ _), hc, fun h => (Finset.mem_erase.1 (hG h)).1 rfl⟩

omit H in
theorem tne {A B : Finset V} (hA : A ∈ tou x v F) (hB : B ∈ ful x v F) : A ≠ B := by
  classical
  rintro rfl
  exact (Finset.mem_filter.1 hB).2 (Finset.mem_filter.1 hA).2

/-- **Three touched and five full bases, at most one missing contact.** -/
theorem case3 (hb : (tou x v F).card = 3) (hf : (ful x v F).card = 5) {r s : Finset V}
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬InC x v A B → (A = r ∧ B = s) ∨ (A = s ∧ B = r)) : False := by
  classical
  have sub : tou x v F ⊆ F := Finset.filter_subset _ _
  have sub' : ful x v F ⊆ F := Finset.filter_subset _ _
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := Finset.card_eq_three.1 hb
  have ha : a ∈ tou x v F := by rw [e]; simp
  have hb' : b ∈ tou x v F := by rw [e]; simp
  have hc : c ∈ tou x v F := by rw [e]; simp
  by_cases all : InC x v a b ∧ InC x v a c ∧ InC x v b c
  · -- pattern A
    have key : ∃ G ⊆ ful x v F, G.card = 4 ∧ (∀ t ∈ tou x v F, ∀ B ∈ G, InC x v t B) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B := by
      by_cases hr : r ∈ ful x v F
      · obtain ⟨G, hG, hc, hn⟩ := drop (x := x) (v := v) (F := F) (k := 4) (by omega) r
        refine ⟨G, hG, hc, fun t ht B hB => ?_, fun A hA B hB hAB => ?_⟩
        · by_contra hcon
          rcases hm t (sub ht) B (sub' (hG hB)) (tne ht (hG hB)) hcon with ⟨h, -⟩ | ⟨-, h⟩
          · exact tne ht hr h
          · exact hn (h ▸ hB)
        · by_contra hcon
          rcases hm A (sub' (hG hA)) B (sub' (hG hB)) hAB hcon with ⟨h, -⟩ | ⟨-, h⟩
          · exact hn (h ▸ hA)
          · exact hn (h ▸ hB)
      · obtain ⟨G, hG, hc, hn⟩ := drop (x := x) (v := v) (F := F) (k := 4) (by omega) s
        refine ⟨G, hG, hc, fun t ht B hB => ?_, fun A hA B hB hAB => ?_⟩
        · by_contra hcon
          rcases hm t (sub ht) B (sub' (hG hB)) (tne ht (hG hB)) hcon with ⟨-, h⟩ | ⟨-, h⟩
          · exact hn (h ▸ hB)
          · exact hr (h ▸ hG hB)
        · by_contra hcon
          rcases hm A (sub' (hG hA)) B (sub' (hG hB)) hAB hcon with ⟨h, -⟩ | ⟨-, h⟩
          · exact hr (h ▸ hG hA)
          · exact hr (h ▸ hG hB)
    obtain ⟨G, hG, hc4, tg, gg⟩ := key
    obtain ⟨p, g, M⟩ := H.three ha hb' hc ab ac bc hG hc4 tg gg
    exact no_A M all.1 all.2.1 all.2.2
  · -- pattern B
    have key : ∀ a ∈ tou x v F, ∀ b ∈ tou x v F, ∀ c ∈ tou x v F, a ≠ b → a ≠ c → b ≠ c → ¬InC x v a b → False := by
      intro a ha b hb c hc ab ac bc hab
      have hm' : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬InC x v A B → (A = a ∧ B = b) ∨ (A = b ∧ B = a) := by
        intro A hA B hB hAB hcon
        have h1 := hm a (sub ha) b (sub hb) ab hab
        have h2 := hm A hA B hB hAB hcon
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · exact h2.symm
      obtain ⟨p, g, M⟩ := H.three (G := ful x v F) ha hb hc ab ac bc subset_rfl hf (fun t ht B hB => by
          by_contra hcon
          rcases hm' t (sub ht) B (sub' hB) (tne ht hB) hcon with ⟨-, h⟩ | ⟨-, h⟩
          · exact tne hb hB h.symm
          · exact tne ha hB h.symm) (fun A hA B hB hAB => by
          by_contra hcon
          rcases hm' A (sub' hA) B (sub' hB) hAB hcon with ⟨h, -⟩ | ⟨h, -⟩
          · exact tne ha hA h.symm
          · exact tne hb hA h.symm)
      refine no_B M hab ?_ ?_
      · by_contra hcon
        rcases hm' a (sub ha) c (sub hc) ac hcon with ⟨-, h⟩ | ⟨h, -⟩
        · exact bc h.symm
        · exact ab h
      · by_contra hcon
        rcases hm' b (sub hb) c (sub hc) bc hcon with ⟨h, -⟩ | ⟨-, h⟩
        · exact ab h.symm
        · exact ac h.symm
    by_cases h1 : InC x v a b
    · by_cases h2 : InC x v a c
      · exact key b hb' c hc a ha bc ab.symm ac.symm fun h3 => all ⟨h1, h2, h3⟩
      · exact key a ha c hc b hb' ac ab bc.symm h2
    · exact key a ha b hb' c hc ab ac bc h1

/-- **Four touched and four full bases, at most two missing contacts.** -/
theorem case4 (hb : (tou x v F).card = 4) (hf : (ful x v F).card = 4) {r s r' s' : Finset V}
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬InC x v A B → (A = r ∧ B = s) ∨ (A = s ∧ B = r) ∨ (A = r' ∧ B = s') ∨ (A = s' ∧ B = r')) : False := by
  classical
  have sub : tou x v F ⊆ F := Finset.filter_subset _ _
  have sub' : ful x v F ⊆ F := Finset.filter_subset _ _
  obtain ⟨i, hi, j, hj, ij, hC⟩ : ∃ i ∈ tou x v F, ∃ j ∈ tou x v F, i ≠ j ∧ ¬InC x v i j := by
    by_contra hcon
    push Not at hcon
    exact H.no_4 subset_rfl hb hcon
  -- all missing contacts are `{i, j}` and `{r, s}`
  obtain ⟨r, s, hm⟩ : ∃ r s, ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬InC x v A B → (A = i ∧ B = j) ∨ (A = j ∧ B = i) ∨ (A = r ∧ B = s) ∨ (A = s ∧ B = r) := by
    rcases hm i (sub hi) j (sub hj) ij hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r', s', hm⟩
    · exact ⟨r', s', fun A hA B hB hAB h => by have := hm A hA B hB hAB h; tauto⟩
    · exact ⟨r, s, fun A hA B hB hAB h => by have := hm A hA B hB hAB h; tauto⟩
    · exact ⟨r, s, fun A hA B hB hAB h => by have := hm A hA B hB hAB h; tauto⟩
  obtain ⟨k, l, kl, e⟩ := Finset.card_eq_two.1 (show ((tou x v F).erase i |>.erase j).card = 2 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ij.symm, hj⟩), Finset.card_erase_of_mem hi, hb])
  have mk : k ∈ ((tou x v F).erase i).erase j := by rw [e]; simp
  have ml : l ∈ ((tou x v F).erase i).erase j := by rw [e]; simp
  simp only [Finset.mem_erase] at mk ml
  obtain ⟨kj, ki, hk⟩ := mk
  obtain ⟨lj, li, hl⟩ := ml
  -- a full base off all missing contacts
  have good : ∀ G ⊆ ful x v F, (∀ B ∈ G, B ≠ r ∧ B ≠ s) →
      (∀ t ∈ tou x v F, ∀ B ∈ G, InC x v t B) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B := by
    intro G hG hn
    have h : ∀ A ∈ F, ∀ B ∈ G, A ≠ B → InC x v A B := by
      intro A hA B hB hAB
      by_contra hcon
      rcases hm A hA B (sub' (hG hB)) hAB hcon with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact tne hj (hG hB) h.symm
      · exact tne hi (hG hB) h.symm
      · exact (hn B hB).2 h
      · exact (hn B hB).1 h
    exact ⟨fun t ht B hB => h t (sub ht) B hB (tne ht (hG hB)), fun A hA => h A (sub' (hG hA))⟩
  by_cases hrs : r ∈ ful x v F ∨ s ∈ ful x v F
  · -- drop a full end: pattern C
    have inT : ∀ A ∈ tou x v F, ∀ B ∈ tou x v F, A ≠ B → ¬InC x v A B → (A = i ∧ B = j) ∨ (A = j ∧ B = i) := by
      intro A hA B hB hAB h
      rcases hm A (sub hA) B (sub hB) hAB h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hrs (not_or.2 ⟨fun h => tne hA h rfl, fun h => tne hB h rfl⟩)
      · exact absurd hrs (not_or.2 ⟨fun h => tne hB h rfl, fun h => tne hA h rfl⟩)
    have key : ∃ G ⊆ ful x v F, G.card = 3 ∧ (∀ t ∈ tou x v F, ∀ B ∈ G, InC x v t B) ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B := by
      have aux : ∀ e ∈ ful x v F, (e = r ∨ e = s) → ∃ G ⊆ ful x v F, G.card = 3 ∧ (∀ t ∈ tou x v F, ∀ B ∈ G, InC x v t B) ∧
          ∀ A ∈ G, ∀ B ∈ G, A ≠ B → InC x v A B := by
        intro e he her
        obtain ⟨G, hG, hc, hn⟩ := drop (x := x) (v := v) (F := F) (k := 3) (by omega) e
        have h : ∀ A ∈ F, ∀ B ∈ G, A ≠ B → A ≠ e → InC x v A B := by
          intro A hA B hB hAB hAe
          have hBe : B ≠ e := fun h => hn (h ▸ hB)
          by_contra hcon
          rcases hm A hA B (sub' (hG hB)) hAB hcon with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact tne hj (hG hB) h.symm
          · exact tne hi (hG hB) h.symm
          · rcases her with rfl | rfl
            · exact hAe h
            · exact hBe h'
          · rcases her with rfl | rfl
            · exact hBe h'
            · exact hAe h
        exact ⟨G, hG, hc, fun t ht B hB => h t (sub ht) B hB (tne ht (hG hB)) (tne ht he),
          fun A hA B hB hAB => h A (sub' (hG hA)) B hB hAB fun h => hn (h ▸ hA)⟩
      rcases hrs with h | h
      · exact aux r h (Or.inl rfl)
      · exact aux s h (Or.inr rfl)
    obtain ⟨G, hG, hc3, tg, gg⟩ := key
    obtain ⟨p, g, M⟩ := H.four hi hj hk hl ij ki.symm li.symm kj.symm lj.symm kl hG hc3 tg gg
    refine no_C M hC ?_ ?_ ?_ ?_ ?_ <;> by_contra hcon
    · rcases inT i hi k hk ki.symm hcon with ⟨-, h⟩ | ⟨h, -⟩
      exacts [kj h, ij h]
    · rcases inT i hi l hl li.symm hcon with ⟨-, h⟩ | ⟨h, -⟩
      exacts [lj h, ij h]
    · rcases inT j hj k hk kj.symm hcon with ⟨h, -⟩ | ⟨-, h⟩
      exacts [ij h.symm, ki h]
    · rcases inT j hj l hl lj.symm hcon with ⟨h, -⟩ | ⟨-, h⟩
      exacts [ij h.symm, li h]
    · rcases inT k hk l hl kl hcon with ⟨h, -⟩ | ⟨h, -⟩
      exacts [ki h, kj h]
  · push Not at hrs
    obtain ⟨tg, gg⟩ := good _ subset_rfl fun B hB => ⟨fun h => hrs.1 (h ▸ hB), fun h => hrs.2 (h ▸ hB)⟩
    -- a missing contact inside the touched ones other than `{i, j}` is `{r, s}`
    have two : ∀ A ∈ tou x v F, ∀ B ∈ tou x v F, ∀ A' ∈ tou x v F, ∀ B' ∈ tou x v F, A ≠ B → A' ≠ B' → ¬InC x v A B →
        ¬((A = i ∧ B = j) ∨ (A = j ∧ B = i)) → ¬((A' = i ∧ B' = j) ∨ (A' = j ∧ B' = i)) → ¬((A = A' ∧ B = B') ∨ (A = B' ∧ B = A')) →
        InC x v A' B' := by
      intro A hA B hB A' hA' B' hB' n1 n2 h1 h2 h3 h4
      by_contra h5
      have k1 := hm A (sub hA) B (sub hB) n1 h1
      have k2 := hm A' (sub hA') B' (sub hB') n2 h5
      rcases k1 with k | k | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2 (Or.inl k)
      · exact h2 (Or.inr k)
      · rcases k2 with k | k | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h3 (Or.inl k), h3 (Or.inr k), h4 (Or.inl ⟨rfl, rfl⟩), h4 (Or.inr ⟨rfl, rfl⟩)]
      · rcases k2 with k | k | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h3 (Or.inl k), h3 (Or.inr k), h4 (Or.inr ⟨rfl, rfl⟩), h4 (Or.inl ⟨rfl, rfl⟩)]
    have ik := ki.symm; have il := li.symm; have jk := kj.symm; have jl := lj.symm; have ji := ij.symm; have lk := kl.symm
    -- sharing an end: drop it, pattern A
    have share : ∀ a ∈ tou x v F, ∀ b ∈ tou x v F, ∀ c ∈ tou x v F, a ≠ b → a ≠ c → b ≠ c → InC x v a b → InC x v a c → InC x v b c → False := by
      intro a ha b hb c hc ab ac bc h1 h2 h3
      obtain ⟨p, g, M⟩ := H.three ha hb hc ab ac bc subset_rfl hf tg gg
      exact no_A M h1 h2 h3
    by_cases cik : InC x v i k
    · by_cases cil : InC x v i l
      · by_cases cjk : InC x v j k
        · by_cases cjl : InC x v j l
          · by_cases ckl : InC x v k l
            · -- one missing contact: pattern C
              obtain ⟨G, hG, hc3, -⟩ := drop (x := x) (v := v) (F := F) (k := 3) (by omega) i
              obtain ⟨p, g, M⟩ := H.four hi hj hk hl ij ik il jk jl kl hG hc3 (fun t ht B hB => tg t ht B (hG hB))
                (fun A hA B hB => gg A (hG hA) B (hG hB))
              exact no_C M hC cik cil cjk cjl ckl
            · obtain ⟨p, g, M⟩ := H.four hi hj hk hl ij ik il jk jl kl subset_rfl hf tg gg
              exact no_D M hC cik cil cjk cjl ckl
          · exact share i hi k hk l hl ik il kl cik cil (two j hj l hl k hk l hl jl kl cjl (by tauto) (by tauto) (by tauto))
        · exact share i hi k hk l hl ik il kl cik cil (two j hj k hk k hk l hl jk kl cjk (by tauto) (by tauto) (by tauto))
      · exact share j hj k hk l hl jk jl kl (two i hi l hl j hj k hk il jk cil (by tauto) (by tauto) (by tauto))
          (two i hi l hl j hj l hl il jl cil (by tauto) (by tauto) (by tauto)) (two i hi l hl k hk l hl il kl cil (by tauto) (by tauto) (by tauto))
    · exact share j hj k hk l hl jk jl kl (two i hi k hk j hj k hk ik jk cik (by tauto) (by tauto) (by tauto))
        (two i hi k hk j hj l hl ik jl cik (by tauto) (by tauto) (by tauto)) (two i hi k hk k hk l hl ik kl cik (by tauto) (by tauto) (by tauto))

end Conf

end NineRequired
