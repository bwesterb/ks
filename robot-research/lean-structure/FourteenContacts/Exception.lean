import FourteenContacts.Bound
import FourteenContacts.Product

/-! Section 4: a threefold centre `X` and two twofold ones `Y`, `Z`, no two in a common base. -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V} {X Y Z : V}

/-- **Two right angles between three centres**: the product obstruction for the ends `A`, `C` of a path with middle `D`. -/
theorem no_path (h : Bases x e) (touch : ∀ i j, i ≠ j → ¬Share e i j → ¬Marked x e i j) {A C D : V} (AD : (orthGraph x).Adj A D) (CD : (orthGraph x).Adj C D) (nac : ¬(orthGraph x).Adj A C) (ac : A ≠ C)
    (only : ∀ v, 2 ≤ mu e v → v = A ∨ v = C ∨ v = D) (mA : 2 ≤ mu e A) (mC : 2 ≤ mu e C) (apA : ∀ k, A ∈ StrongLinks.setOf e k → D ∉ StrongLinks.setOf e k) (apC : ∀ k, C ∈ StrongLinks.setOf e k → D ∉ StrongLinks.setOf e k) : False := by
  have slots : ∀ {W : V}, 2 ≤ mu e W → (∀ k, W ∈ StrongLinks.setOf e k → D ∉ StrongLinks.setOf e k) → ∃ (k : Fin 2 → Fin 9) (p q : Fin 2 → V), (∀ i, StrongLinks.setOf e (k i) = {W, p i, q i} ∧ W ≠ p i ∧ W ≠ q i ∧ p i ≠ q i ∧ p i ≠ D ∧ q i ≠ D) ∧ k 1 ≠ k 0 ∧ p 1 ≠ p 0 ∧ q 1 ≠ p 0 := by
    intro W mW ap
    obtain ⟨k0, h0, k1, h1, ne⟩ := one_lt_card.1 (show 1 < (thr e W).card from mW)
    let k : Fin 2 → Fin 9 := ![k0, k1]
    have hk : ∀ i, W ∈ StrongLinks.setOf e (k i) := by intro i; fin_cases i; exacts [mem_thr.1 h0, mem_thr.1 h1]
    have ex : ∀ i, ∃ p q, StrongLinks.setOf e (k i) = {W, p, q} ∧ W ≠ p ∧ W ≠ q ∧ p ≠ q ∧ p ≠ D ∧ q ≠ D := fun i => by
      have c2 : ((StrongLinks.setOf e (k i)).erase W).card = 2 := by rw [card_erase_of_mem (hk i), (h.clique _).card_eq]
      obtain ⟨p, q, pq, e1⟩ := card_eq_two.1 c2
      have hp : p ∈ (StrongLinks.setOf e (k i)).erase W := by rw [e1]; simp
      have hq : q ∈ (StrongLinks.setOf e (k i)).erase W := by rw [e1]; simp
      rw [mem_erase] at hp hq
      exact ⟨p, q, by rw [← e1, insert_erase (hk i)], hp.1.symm, hq.1.symm, pq, fun k' => ap _ (hk i) (k' ▸ hp.2), fun k' => ap _ (hk i) (k' ▸ hq.2)⟩
    choose p q H using ex
    have k10 : k 1 ≠ k 0 := ne.symm
    have mem : ∀ i, p i ∈ StrongLinks.setOf e (k i) ∧ q i ∈ StrongLinks.setOf e (k i) := fun i => by rw [(H i).1]; simp
    refine ⟨k, p, q, H, k10, fun k' => k10 ?_, fun k' => k10 ?_⟩
    · exact two_common h (H 0).2.1 (hk 1) (k' ▸ (mem 1).1) (hk 0) (mem 0).1
    · exact two_common h (H 0).2.1 (hk 1) (k' ▸ (mem 1).2) (hk 0) (mem 0).1
  obtain ⟨k, p, q, H, k10, p10, q10⟩ := slots mA apA
  obtain ⟨l, s, t, K, l10, s10, t10⟩ := slots mC apC
  have ns := fun (u v : V) (uv : u ≠ v) (r : ℝ) => h.rays.2 v u uv.symm r
  have ip := fun {k : Fin 9} {u v : V} (a : u ∈ StrongLinks.setOf e k) (b : v ∈ StrongLinks.setOf e k) (uv : u ≠ v) => (inside h a b uv).2
  have mem : ∀ i, A ∈ StrongLinks.setOf e (k i) ∧ p i ∈ StrongLinks.setOf e (k i) ∧ q i ∈ StrongLinks.setOf e (k i) := fun i => by rw [(H i).1]; simp
  have mem' : ∀ i, C ∈ StrongLinks.setOf e (l i) ∧ s i ∈ StrongLinks.setOf e (l i) ∧ t i ∈ StrongLinks.setOf e (l i) := fun i => by rw [(K i).1]; simp
  refine product_obstruction (x A) (x D) (x C) (fun i => x (p i)) (fun i => x (q i)) (fun i => x (s i)) (fun i => x (t i)) (h.rays.1 _) AD.2 CD.2 (fun k => nac (StrongLinks.adj_of h.rays k)) (ns _ _ ac.symm)
    (fun i => ⟨h.rays.1 _, h.rays.1 _, ip (mem i).1 (mem i).2.1 (H i).2.1, ip (mem i).1 (mem i).2.2 (H i).2.2.1, ip (mem i).2.1 (mem i).2.2 (H i).2.2.2.1⟩)
    (fun i => ⟨h.rays.1 _, h.rays.1 _, ip (mem' i).1 (mem' i).2.1 (K i).2.1, ip (mem' i).1 (mem' i).2.2 (K i).2.2.1, ip (mem' i).2.1 (mem' i).2.2 (K i).2.2.2.1⟩)
    (fun i r => ⟨ns _ _ (H i).2.2.2.2.1 r, ns _ _ (H i).2.2.2.2.2 r⟩) (fun i r => ⟨ns _ _ (K i).2.2.2.2.1 r, ns _ _ (K i).2.2.2.2.2 r⟩) (fun r => ⟨ns _ _ p10 r, ns _ _ q10 r⟩) (fun r => ⟨ns _ _ s10 r, ns _ _ t10 r⟩) fun i j => ?_
  have nc : ∀ v, v ∈ StrongLinks.setOf e (k i) → v ∈ StrongLinks.setOf e (l j) → False := fun v h1 h2 => by
    have kl : k i ≠ l j := fun k' => nac (inside h (mem i).1 (by rw [k']; exact (mem' j).1) ac)
    have m2 : 2 ≤ mu e v := one_lt_card.2 ⟨_, mem_thr.2 h1, _, mem_thr.2 h2, kl⟩
    rcases only v m2 with rfl | rfl | rfl
    · exact nac (inside h h2 (mem' j).1 ac)
    · exact nac (inside h (mem i).1 h1 ac)
    · exact apA _ (mem i).1 h1
  obtain ⟨u, hu, v, hv, a⟩ := contact_of h (touch (k i) (l j) (fun k' => nc A (mem i).1 (by rw [← k']; exact (mem i).1)) fun s => by obtain ⟨v, h1, h2⟩ := share_iff.1 s; exact nc v h1 h2)
  rw [(H i).1] at hu; rw [(K j).1] at hv
  simp only [mem_insert, mem_singleton] at hu hv
  refine ⟨x u, ?_, x v, ?_, a.2⟩
  · rcases hu with rfl | rfl | rfl <;> simp
  · rcases hv with rfl | rfl | rfl <;> simp

/-- **A loose base does not use a twofold ray of the triangle `X, Y, Z`.** -/
theorem unused (h : Bases x e) (touch : ∀ i j, i ≠ j → ¬Share e i j → ¬Marked x e i j) (XY : (orthGraph x).Adj X Y) (XZ : (orthGraph x).Adj X Z) (YZ : (orthGraph x).Adj Y Z) (mX : mu e X = 3) (mY : 2 ≤ mu e Y) (mZ : 2 ≤ mu e Z)
    (ap : ∀ k, X ∈ StrongLinks.setOf e k → Y ∉ StrongLinks.setOf e k) {k : Fin 9} (loose : Loose e k) {p : V} (hp : p ∈ StrongLinks.setOf e k) : ¬(orthGraph x).Adj Y p := by
  intro Yp
  have S := sq h
  have out : ∀ {v}, 2 ≤ mu e v → v ∉ StrongLinks.setOf e k := fun {v} m a => by have := loose v a; omega
  have ex : ∀ i : {i // i ∈ thr e X}, ∃ u ∈ StrongLinks.setOf e k, ∃ w ∈ StrongLinks.setOf e i.1, (orthGraph x).Adj u w ∧ (orthGraph x).Adj X w := fun ⟨i, hi⟩ => by
    have hi := mem_thr.1 hi
    have ns : ∀ v, v ∈ StrongLinks.setOf e k → v ∈ StrongLinks.setOf e i → False := fun v h1 h2 =>
      out (by omega) (one_base (loose v h1) h1 h2 ▸ hi)
    obtain ⟨u, hu, w, hw, a⟩ := contact_of h (touch k i (fun k' => out (v := X) (by omega) (k' ▸ hi)) fun s => by obtain ⟨v, h1, h2⟩ := share_iff.1 s; exact ns v h1 h2)
    refine ⟨u, hu, w, hw, a, inside h hi hw fun k' => ?_⟩
    subst k'
    by_cases up : u = p
    · subst up
      exact out mZ (S X Y Z u XY.ne XZ YZ a.symm Yp ▸ hu)
    · exact out mY (S X p u Y (fun k' => out (v := X) (by omega) (k' ▸ hp)) a.symm (inside h hp hu (Ne.symm up)) XY Yp.symm ▸ hu)
  choose u hu w hw uw Xw using ex
  have inj : Function.Injective u := fun i j k' => by
    have : w i = w j := S X (u i) _ _ (fun k' => out (v := X) (by omega) (k' ▸ hu i)) (Xw i) (uw i) (Xw j) (k' ▸ uw j)
    exact Subtype.ext (two_common h (Xw i).ne (mem_thr.1 i.2) (hw i) (mem_thr.1 j.2) (this ▸ hw j))
  have im : univ.image u = StrongLinks.setOf e k := eq_of_subset_of_card_le (fun v hv => by obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact hu i) (by
    rw [card_image_of_injective _ inj, (h.clique k).card_eq, card_univ, Fintype.card_coe]; exact mX.ge)
  obtain ⟨i, -, rfl⟩ := mem_image.1 (im ▸ hp)
  have : Y = w i := S X (u i) _ _ (fun k' => out (v := X) (by omega) (k' ▸ hu i)) XY Yp.symm (Xw i) (uw i)
  exact ap i.1 (mem_thr.1 i.2) (this ▸ hw i)

/-- **The arrangement at the end of section 4**, with the bases in order: `0, 1` loose, `2, 3` through `Y`, `4, 5` through `Z`, `6, 7, 8` through `X`. -/
structure Normal (x : V → E) (e : Fin 9 → Fin 3 → V) (σ : Equiv.Perm (Fin 9)) (X Y Z : V) : Prop where
  XY : (orthGraph x).Adj X Y
  XZ : (orthGraph x).Adj X Z
  YZ : (orthGraph x).Adj Y Z
  hX : ∀ k, X ∈ StrongLinks.setOf e (σ k) ↔ 6 ≤ k
  hY : ∀ k, Y ∈ StrongLinks.setOf e (σ k) ↔ k = 2 ∨ k = 3
  hZ : ∀ k, Z ∈ StrongLinks.setOf e (σ k) ↔ k = 4 ∨ k = 5
  only : ∀ v k l, k ≠ l → v ∈ StrongLinks.setOf e (σ k) → v ∈ StrongLinks.setOf e (σ l) → v = X ∨ v = Y ∨ v = Z
  hit : ∀ k l, k ≠ l → ¬Share e (σ k) (σ l) → ∃ u ∈ StrongLinks.setOf e (σ k), ∃ v ∈ StrongLinks.setOf e (σ l), (orthGraph x).Adj u v
  noY : ∀ k, k = 0 ∨ k = 1 → ∀ p ∈ StrongLinks.setOf e (σ k), ¬(orthGraph x).Adj Y p
  noZ : ∀ k, k = 0 ∨ k = 1 → ∀ p ∈ StrongLinks.setOf e (σ k), ¬(orthGraph x).Adj Z p
  useX : ∀ k, k = 0 ∨ k = 1 → ∃ p ∈ StrongLinks.setOf e (σ k), (orthGraph x).Adj X p

/-- Renumbering by a type with prescribed numbers. -/
theorem relabel (φ g : Fin 9 → Fin 4) (h : ∀ a, (univ.filter fun k => φ k = a).card = (univ.filter fun k => g k = a).card) : ∃ σ : Equiv.Perm (Fin 9), ∀ k, φ (σ k) = g k := by
  have ex : ∀ a, Nonempty ({k // g k = a} ≃ {k // φ k = a}) := fun a => by
    refine Fintype.card_eq.1 ?_
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  let E := fun a => (ex a).some
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv φ)), fun k => (E (g k) ⟨k, rfl⟩).2⟩

/-- **Section 4, the end**: `E ≥ 16`, or the arrangement and `E ≥ 14`. -/
theorem normal (h : Extreme x e) : 16 ≤ (contacts x e).card ∨ 14 ≤ (contacts x e).card ∧ ∃ σ X Y Z, Normal x e σ X Y Z := by
  rcases count h with h | ⟨c, ci, cc, r0, r1, r2, r3, r4, no2, edges⟩
  · exact .inl h
  by_cases E16 : 16 ≤ (contacts x e).card
  · exact .inl E16
  right
  have hb := h.bases
  have n01 : ∀ v, 2 ≤ mu e v → v = c 4 ∨ v = c 3 ∨ v = c 2 := fun v hv => by
    obtain ⟨i, rfl⟩ := cc v hv
    fin_cases i
    · have : mu e (c 0) = 1 := r0
      change 2 ≤ mu e (c 0) at hv; omega
    · have : mu e (c 1) = 1 := r1
      change 2 ≤ mu e (c 1) at hv; omega
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl
  have five : ∑ v ∈ ({c 4, c 3, c 2} : Finset V), (mu e v).choose 2 = 5 := by
    have ne := fun (i j : Fin 5) (ij : i ≠ j) => (fun (k : c i = c j) => ij (ci k) : c i ≠ c j)
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ne 4 3 (by decide), ne 4 2 (by decide)⟩), sum_insert (by rw [mem_singleton]; exact ne 3 2 (by decide)), sum_singleton, r2, r3, r4]; rfl
  have touch := fun i j (ij : i ≠ j) (s : ¬Share e i j) => all_touch h five ij s
  have apart : ∀ i j : Fin 5, i ≠ j → 2 ≤ mu e (c i) → 2 ≤ mu e (c j) → ∀ k, c i ∈ StrongLinks.setOf e k → c j ∉ StrongLinks.setOf e k := fun i j ij m1 m2 k a b =>
    no2 i j (M_two.2 ⟨⟨inside hb a b fun k => ij (ci k), m1, m2⟩, k, a, b⟩)
  have m2 : 2 ≤ mu e (c 2) := by omega
  have m3 : 2 ≤ mu e (c 3) := by omega
  have m4 : 2 ≤ mu e (c 4) := by omega
  have ne23 : c 2 ≠ c 3 := fun k => absurd (ci k) (by decide)
  have ne24 : c 2 ≠ c 4 := fun k => absurd (ci k) (by decide)
  have ne34 : c 3 ≠ c 4 := fun k => absurd (ci k) (by decide)
  have l23 : M e c x 2 3 ≤ 1 := by have := M_le (e := e) (c := c) (x := x) 2 3; have := no2 2 3; omega
  have l24 : M e c x 2 4 ≤ 1 := by have := M_le (e := e) (c := c) (x := x) 2 4; have := no2 2 4; omega
  have l34 : M e c x 3 4 ≤ 1 := by have := M_le (e := e) (c := c) (x := x) 3 4; have := no2 3 4; omega
  have a23 : (orthGraph x).Adj (c 2) (c 3) := by
    by_contra n
    have z : M e c x 2 3 = 0 := by by_contra k; exact n (M_ne.1 k).1
    exact no_path hb touch (M_ne.1 (show M e c x 2 4 ≠ 0 by omega)).1 (M_ne.1 (show M e c x 3 4 ≠ 0 by omega)).1 n ne23 (fun v hv => by rcases n01 v hv with k | k | k <;> simp [k]) m2 m3 (apart 2 4 (by decide) m2 m4) (apart 3 4 (by decide) m3 m4)
  have a24 : (orthGraph x).Adj (c 2) (c 4) := by
    by_contra n
    have z : M e c x 2 4 = 0 := by by_contra k; exact n (M_ne.1 k).1
    exact no_path hb touch a23 (M_ne.1 (show M e c x 3 4 ≠ 0 by omega)).1.symm n ne24 (fun v hv => by rcases n01 v hv with k | k | k <;> simp [k]) m2 m4 (apart 2 3 (by decide) m2 m3) (apart 4 3 (by decide) m4 m3)
  have a34 : (orthGraph x).Adj (c 3) (c 4) := by
    by_contra n
    exact no_path hb touch a23.symm a24.symm n ne34 (fun v hv => by rcases n01 v hv with k | k | k <;> simp [k]) m3 m4 (apart 3 2 (by decide) m3 m2) (apart 4 2 (by decide) m4 m2)
  have q23 : M e c x 2 3 = 1 := by have := M_ne.2 ⟨a23, m2, m3⟩; omega
  have q24 : M e c x 2 4 = 1 := by have := M_ne.2 ⟨a24, m2, m4⟩; omega
  have q34 : M e c x 3 4 = 1 := by have := M_ne.2 ⟨a34, m3, m4⟩; omega
  -- the order of the bases
  let φ : Fin 9 → Fin 4 := fun k => if c 4 ∈ StrongLinks.setOf e k then 3 else if c 3 ∈ StrongLinks.setOf e k then 1 else if c 2 ∈ StrongLinks.setOf e k then 2 else 0
  let g : Fin 9 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3, 3]
  have f3 : ∀ k, φ k = 3 ↔ c 4 ∈ StrongLinks.setOf e k := fun k => by simp only [φ]; split_ifs <;> simp_all
  have f1 : ∀ k, φ k = 1 ↔ c 3 ∈ StrongLinks.setOf e k := fun k => by
    have := apart 4 3 (by decide) m4 m3 k
    simp only [φ]; split_ifs <;> simp_all
  have f2 : ∀ k, φ k = 2 ↔ c 2 ∈ StrongLinks.setOf e k := fun k => by
    have := apart 4 2 (by decide) m4 m2 k; have := apart 3 2 (by decide) m3 m2 k
    simp only [φ]; split_ifs <;> simp_all
  have k3 : (univ.filter fun k => φ k = 3).card = 3 := by simp only [f3]; exact r4
  have k1 : (univ.filter fun k => φ k = 1).card = 2 := by simp only [f1]; exact r3
  have k2 : (univ.filter fun k => φ k = 2).card = 2 := by simp only [f2]; exact r2
  have k0 : (univ.filter fun k => φ k = 0).card = 2 := by
    have := card_eq_sum_card_fiberwise (f := φ) (s := (univ : Finset (Fin 9))) (t := univ) fun _ _ => mem_univ _
    rw [Fin.sum_univ_four, k1, k2, k3, card_univ, Fintype.card_fin] at this; omega
  obtain ⟨σ, hσ⟩ := relabel φ g (by intro a; fin_cases a; exacts [k0.trans (by decide), k1.trans (by decide), k2.trans (by decide), k3.trans (by decide)])
  have loose : ∀ k, Loose e (σ k) ↔ k = 0 ∨ k = 1 := fun k => by
    have e0 : Loose e (σ k) ↔ φ (σ k) = 0 := by
      constructor
      · intro l
        have o : ∀ {v}, 2 ≤ mu e v → v ∉ StrongLinks.setOf e (σ k) := fun {v} m a => by have := l v a; omega
        simp [φ, o m2, o m3, o m4]
      · intro z v hv; by_contra k1
        have := mu_pos hv
        rcases n01 v (by omega) with rfl | rfl | rfl
        · rw [(f3 _).2 hv] at z; exact absurd z (by decide)
        · rw [(f1 _).2 hv] at z; exact absurd z (by decide)
        · rw [(f2 _).2 hv] at z; exact absurd z (by decide)
    rw [e0, hσ]; exact (by decide : ∀ k : Fin 9, (![0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 9 → Fin 4) k = 0 ↔ k = 0 ∨ k = 1) k
  have noY := fun k (hk : k = 0 ∨ k = 1) p hp => unused hb touch a34.symm a24.symm a23.symm r4 m3 m2 (apart 4 3 (by decide) m4 m3) ((loose k).2 hk) (p := p) hp
  have noZ := fun k (hk : k = 0 ∨ k = 1) p hp => unused hb touch a24.symm a34.symm a23 r4 m2 m3 (apart 4 2 (by decide) m4 m2) ((loose k).2 hk) (p := p) hp
  have us : ∀ k, k = 0 ∨ k = 1 → used e c x (σ k) = if Uses e c x 4 (σ k) then 2 else 0 := fun k hk => by
    unfold used; rw [Fin.sum_univ_five, r4]
    have u0 : ¬Uses e c x 0 (σ k) := fun u => by have := u.2.1; omega
    have u1 : ¬Uses e c x 1 (σ k) := fun u => by have := u.2.1; omega
    have u2 : ¬Uses e c x 2 (σ k) := fun u => by obtain ⟨-, -, p, p1, -, p3⟩ := u; exact noZ k hk p p1 p3
    have u3 : ¬Uses e c x 3 (σ k) := fun u => by obtain ⟨-, -, p, p1, -, p3⟩ := u; exact noY k hk p p1 p3
    simp [u0, u1, u2, u3]
  have sumL : ∑ k ∈ univ.filter (fun k => Loose e k), used e c x k = used e c x (σ 0) + used e c x (σ 1) := by
    have : univ.filter (fun k => Loose e k) = ({0, 1} : Finset (Fin 9)).map σ.toEmbedding := by
      ext k; obtain ⟨j, rfl⟩ := σ.surjective k
      simp only [mem_filter, mem_univ, true_and, loose, mem_map_equiv, Equiv.symm_apply_apply, mem_insert, mem_singleton]
    rw [this, sum_map, sum_pair (by decide)]; rfl
  have b := second_bound h ci cc
  have cs : su (fun p => cost (rr e c) (mm e c x) p.1 p.2) pl = 13 := by
    have v0 : rr e c 0 = 1 := by simpa [rr] using r0
    have v1 : rr e c 1 = 1 := by simpa [rr] using r1
    have v2 : rr e c 2 = 2 := by simpa [rr] using r2
    have v3 : rr e c 3 = 2 := by simpa [rr] using r3
    have v4 : rr e c 4 = 3 := by simpa [rr] using r4
    have w23 : mm e c x 2 3 = 1 := by simpa [mm] using q23
    have w24 : mm e c x 2 4 = 1 := by simpa [mm] using q24
    have w34 : mm e c x 3 4 = 1 := by simpa [mm] using q34
    have z0 : ∀ j : Fin 5, mm e c x 0 j = 0 := fun j => by
      rw [show (0 : ℕ) = ((0 : Fin 5) : ℕ) from rfl, mm_val]; by_contra k; have := (M_ne.1 k).2.1; omega
    have z1 : ∀ j : Fin 5, mm e c x 1 j = 0 := fun j => by
      rw [show (1 : ℕ) = ((1 : Fin 5) : ℕ) from rfl, mm_val]; by_contra k; have := (M_ne.1 k).2.1; omega
    have y1 := z0 1; have y2 := z0 2; have y3 := z0 3; have y4 := z0 4; have t2 := z1 2; have t3 := z1 3; have t4 := z1 4
    simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl] at y1 y2 y3 y4 t2 t3 t4
    simp [su, pl, cost, v0, v1, v2, v3, v4, w23, w24, w34, y1, y2, y3, y4, t2, t3, t4]
  rw [cs, sumL, us 0 (.inl rfl), us 1 (.inr rfl)] at b
  have b0 : Uses e c x 4 (σ 0) := by by_contra n; rw [ite_eq_right n] at b; split_ifs at b <;> omega
  have b1 : Uses e c x 4 (σ 1) := by by_contra n; rw [ite_eq_right n] at b; split_ifs at b <;> omega
  refine ⟨by split_ifs at b <;> omega, σ, c 4, c 3, c 2, ?_⟩
  refine ⟨a34.symm, a24.symm, a23.symm, fun k => ?_, fun k => ?_, fun k => ?_, fun v k l kl h1 h2 => ?_, fun k l kl s => ?_, noY, noZ, fun k hk => ?_⟩
  · rw [← f3, hσ]; exact (by decide : ∀ k : Fin 9, (![0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 9 → Fin 4) k = 3 ↔ 6 ≤ k) k
  · rw [← f1, hσ]; exact (by decide : ∀ k : Fin 9, (![0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 9 → Fin 4) k = 1 ↔ k = 2 ∨ k = 3) k
  · rw [← f2, hσ]; exact (by decide : ∀ k : Fin 9, (![0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 9 → Fin 4) k = 2 ↔ k = 4 ∨ k = 5) k
  · exact n01 v (one_lt_card.2 ⟨_, mem_thr.2 h1, _, mem_thr.2 h2, fun k => kl (σ.injective k)⟩)
  · exact contact_of hb (touch _ _ (fun k => kl (σ.injective k)) s)
  · rcases hk with rfl | rfl
    · obtain ⟨-, -, p, p1, -, p3⟩ := b0; exact ⟨p, p1, p3⟩
    · obtain ⟨-, -, p, p1, -, p3⟩ := b1; exact ⟨p, p1, p3⟩

end FourteenContacts
