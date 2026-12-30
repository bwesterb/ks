import AtMost37.Statement
import EndPrices.Price

/-!
# Right angles between pieces

Everything on the 29 places.  `n a b = 1` for an extra pair, else 0; `d v S`: extra neighbours of `v` in `S`;
`D S T`: extra pairs between `S` and `T`.
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Places -/

instance : DecidableRel Same := fun a b => by cases a <;> cases b <;> unfold Same <;> infer_instance

theorem same_symm {a b : P} (h : Same a b) : Same b a := by
  revert a b; decide +kernel

theorem same_ne {a b : P} (h : Same a b) : a ≠ b := by
  revert a b; decide +kernel

theorem same_third {a b : P} (h : Same a b) : ∃ z, Same a z ∧ Same b z := by
  revert a b; decide +kernel

def isC : P → Bool | .c _ => true | _ => false
def isW : P → Bool | .w _ _ _ => true | _ => false

/-- The half `h` of the wings of bow-tie `i`. -/
def Hf (i : Fin 4) (h : Fin 2) : Finset P := {.w i h 0, .w i h 1}
/-- The wings of bow-tie `i`. -/
def Wi (i : Fin 4) : Finset P := {.w i 0 0, .w i 0 1, .w i 1 0, .w i 1 1}
/-- The loose base `j`. -/
def Lo (j : Fin 3) : Finset P := {.l j 0, .l j 1, .l j 2}

def toSum : P ≃ Fin 4 ⊕ (Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 3 × Fin 3) where
  toFun | .c i => .inl i | .w i h a => .inr (.inl (i, h, a)) | .l j a => .inr (.inr (j, a))
  invFun | .inl i => .c i | .inr (.inl (i, h, a)) => .w i h a | .inr (.inr (j, a)) => .l j a
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with i | ⟨i, h, a⟩ | ⟨j, a⟩ <;> rfl

theorem sum_Wi {M : Type*} [AddCommMonoid M] (f : P → M) (i : Fin 4) :
    ∑ v ∈ Wi i, f v = f (.w i 0 0) + (f (.w i 0 1) + (f (.w i 1 0) + f (.w i 1 1))) := by
  unfold Wi
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

theorem sum_Hf {M : Type*} [AddCommMonoid M] (f : P → M) (i : Fin 4) (h : Fin 2) :
    ∑ v ∈ Hf i h, f v = f (.w i h 0) + f (.w i h 1) := by
  unfold Hf
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]

theorem sum_Lo {M : Type*} [AddCommMonoid M] (f : P → M) (j : Fin 3) :
    ∑ v ∈ Lo j, f v = f (.l j 0) + (f (.l j 1) + f (.l j 2)) := by
  unfold Lo
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

theorem sum_P {M : Type*} [AddCommMonoid M] (f : P → M) :
    ∑ v, f v = ∑ i, f (.c i) + (∑ i, ∑ v ∈ Wi i, f v + ∑ j, ∑ v ∈ Lo j, f v) := by
  rw [← Equiv.sum_comp toSum.symm f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_Wi, sum_Lo]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_two, add_assoc]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_three, add_assoc]
    rfl

/-! ### Extra pairs -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (e : P ≃ V)

def R (a b : P) : Prop := Partner G (e a) (e b)

noncomputable def n (a b : P) : ℕ := if R G e a b then 1 else 0
noncomputable def d (v : P) (S : Finset P) : ℕ := ∑ u ∈ S, n G e v u
noncomputable def D (S T : Finset P) : ℕ := ∑ v ∈ S, d G e v T

/-- Extra neighbours. -/
noncomputable def m (v : P) : ℕ := ∑ u, n G e v u
/-- Extra neighbours among the centres. -/
noncomputable def q (v : P) : ℕ := ∑ i, n G e v (.c i)
noncomputable def k (v : P) : ℕ := (if isW v then 1 else 0) + m G e v + q G e v

variable {G e}

theorem R.symm {a b : P} (h : R G e a b) : R G e b a := partner_symm h

theorem n_symm (a b : P) : n G e a b = n G e b a := by
  unfold n
  exact if_congr ⟨R.symm, R.symm⟩ rfl rfl

theorem n_le (a b : P) : n G e a b ≤ 1 := by unfold n; split_ifs <;> simp

theorem n_pos {a b : P} : 0 < n G e a b ↔ R G e a b := by unfold n; split_ifs with h <;> simp [h]

theorem n_one {a b : P} (h : R G e a b) : n G e a b = 1 := if_pos h
theorem n_zero {a b : P} (h : ¬R G e a b) : n G e a b = 0 := if_neg h

theorem D_symm (S T : Finset P) : D G e S T = D G e T S := by
  unfold D d
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => n_symm _ _

theorem n_le_d {v u : P} {S : Finset P} (h : u ∈ S) : n G e v u ≤ d G e v S :=
  Finset.single_le_sum (f := fun u => n G e v u) (fun _ _ => Nat.zero_le _) h

theorem d_pos {v : P} {S : Finset P} (h : 0 < d G e v S) : ∃ u ∈ S, R G e v u := by
  obtain ⟨u, hu, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨u, hu, n_pos.1 (Nat.pos_of_ne_zero h)⟩

theorem D_pos {S T : Finset P} (h : 0 < D G e S T) : ∃ v ∈ S, ∃ u ∈ T, R G e v u := by
  obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨v, hv, d_pos (Nat.pos_of_ne_zero h)⟩

theorem d_le_one {v : P} {S : Finset P} (h : ∀ a ∈ S, ∀ b ∈ S, R G e v a → R G e v b → a = b) :
    d G e v S ≤ 1 := by
  have : d G e v S = (S.filter fun u => R G e v u).card := by
    unfold d n; rw [Finset.card_filter]
  rw [this, Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact h a ha.1 b hb.1 ha.2 hb.2

theorem D_eq_card (S T : Finset P) : D G e S T = ((S ×ˢ T).filter fun p => R G e p.1 p.2).card := by
  unfold D d n; rw [Finset.card_filter, Finset.sum_product]

theorem D_le_one {S T : Finset P}
    (h : ∀ a ∈ S, ∀ b ∈ T, ∀ a' ∈ S, ∀ b' ∈ T, R G e a b → R G e a' b' → a = a' ∧ b = b') :
    D G e S T ≤ 1 := by
  rw [D_eq_card, Finset.card_le_one]
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq
  simp only [Finset.mem_filter, Finset.mem_product] at hp hq
  obtain ⟨rfl, rfl⟩ := h a hp.1.1 b hp.1.2 a' hq.1.1 b' hq.1.2 hp.2 hq.2
  rfl

theorem m_split (v : P) :
    m G e v = q G e v + (∑ i, d G e v (Wi i) + ∑ j, d G e v (Lo j)) := sum_P _

theorem mm_eq (v : P) : mm G (e v) = m G e v := by
  unfold mm partners m n
  rw [Finset.card_filter]
  exact (Equiv.sum_comp e fun u => if Partner G (e v) u then 1 else 0).symm

/-! ### From `Layout` -/

variable (h : Layout G e)
include h

theorem R_iff {a b : P} : R G e a b ↔ G.Adj (e a) (e b) ∧ ¬Same a b := by
  constructor
  · intro hr
    refine ⟨hr.1, fun hs => hr.2 ?_⟩
    obtain ⟨z, h1, h2⟩ := same_third hs
    exact ⟨e z, h.same _ _ h1, h.same _ _ h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨z, h3, h4⟩ => h2 ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact h.only a b z h1 h3 h4

theorem R.not_same {a b : P} (hr : R G e a b) : ¬Same a b := ((R_iff h).1 hr).2

omit [Fintype V] h in
theorem R.adj {a b : P} (hr : R G e a b) : G.Adj (e a) (e b) := hr.1

omit [Fintype V] h in
theorem R.ne {a b : P} (hr : R G e a b) : a ≠ b := fun h => hr.1.ne (h ▸ rfl)

/-- No ring of four, on places. -/
theorem sq {a b c d : P} (ab : a ≠ b) (cd : c ≠ d) (h1 : G.Adj (e a) (e c)) (h2 : G.Adj (e a) (e d))
    (h3 : G.Adj (e b) (e c)) (h4 : G.Adj (e b) (e d)) : False :=
  h.square _ _ _ _ (e.injective.ne ab) (e.injective.ne cd) h1 h2 h3 h4

/-- **At most one extra pair between two bases.** -/
theorem edge_unique {a b a' b' : P} (r : R G e a b) (r' : R G e a' b') (ha : a = a' ∨ Same a a')
    (hb : b = b' ∨ Same b b') : a = a' ∧ b = b' := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact ⟨rfl, rfl⟩
  · exact absurd (h.only _ _ _ r.adj r'.adj (h.same _ _ hb)) (r.not_same h)
  · exact absurd (h.only _ _ _ r.symm.adj r'.symm.adj (h.same _ _ ha)) (r.symm.not_same h)
  · exfalso
    refine sq h (a := a) (b := b') (c := b) (d := a') ?_ ?_ r.adj (h.same _ _ ha) (h.same _ _ (same_symm hb))
      r'.symm.adj
    · rintro rfl; exact r'.not_same h (same_symm ha)
    · rintro rfl; exact r.not_same h ha

omit h in
theorem mem_Wi {i : Fin 4} {v : P} : v ∈ Wi i ↔ ∃ g a, v = .w i g a := by
  revert v i; decide +kernel
omit h in
theorem mem_Hf {i : Fin 4} {g : Fin 2} {v : P} : v ∈ Hf i g ↔ ∃ a, v = .w i g a := by
  revert v i g; decide +kernel
omit h in
theorem mem_Lo {j : Fin 3} {v : P} : v ∈ Lo j ↔ ∃ a, v = .l j a := by
  revert v j; decide +kernel

omit h in
theorem half_same {i : Fin 4} {g : Fin 2} {a b : P} (ha : a ∈ insert (.c i) (Hf i g)) (hb : b ∈ insert (.c i) (Hf i g)) :
    a = b ∨ Same a b := by
  revert i g a b; decide +kernel
omit h in
theorem lo_same {j : Fin 3} {a b : P} (ha : a ∈ Lo j) (hb : b ∈ Lo j) : a = b ∨ Same a b := by
  revert j a b; decide +kernel

/-- **A ray is at a right angle to at most one ray of a bow-tie outside its bases.** -/
theorem ray_unique {i : Fin 4} {v a b : P} (ha : a ∈ insert (.c i) (Wi i)) (hb : b ∈ insert (.c i) (Wi i))
    (ra : R G e v a) (rb : R G e v b) : a = b := by
  have key : ∀ i : Fin 4, ∀ a ∈ insert (.c i) (Wi i), ∀ b ∈ insert (.c i) (Wi i), (a = b ∨ Same a b) ∨
      (Same (.c i) a ∧ Same (.c i) b) := by decide +kernel
  rcases key i a ha b hb with hs | ⟨h1, h2⟩
  · exact (edge_unique h ra rb (Or.inl rfl) hs).2
  · by_contra hab
    exact sq h (a := v) (b := .c i) (fun hv => ra.not_same h (hv ▸ h1)) hab ra.adj rb.adj (h.same _ _ h1)
      (h.same _ _ h2)

theorem d_tie (v : P) (i : Fin 4) : n G e v (.c i) + d G e v (Wi i) ≤ 1 := by
  have h1 : d G e v (insert (P.c i) (Wi i)) ≤ 1 := by
    refine d_le_one ?_
    intro a ha b hb ra rb
    exact ray_unique h ha hb ra rb
  rwa [d, Finset.sum_insert (by simp [Wi])] at h1

theorem d_lo (v : P) (j : Fin 3) : d G e v (Lo j) ≤ 1 :=
  d_le_one fun _ ha _ hb ra rb => (edge_unique h ra rb (Or.inl rfl) (lo_same ha hb)).2

theorem D_lo_lo (i j : Fin 3) : D G e (Lo i) (Lo j) ≤ 1 :=
  D_le_one fun _ ha _ hb _ ha' _ hb' r r' => edge_unique h r r' (lo_same ha ha') (lo_same hb hb')

omit h in
theorem D_insert {a : P} {S T : Finset P} (ha : a ∉ S) : D G e (insert a S) T = d G e a T + D G e S T :=
  Finset.sum_insert ha
omit h in
theorem d_insert {v a : P} {S : Finset P} (ha : a ∉ S) : d G e v (insert a S) = n G e v a + d G e v S :=
  Finset.sum_insert ha
omit h in
theorem D_Wi (i : Fin 4) (T : Finset P) : D G e (Wi i) T = D G e (Hf i 0) T + D G e (Hf i 1) T := by
  unfold D; rw [sum_Wi, sum_Hf, sum_Hf]; ring
omit h in
theorem d_Wi (v : P) (i : Fin 4) : d G e v (Wi i) = d G e v (Hf i 0) + d G e v (Hf i 1) := by
  unfold d; rw [sum_Wi, sum_Hf, sum_Hf]; ring

theorem D_half_lo (i : Fin 4) (g : Fin 2) (j : Fin 3) : d G e (.c i) (Lo j) + D G e (Hf i g) (Lo j) ≤ 1 := by
  rw [← D_insert (by simp [Hf])]
  exact D_le_one fun _ ha _ hb _ ha' _ hb' r r' => edge_unique h r r' (half_same ha ha') (lo_same hb hb')

/-- **A bow-tie and a loose base**: two right angles at most, and one if it is at the centre. -/
theorem D_tie_lo (i : Fin 4) (j : Fin 3) : D G e (Wi i) (Lo j) + 2 * d G e (.c i) (Lo j) ≤ 2 := by
  have h0 := D_half_lo h i 0 j
  have h1 := D_half_lo h i 1 j
  rw [D_Wi]; omega

theorem half_half (i k : Fin 4) (g f : Fin 2) :
    n G e (.c i) (.c k) + d G e (.c i) (Hf k f) + (d G e (.c k) (Hf i g) + D G e (Hf i g) (Hf k f)) ≤ 1 := by
  have := D_le_one (G := G) (e := e) (S := insert (.c i) (Hf i g)) (T := insert (.c k) (Hf k f))
    fun _ ha _ hb _ ha' _ hb' r r' => edge_unique h r r' (half_same ha ha') (half_same hb hb')
  rw [D_insert (by simp [Hf]), d_insert (by simp [Hf]), D_symm, D_insert (by simp [Hf]),
    D_symm (Hf k f)] at this
  exact this

/-- **Two bow-ties**: at most three right angles, one if the centres are at a right angle, and at most one
between a centre and a wing. -/
theorem tie_tie {i k : Fin 4} (hik : i ≠ k) :
    3 * n G e (.c i) (.c k) + d G e (.c i) (Wi k) + d G e (.c k) (Wi i) + D G e (Wi i) (Wi k) ≤ 3 ∧
    d G e (.c i) (Wi k) + d G e (.c k) (Wi i) ≤ 1 := by
  have a00 := half_half h i k 0 0
  have a01 := half_half h i k 0 1
  have a10 := half_half h i k 1 0
  have a11 := half_half h i k 1 1
  have b1 := d_tie h (.c i) k
  have b2 := d_tie h (.c k) i
  have e1 : D G e (Wi i) (Wi k) = D G e (Hf i 0) (Hf k 0) + D G e (Hf i 0) (Hf k 1) +
      (D G e (Hf i 1) (Hf k 0) + D G e (Hf i 1) (Hf k 1)) := by
    rw [D_Wi, D_symm (Hf i 0) (Wi k), D_symm (Hf i 1) (Wi k), D_Wi, D_Wi]
    simp only [D_symm (Hf k _)]
  have tot : n G e (.c i) (.c k) + d G e (.c i) (Wi k) + (d G e (.c k) (Wi i) + D G e (Wi i) (Wi k)) ≤ 3 := by
    have e2 : n G e (.c i) (.c k) + d G e (.c i) (Wi k) + (d G e (.c k) (Wi i) + D G e (Wi i) (Wi k)) =
        D G e (insert (.c i) (Wi i)) (insert (.c k) (Wi k)) := by
      rw [D_insert (by simp [Wi]), d_insert (by simp [Wi]), D_symm (Wi i) (insert _ _), D_insert (by simp [Wi]),
        D_symm (Wi k)]
    rw [e2, D_eq_card]
    refine le_trans (Finset.card_le_card fun p hp => ?_) (h.ties i k hik)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, mem_Wi] at hp
    have key : ∀ i v, (v = .c i ∨ ∃ g a, v = .w i g a) → inTie i v := by
      rintro i v (rfl | ⟨g, a, rfl⟩) <;> rfl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, key _ _ hp.1.1, key _ _ hp.1.2, hp.2.adj⟩
  rw [d_Wi] at b1 b2 tot ⊢
  rw [d_Wi (.c k)] at tot ⊢
  omega

/-! ### Inside a bow-tie or a base there are no extra pairs -/

theorem n_same {a b : P} (hs : Same a b) : n G e a b = 0 := n_zero fun r => r.not_same h hs

theorem own_tie {v : P} {i : Fin 4} (hv : v ∈ insert (.c i) (Wi i)) : n G e v (.c i) = 0 ∧ d G e v (Wi i) = 0 := by
  have h0 : ∀ u ∈ insert (P.c i) (Wi i), ¬R G e v u := by
    intro u hu r
    have key : ∀ i : Fin 4, ∀ a ∈ insert (.c i) (Wi i), ∀ b ∈ insert (.c i) (Wi i), a = b ∨ Same a b ∨
        ∃ z ∈ Wi i, Same a z ∧ Same a (.c i) ∧ Same b (.c i) ∧ z ≠ b := by decide +kernel
    rcases key i v hv u hu with rfl | hs | ⟨z, hz, h1, h2, h3, h4⟩
    · exact r.ne rfl
    · exact r.not_same h hs
    · exact r.not_same h (h.only _ _ _ r.adj (h.same _ _ h2) (h.same _ _ h3))
  exact ⟨n_zero (h0 _ (by simp)), Finset.sum_eq_zero fun u hu => n_zero (h0 u (Finset.mem_insert_of_mem hu))⟩

theorem own_lo {v : P} {j : Fin 3} (hv : v ∈ Lo j) : d G e v (Lo j) = 0 :=
  Finset.sum_eq_zero fun u hu => n_zero fun r => by
    rcases lo_same hv hu with rfl | hs
    · exact r.ne rfl
    · exact r.not_same h hs

/-! ### `k` -/

theorem mem_mates {v u : P} : e u ∈ mates G (e v) ↔ Same v u := by
  unfold mates
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hs
    exact h2 ((R_iff h).2 ⟨h1, hs⟩)
  · intro hs
    exact ⟨h.same _ _ hs, fun r => R.not_same h (a := v) (b := u) r hs⟩

/-- The shared rays are the centres. -/
theorem shared_iff (v : P) : IsShared G (e v) ↔ isC v = true := by
  unfold IsShared SharedWinner.Shared
  constructor
  · intro h2
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.1 h2
    rw [mem_basesAt] at hs ht
    by_contra hv
    have key : ∀ v, isC v ≠ true → (Finset.univ.filter fun u => Same v u).card = 2 := by decide +kernel
    have all : ∀ s, s ∈ bases G → e v ∈ s → s = insert (e v) ((Finset.univ.filter fun u => Same v u).image e) := by
      intro s hs hvs
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨u, rfl⟩ := e.surjective x
        by_cases huv : e u = e v
        · rw [huv]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
          have a1 := adj_of hs hvs hx (Ne.symm huv)
          by_contra hns
          exact partner_iff.1 ((R_iff h).2 ⟨a1, hns⟩) |>.2 ⟨s, hs, hvs, hx⟩
      · rw [(mem_bases.1 hs).card_eq]
        refine (Finset.card_insert_le _ _).trans ?_
        rw [Finset.card_image_of_injective _ e.injective, key v hv]
    exact hst ((all s hs.1 hs.2).trans (all t ht.1 ht.2).symm)
  · intro hv
    have key : ∀ v, isC v = true → ∃ a b a' b', Same v a ∧ Same v b ∧ Same a b ∧ Same v a' ∧ Same v b' ∧ Same a' b' ∧
        a ≠ a' ∧ a ≠ b' := by
      intro v hv
      cases v with
      | c i => exact ⟨.w i 0 0, .w i 0 1, .w i 1 0, .w i 1 1, by simp [Same]⟩
      | w _ _ _ => simp [isC] at hv
      | l _ _ => simp [isC] at hv
    obtain ⟨a, b, a', b', h1, h2, h3, h4, h5, h6, h7, h8⟩ := key v hv
    refine Finset.one_lt_card.2 ⟨{e v, e a, e b}, mem_basesAt.2 ⟨base_of (h.same _ _ h1) (h.same _ _ h2) (h.same _ _ h3),
      by simp⟩, {e v, e a', e b'}, mem_basesAt.2 ⟨base_of (h.same _ _ h4) (h.same _ _ h5) (h.same _ _ h6), by simp⟩, ?_⟩
    intro hst
    have : e a ∈ ({e v, e a', e b'} : Finset V) := by rw [← hst]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff] at this
    rcases this with x | x | x
    · exact same_ne h1 x.symm
    · exact h7 x
    · exact h8 x

omit h in
theorem sum_isC (f : P → ℕ) : (∑ u, if isC u = true then f u else 0) = ∑ i, f (.c i) := by
  rw [sum_P]
  simp [sum_Wi, sum_Lo, isC]

theorem qq_eq (v : P) : qq G (e v) = q G e v := by
  unfold qq partners q
  rw [← sum_isC, Finset.filter_filter, Finset.card_filter, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [shared_iff h]
  unfold n R
  by_cases h1 : isC u = true <;> simp [h1]

theorem zz_eq (v : P) : zz G (e v) = if isW v then 1 else 0 := by
  have e1 : zz G (e v) = (Finset.univ.filter fun u => Same v u ∧ isC u = true).card := by
    unfold zz
    rw [Finset.card_filter, Finset.card_filter]
    have : ∑ i ∈ mates G (e v), (if IsShared G i then 1 else 0) =
        ∑ i, if i ∈ mates G (e v) then (if IsShared G i then 1 else 0) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [this, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [mem_mates h, shared_iff h]
    by_cases h1 : Same v u <;> simp [h1]
  rw [e1]
  have key : ∀ v, (Finset.univ.filter fun u => Same v u ∧ isC u = true).card = if isW v then 1 else 0 := by
    decide +kernel
  convert key v

theorem kk_eq (v : P) : kk G (e v) = k G e v := by
  unfold kk k; rw [zz_eq h, mm_eq, qq_eq h]

theorem R.k_le {a b : P} (r : R G e a b) : k G e a + k G e b ≤ 7 := by
  rw [← kk_eq h, ← kk_eq h]; exact h.pair _ _ r

end

end AtMost37
