import TwelveThroughThirty.Family

/-!
# The path of three centres (056k)

* `PathNames`: the names `a, b, d` of the centres, `B = {a, b, c}`, `D = {b, d, e}`;
* `extra_ge`: `E + M ≥ 39`; `extra_le`: (1); `missed_five`: `g + g' ≤ 5`;
* `form`: with `g ≤ g'` the frame `a, b, c` gives a form of the search.
-/

open scoped InnerProductSpace
open Classical TriangleRules

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11 ContactBound)
open ThreeLoose (numExtra)
open TwoThreefold (Place placeOf logOf placed_of sides triples Unpaired)
open TwoThreefold.Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- The third ray of a base through two centres is private, unless the three centres form a base. -/
theorem third_ray {a b : V} (h : Joined x a b) (ab : a ≠ b) : ∃ c, ({a, b, c} : Finset V) ∈ bases 𝔾 ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨t, ht, ha, hb⟩ := h
  obtain ⟨p, q, ap, aq, pq, rfl⟩ := tri_mem (mem_bases.1 ht) ha
  have hj : b = p ∨ b = q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    exact hb.resolve_left ab.symm
  rcases hj with rfl | rfl
  · exact ⟨q, ht, aq.ne', pq.ne'⟩
  · exact ⟨p, by rwa [Finset.pair_comm b p], ap.ne', pq.ne⟩

/-- **The names of 056k.** -/
structure PathNames (x : V → E) (a b d c e : V) : Prop where
  C : Centres x a b d
  B : ({a, b, c} : Finset V) ∈ bases (orthGraph x)
  D : ({b, d, e} : Finset V) ∈ bases (orthGraph x)
  ad : ¬Joined x a d
  c_private : ¬IsShared (orthGraph x) c
  e_private : ¬IsShared (orthGraph x) e

namespace PathNames
variable {a b d c e : V}

theorem exists_names (C : Centres x a b d) (h1 : Joined x a b) (h2 : Joined x b d) (h3 : ¬Joined x a d) : ∃ c e, PathNames x a b d c e := by
  obtain ⟨c, hB, ca, cb⟩ := third_ray h1 C.ab
  obtain ⟨e, hD, eb, ed⟩ := third_ray h2 C.bd
  refine ⟨c, e, C, hB, hD, h3, fun h => ?_, fun h => ?_⟩
  · rcases (C.shared c).1 h with rfl | rfl | rfl
    exacts [ca rfl, cb rfl, h3 ⟨_, hB, by simp, by simp⟩]
  · rcases (C.shared e).1 h with rfl | rfl | rfl
    exacts [h3 ⟨_, hD, by simp, by simp⟩, eb rfl, ed rfl]

variable (N : PathNames x a b d c e)
include N

theorem symm : PathNames x d b a e c :=
  ⟨⟨N.C.covered, N.C.rays, N.C.bd.symm, N.C.ad.symm, N.C.ab.symm, fun u => by rw [N.C.shared]; tauto⟩, by
    have := N.D; rwa [Finset.insert_comm] at this, by have := N.B; rwa [Finset.insert_comm] at this, fun h => N.ad h.symm, N.e_private, N.c_private⟩

theorem ca : c ≠ a := fun h => N.c_private (h ▸ N.C.sa)
theorem cb : c ≠ b := fun h => N.c_private (h ▸ N.C.sb)
theorem cd : c ≠ d := fun h => N.c_private (h ▸ N.C.sd)
theorem ea : e ≠ a := fun h => N.e_private (h ▸ N.C.sa)
theorem eb : e ≠ b := fun h => N.e_private (h ▸ N.C.sb)
theorem ed : e ≠ d := fun h => N.e_private (h ▸ N.C.sd)

theorem jab : Joined x a b := ⟨_, N.B, by simp, by simp⟩
theorem jac : Joined x a c := ⟨_, N.B, by simp, by simp⟩
theorem jbc : Joined x b c := ⟨_, N.B, by simp, by simp⟩
theorem jbd : Joined x b d := ⟨_, N.D, by simp, by simp⟩
theorem jbe : Joined x b e := ⟨_, N.D, by simp, by simp⟩
theorem jde : Joined x d e := ⟨_, N.D, by simp, by simp⟩

theorem nad : ¬(𝔾).Adj a d := fun h =>
  N.ad ⟨_, base_of (N.jab.adj N.C.ab) h (N.jbd.adj N.C.bd), by simp, by simp⟩

theorem hBD : ({a, b, c} : Finset V) ≠ {b, d, e} := fun h => by
  have : a ∈ ({b, d, e} : Finset V) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  exacts [N.C.ab h, N.C.ad h, N.ea h.symm]

theorem ncd : ¬Joined x c d := fun ⟨t, ht, h1, h2⟩ => by
  rw [private_base N.C.covered N.c_private ht N.B h1 (by simp)] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with h | h | h
  exacts [N.C.ad h.symm, N.C.bd h.symm, N.cd h.symm]

/-- No extra pair between the rays of `B` and `D`: they have the common neighbour `b`. -/
theorem no_partner {u v : V} (hu : (𝔾).Adj u b) (hv : (𝔾).Adj v b) : ¬Partner 𝔾 u v := fun h => h.2 ⟨b, hu, hv⟩

theorem aAb : (𝔾).Adj a b := N.jab.adj N.C.ab
theorem dAb : (𝔾).Adj d b := N.jbd.symm.adj N.C.bd.symm
theorem cAb : (𝔾).Adj c b := N.jbc.symm.adj N.cb
theorem eAb : (𝔾).Adj e b := N.jbe.symm.adj N.eb

/-- `z = 1, 2, 1` and `q = 0`. -/
theorem numbers : zz 𝔾 a = 1 ∧ zz 𝔾 b = 2 ∧ zz 𝔾 d = 1 ∧ zz 𝔾 c = 2 ∧ zz 𝔾 e = 2 ∧ qq 𝔾 a = 0 ∧ qq 𝔾 b = 0 ∧ qq 𝔾 d = 0 ∧ qq 𝔾 c = 0 ∧ qq 𝔾 e = 0 := by
  have C := N.C
  have z : ∀ v, zz 𝔾 v = _ := fun v => C.count_shared (mates 𝔾 v)
  have q : ∀ v, qq 𝔾 v = _ := fun v => C.count_shared (partners 𝔾 v)
  have ab := C.ab; have ad := C.ad; have bd := C.bd
  have jab := N.jab; have jac := N.jac.symm; have jbc := N.jbc.symm; have jbd := N.jbd; have jbe := N.jbe.symm; have jde := N.jde.symm
  have jba := jab.symm; have jdb := jbd.symm; have nda : ¬Joined x d a := fun h => N.ad h.symm
  have nea : ¬Joined x e a := N.symm.ncd
  have nj : ∀ {u v}, Joined x u v → ¬Partner 𝔾 u v := fun h p => not_joined p h
  have ns : ∀ u, ¬Partner 𝔾 u u := fun u p => p.1.ne rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z]; simp [mate_iff, jab, N.ad, ab.symm]
  · rw [z]; simp [mate_iff, jba, jbd, ab, bd.symm]
  · rw [z]; simp [mate_iff, nda, jdb, bd]
  · rw [z]; simp [mate_iff, jac, jbc, N.ncd, N.ca.symm, N.cb.symm]
  · rw [z]; simp [mate_iff, jbe, jde, nea, N.eb.symm, N.ed.symm]
  · rw [q]; simp [mem_partners, nj jab, N.no_partner N.aAb N.dAb, ns]
  · rw [q]; simp [mem_partners, nj jba, nj jbd, ns]
  · rw [q]; simp [mem_partners, nj jdb, N.no_partner N.dAb N.aAb, ns]
  · rw [q]; simp [mem_partners, nj jac, nj jbc, N.no_partner N.cAb N.dAb]
  · rw [q]; simp [mem_partners, nj jbe, nj jde, N.no_partner N.eAb N.aAb]

/-- **`E + M ≥ 39`** (section 1). -/
theorem extra_ge : 39 ≤ numExtra 𝔾 + mm 𝔾 a + mm 𝔾 b + mm 𝔾 d := by
  obtain ⟨za, zb, zd, -, -, qa, qb, qd, -, -⟩ := N.numbers
  have h := N.C.budget (fun h => N.ad h.2.1) (by omega) (by omega) (by omega)
  have ka := kk_le_four N.C.covered N.C.sa
  have kb := kk_le_four N.C.covered N.C.sb
  have kd := kk_le_four N.C.covered N.C.sd
  rw [N.C.weak_card] at h
  unfold kk at *
  rw [za, zb, zd, qa, qb, qd] at *
  have h0 : (0 : ℤ) ≤ ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℤ) := Int.natCast_nonneg _
  by_contra hlt
  generalize numExtra 𝔾 = E at *
  generalize mm 𝔾 a = ma at *
  generalize mm 𝔾 b = mb at *
  generalize mm 𝔾 d = md at *
  generalize ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℤ) = L at *
  have a3 : ma ≤ 3 := by omega
  have b3 : mb ≤ 2 := by omega
  have d3 : md ≤ 3 := by omega
  interval_cases ma <;> interval_cases mb <;> interval_cases md <;> norm_num [price, Nat.choose] at h <;> omega

/-- The numbers of missing contacts of `B` and of `D`. -/
theorem missed_B : (missed 𝔾 {a, b, c}).card + mm 𝔾 a + mm 𝔾 b + mm 𝔾 c = 7 := by
  obtain ⟨za, zb, zd, zc, ze, qa, qb, qd, qc, qe⟩ := N.numbers
  have h := missed_card N.C.covered N.B
  have s := fun f : V → ℕ => Finset.sum_insert (f := f) (show a ∉ ({b, c} : Finset V) by simp [N.C.ab, N.ca.symm])
  have s' := fun f : V → ℕ => Finset.sum_pair (f := f) N.cb.symm
  rw [s, s, s', s', nb N.C.covered, nb N.C.covered, nb N.C.covered, ite_eq_left N.C.sa, ite_eq_left N.C.sb, ite_eq_right N.c_private] at h
  unfold kk at h
  omega

theorem missed_D : (missed 𝔾 {b, d, e}).card + mm 𝔾 d + mm 𝔾 b + mm 𝔾 e = 7 := by
  have := N.symm.missed_B
  rwa [Finset.insert_comm] at this

theorem not_miss_BD : ({a, b, c} : Finset V) ∉ missed 𝔾 {b, d, e} := fun h =>
  Finset.disjoint_left.1 (mem_missed.1 h).2.1 (show b ∈ _ by simp) (by simp)

/-- **(1) and `g + g' ≤ 44 - E - M`** (sections 1 and 2). -/
theorem missed_sum (H : ContactBound 9 30) :
    (missed 𝔾 {a, b, c}).card + (missed 𝔾 {b, d, e}).card + numExtra 𝔾 + mm 𝔾 a + mm 𝔾 b + mm 𝔾 d ≤ 44 := by
  obtain ⟨za, zb, zd, zc, ze, qa, qb, qd, qc, qe⟩ := N.numbers
  have h1 := N.C.total_missed
  have F : Family x (((bases 𝔾).erase {a, b, c}).erase {b, d, e}) := family_of N.C.covered N.B N.D (fun v hv => by
    rcases (N.C.shared v).1 hv with rfl | rfl | rfl <;> simp) ⟨c, by simp, N.c_private⟩ ⟨e, by simp, N.e_private⟩
  have h2 := nine H N.C.covered N.B N.D N.hBD F
  rw [Finset.erase_eq_of_notMem N.not_miss_BD] at h2
  omega

theorem extra_le (H : ContactBound 9 30) : numExtra 𝔾 ≤ 30 + mm 𝔾 b + mm 𝔾 c + mm 𝔾 e := by
  have := N.missed_sum H; have := N.missed_B; have := N.missed_D; omega

/-- **`g + g' ≤ 5`.** -/
theorem missed_five (H : ContactBound 9 30) : (missed 𝔾 {a, b, c}).card + (missed 𝔾 {b, d, e}).card ≤ 5 := by
  have := N.missed_sum H; have := N.extra_ge; omega

/-- `m(d) ≥ 1` (section 2). -/
theorem extra_d : 1 ≤ mm 𝔾 d := centre_extra N.C.covered N.C.sa N.C.sd N.nad N.C.ad fun u hu => by
  by_cases h : IsShared 𝔾 u
  · right
    obtain ⟨h1, h2⟩ := mate_iff.1 hu
    rcases (N.C.shared u).1 h with rfl | rfl | rfl
    exacts [absurd h2.symm N.ad, N.aAb, absurd rfl h1]
  · exact Or.inl h

/-- **Sections 1 to 3**: `B` with `g ≤ g'` is the frame of a form. -/
theorem form (H : ContactBound 9 30) (hg : (missed 𝔾 {a, b, c}).card ≤ (missed 𝔾 {b, d, e}).card) :
    ∃ (p : Fin 3 → V) (e' : Fin 3 → E), PathForm 𝔾 (placeOf x e') p (logOf x e') d e := by
  have S := N.C.covered
  obtain ⟨za, zb, zd, zc, ze, qa, qb, qd, qc, qe⟩ := N.numbers
  have hac : (𝔾).Adj a c := N.jac.adj N.ca.symm
  have hbc : (𝔾).Adj b c := N.jbc.adj N.cb.symm
  let p : Fin 3 → V := ![a, b, c]
  have p0 : p 0 = a := rfl
  have p1 : p 1 = b := rfl
  have p2 : p 2 = c := rfl
  have im : Finset.univ.image p = {a, b, c} := by ext z; simp [p, Fin.exists_fin_succ, eq_comm]
  obtain ⟨e', he, hp⟩ := frame_of (x := x) (p := p) S.ks.ne_zero (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact N.aAb
      | exact N.aAb.symm
      | exact hac
      | exact hac.symm
      | exact hbc
      | exact hbc.symm)
  have P := placed_of (SixResidual.ks_rays S.ks) he hp
  have sc := fun i => sides_card S he hp i
  have nba : numBases 𝔾 a = 2 := by rw [nb S, ite_eq_left N.C.sa]
  have nbb : numBases 𝔾 b = 2 := by rw [nb S, ite_eq_left N.C.sb]
  have nbc : numBases 𝔾 c = 1 := by rw [nb S, ite_eq_right N.c_private]
  have s0 : (sides 𝔾 (placeOf x e') p 0).card = mm 𝔾 a := by
    have := sc 0
    rw [Fin.sum_univ_three] at this
    rw [p0, p1, p2] at this
    unfold kk at this; omega
  have s1 : (sides 𝔾 (placeOf x e') p 1).card = mm 𝔾 b + 1 := by
    have := sc 1
    rw [Fin.sum_univ_three] at this
    rw [p0, p1, p2] at this
    unfold kk at this; omega
  have s2 : (sides 𝔾 (placeOf x e') p 2).card = mm 𝔾 c := by
    have := sc 2
    rw [Fin.sum_univ_three] at this
    rw [p0, p1, p2] at this
    unfold kk at this; omega
  have ka := kk_le_four S N.C.sa
  have kb := kk_le_four S N.C.sb
  have kd := kk_le_four S N.C.sd
  have kc := kk_le_five S N.c_private
  have ke := kk_le_five S N.e_private
  have mc := extra_private S N.c_private
  have me := extra_private S N.e_private
  have ma := N.symm.extra_d
  have md := N.extra_d
  have mB := N.missed_B
  have mD := N.missed_D
  have m5 := N.missed_five H
  unfold kk at ka kb kd kc ke
  refine ⟨p, e', ⟨⟨P, TwoThreefold.unc S.ks, N.C.rays, S.eleven, S.flat, fun i => ?_, fun v h => extra_private S h, fun v h => kk_le_five S h,
    fun v h => kk_le_four S h, fun v w h => kk_pair S h⟩, N.C.shared, ⟨N.C.ad.symm, N.C.bd.symm⟩, N.D, ?_, ?_, ⟨md, by omega, me, by omega⟩, by omega, fun i h hu => ?_⟩⟩
  · exact TwoThreefold.groups_of (SixResidual.ks_rays S.ks) he hp S.ks i (TwoThreefold.five_free S.ks N.C.rays.le (p i))
  · rw [triples_eq S he hp, im]; omega
  · intro i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · rw [s0]; omega
    · rw [s1]; omega
    · rw [s2]; omega
  · -- the marked normal is paired, so `h` is private
    have hpr : ¬IsShared 𝔾 h := by
      intro hs
      obtain ⟨⟨s, hh⟩, hn⟩ := hu
      rcases (N.C.shared h).1 hs with rfl | rfl | rfl
      · have := P.axis_place 0; change placeOf x e' h = _ at this; rw [hh] at this; cases this
      · have := P.axis_place 1; change placeOf x e' h = _ at this; rw [hh] at this; cases this
      · have h1 : (𝔾).Adj (p 1) h := N.dAb.symm
        have h2 : (𝔾).Adj (p 1) e := N.eAb.symm
        rcases (P.axis_adj 1 h).1 h1 with ⟨j, -, h3⟩ | ⟨s1, h3⟩
        · rw [h3, P.axis_place] at hh; cases hh
        rw [hh] at h3; cases h3
        rcases (P.axis_adj 1 e).1 h2 with ⟨j, -, h3⟩ | ⟨s2, h3⟩
        · have h3' : e = c := by
            rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with hj | hj | hj <;> subst hj
            exacts [absurd h3 N.ea, absurd h3 N.eb, h3]
          exact N.ncd (h3' ▸ N.jde.symm)
        · exact hn e s2 (N.jde.adj N.ed.symm) h3
    by_cases hi : i = 0
    · subst hi
      exact further_unpaired S he hp (a := 1) N.C.sb (by decide) hu (Or.inl hpr)
    · exact further_unpaired S he hp (a := 0) N.C.sa (Ne.symm hi) hu (Or.inl hpr)

end PathNames

/-- **The theorem of 056k**, from 057i and the search. -/
theorem noPath (H : ContactBound 9 30) (Q : PathSearch) : NoPath := by
  intro V _ x a b d C h1 h2 h3
  obtain ⟨c, e, N⟩ := PathNames.exists_names C h1 h2 h3
  rcases le_total (missed (orthGraph x) {a, b, c}).card (missed (orthGraph x) {b, d, e}).card with h | h
  · obtain ⟨p, e', F⟩ := N.form H h
    exact Q _ _ _ _ _ _ F
  · obtain ⟨p, e', F⟩ := N.symm.form H (by rw [Finset.insert_comm, Finset.insert_comm b a]; exact h)
    exact Q _ _ _ _ _ _ F

end TwelveThroughThirty
