import ThreeBowTies.Gains
import ThreeBowTies.Blocks

/-!
# The payments of the cycles

`g`: the gains, `Om`: the omitted ends (`Gains G x g Om`).
-/

open Classical TriangleRules

namespace ThreeBowTies

open EndPrices
open WeightedWinners
open Boxes

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {g : V → V → ℝ} {Om : V → V → Prop}

/-- 1 for an omitted end. -/
noncomputable def oo (Om : V → V → Prop) (v u : V) : ℝ := if Om v u then 1 else 0

omit [Fintype V] in
lemma oo_nonneg (v u : V) : 0 ≤ oo Om v u := by unfold oo; split_ifs <;> norm_num

lemma F_nonneg (p : ℝ) : 0 ≤ F p := sq_nonneg _

lemma mate_adj {v u : V} (h : u ∈ mates G v) : G.Adj v u := (mem_mates.1 h).1

section
variable (H : Gains G x g Om)
include H

lemma Gains.at' {v u e : V} (hv : ¬IsShared G v) (h : Partner G v u) (he : e ∈ mates G v) (ho : ¬Om v u) :
    F (cosq (x u) (x e)) ≤ g v u := H.keep v u hv h ho e he

lemma Gains.at'' {v u e : V} (hv : ¬IsShared G v) (h : Partner G v u) (he : e ∈ mates G v) (ho : ¬Om v u) :
    F (cosq (x e) (x u)) ≤ g v u := by rw [cosq_comm]; exact H.at' hv h he ho

/-- **A double contact.**  `r₀` with mates `r₁, r₄`, and `r₂, r₃` in one base; `r₁ r₂` and `r₃ r₄` extra pairs. -/
theorem double (hx : IsEmbedding G x) {r0 r1 r2 r3 r4 : V} (o0 : r0 ∈ mates G r1) (p1 : Partner G r1 r2)
    (o2 : r3 ∈ mates G r2) (p2 : Partner G r3 r4) (o4 : r0 ∈ mates G r4) (hne : r1 ≠ r4) (s1 : ¬IsShared G r1)
    (s2 : ¬IsShared G r2) (s3 : ¬IsShared G r3) (s4 : ¬IsShared G r4) :
    180 - 180 * (oo Om r1 r2 + oo Om r4 r3) - 90 * (oo Om r2 r1 + oo Om r3 r4) ≤
      1000 * (g r1 r2 + g r4 r3 + g r2 r1 + g r3 r4) := by
  have h := five_g hx (mate_adj o0).symm p1.1 (mate_adj o2) p2.1 (mate_adj o4) hne
  have n1 := H.nonneg r1 r2; have n2 := H.nonneg r2 r1; have n3 := H.nonneg r3 r4; have n4 := H.nonneg r4 r3
  have k1 : ¬Om r1 r2 → _ := H.at'' s1 p1 o0
  have k2 : ¬Om r2 r1 → _ := H.at' s2 (partner_symm p1) o2
  have k3 : ¬Om r3 r4 → _ := H.at'' s3 p2 (mates_symm o2)
  have k4 : ¬Om r4 r3 → _ := H.at' s4 (partner_symm p2) o4
  have a := five_1234 h; have b := five_134 h; have c := five_124 h
  unfold oo
  by_cases h1 : Om r1 r2 <;> by_cases h2 : Om r2 r1 <;> by_cases h3 : Om r3 r4 <;> by_cases h4 : Om r4 r3 <;>
    simp only [h1, h2, h3, h4, if_true, if_false, not_true_eq_false, not_false_eq_true, forall_true_left, IsEmpty.forall_iff] at k1 k2 k3 k4 ⊢ <;>
    linarith

/-- **A common neighbour**: `r₀` at right angles to `r₁` and `r₄`, `r₁, r₂` and `r₃, r₄` in bases, `r₂ r₃` extra. -/
theorem common (hx : IsEmbedding G x) (hO : ∀ v u, ¬Om v u) {r0 r1 r2 r3 r4 : V} (p0 : Partner G r0 r1)
    (o1 : r2 ∈ mates G r1) (p2 : Partner G r2 r3) (o3 : r4 ∈ mates G r3) (p4 : Partner G r4 r0) (hne : r1 ≠ r4)
    (s1 : ¬IsShared G r1) (s2 : ¬IsShared G r2) (s3 : ¬IsShared G r3) (s4 : ¬IsShared G r4) :
    180 ≤ 1000 * (g r1 r0 + g r2 r3 + g r3 r2 + g r4 r0) := by
  have h := five_g hx p0.1 (mate_adj o1) p2.1 (mate_adj o3) p4.1 hne
  have k1 := H.at' s1 (partner_symm p0) o1 (hO _ _)
  have k2 := H.at'' s2 p2 (mates_symm o1) (hO _ _)
  have k3 := H.at' s3 (partner_symm p2) o3 (hO _ _)
  have k4 := H.at'' s4 p4 (mates_symm o3) (hO _ _)
  have a := five_1234 h
  linarith

lemma twice' (hm : ∀ v, ¬IsShared G v → mm G v = 2) {v u w : V} (hv : ¬IsShared G v) (h1 : Partner G v u)
    (h2 : Partner G v w) (hne : u ≠ w) (p1 : Plain G u) (p2 : Plain G w) :
    R (cosq (x u) (x w)) ≤ g v u + g v w := H.twice v hv (hm v hv) u w h1 h2 hne p1 p2

lemma plain_private {v : V} (h : ¬IsShared G v) : Plain G v := ⟨fun k => h k.1, fun k => h k.1⟩

/-- One repeated ray, all private: ring `r₀, …, r₄` with extra pairs `r₀r₁`, `r₂r₃`, `r₄r₀`. -/
theorem ring_all (hx : IsEmbedding G x) (hO : ∀ v u, ¬Om v u) (hm : ∀ v, ¬IsShared G v → mm G v = 2)
    {r0 r1 r2 r3 r4 : V} (p0 : Partner G r0 r1) (o1 : r2 ∈ mates G r1) (p2 : Partner G r2 r3) (o3 : r4 ∈ mates G r3)
    (p4 : Partner G r4 r0) (hne : r1 ≠ r4) (s0 : ¬IsShared G r0) (s1 : ¬IsShared G r1) (s2 : ¬IsShared G r2)
    (s3 : ¬IsShared G r3) (s4 : ¬IsShared G r4) :
    530 ≤ 1000 * (g r0 r1 + g r1 r0 + (g r2 r3 + g r3 r2) + (g r4 r0 + g r0 r4)) := by
  have h := five_g hx p0.1 (mate_adj o1) p2.1 (mate_adj o3) p4.1 hne
  have k0 := twice' H hm s0 p0 (partner_symm p4) hne (plain_private H s1) (plain_private H s4)
  have k1 := H.at' s1 (partner_symm p0) o1 (hO _ _)
  have k2 := H.at'' s2 p2 (mates_symm o1) (hO _ _)
  have k3 := H.at' s3 (partner_symm p2) o3 (hO _ _)
  have k4 := H.at'' s4 p4 (mates_symm o3) (hO _ _)
  have a := five_all h
  linarith

/-- The three bases of a triangle.  `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`; extra pairs `a'b`, `b'c`, `c'a`.
All private, all with two extra neighbours. -/
theorem tri_all (hx : IsEmbedding G x) (hO : ∀ v u, ¬Om v u) (hm : ∀ v, ¬IsShared G v → mm G v = 2)
    {A B C : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hC : C ∈ bases G) (dAB : Disjoint A B) (dBC : Disjoint B C)
    (dCA : Disjoint C A) {a a' b b' c c' : V} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C)
    (hc' : c' ∈ C) (p1 : Partner G a' b) (p2 : Partner G b' c) (p3 : Partner G c' a) (sa : ¬IsShared G a)
    (sa' : ¬IsShared G a') (sb : ¬IsShared G b) (sb' : ¬IsShared G b') (sc : ¬IsShared G c) (sc' : ¬IsShared G c') :
    530 ≤ 1000 * (g a' b + g b a' + (g b' c + g c b') + (g c' a + g a c')) := by
  have nAB : ∀ {u v}, u ∈ A → v ∈ B → u ≠ v := fun h h' e => Finset.disjoint_left.1 dAB h (e ▸ h')
  have nBC : ∀ {u v}, u ∈ B → v ∈ C → u ≠ v := fun h h' e => Finset.disjoint_left.1 dBC h (e ▸ h')
  have nCA : ∀ {u v}, u ∈ C → v ∈ A → u ≠ v := fun h h' e => Finset.disjoint_left.1 dCA h (e ▸ h')
  have sq := noSquare_of hx
  have mt : ∀ {t : Finset V} {u v : V}, t ∈ bases G → u ∈ t → v ∈ t → u ≠ v → v ∈ mates G u := fun ht hu hv h =>
    mem_mates.2 ⟨tri_adj ht hu hv h, _, ht, hu, hv⟩
  by_cases ea : a = a'
  · subst ea
    by_cases eb : b = b'
    · subst eb
      exfalso
      by_cases ec : c = c'
      · subst ec
        exact (partner_iff.1 p1).2 ⟨_, base_of p1.1 p3.1.symm p2.1, by simp, by simp⟩
      · exact sq a c b c' (nCA hc ha).symm (nBC hb hc') p1.1 p3.1.symm p2.1.symm (tri_adj hC hc hc' ec)
    by_cases ec : c = c'
    · subst ec
      exfalso
      exact sq a b' b c (nAB ha hb') (nBC hb hc) p1.1 p3.1.symm (tri_adj hB hb' hb (Ne.symm eb)) p2.1
    -- `a` repeated: `a, b, b', c, c'`
    have := ring_all H hx hO hm p1 (mt hB hb hb' eb) p2 (mt hC hc hc' ec) p3 (nBC hb hc') sa sb sb' sc sc'
    linarith
  by_cases eb : b = b'
  · subst eb
    by_cases ec : c = c'
    · subst ec
      exfalso
      exact sq a' c a b (nCA hc ha').symm (nAB ha hb) (tri_adj hA ha' ha (Ne.symm ea)) p1.1 p3.1 p2.1.symm
    have := ring_all H hx hO hm p2 (mt hC hc hc' ec) p3 (mt hA ha ha' ea) p1 (nCA hc ha') sb sc sc' sa sa'
    linarith
  by_cases ec : c = c'
  · subst ec
    have := ring_all H hx hO hm p3 (mt hA ha ha' ea) p1 (mt hB hb hb' eb) p2 (nAB ha hb') sc sa sa' sb sb'
    linarith
  -- six rays `a, a', b, b', c, c'`
  have h := (six_g hx (tri_adj hA ha ha' ea) p1.1 (tri_adj hB hb hb' eb) p2.1 (tri_adj hC hc hc' ec) p3.1 (nAB ha hb)
    (nBC hb hc) (nCA hc ha)).1
  have k0 := H.at' sa (partner_symm p3) (mt hA ha ha' ea) (hO _ _)
  have k1 := H.at'' sa' p1 (mt hA ha' ha (Ne.symm ea)) (hO _ _)
  have k2 := H.at' sb (partner_symm p1) (mt hB hb hb' eb) (hO _ _)
  have k3 := H.at'' sb' p2 (mt hB hb' hb (Ne.symm eb)) (hO _ _)
  have k4 := H.at' sc (partner_symm p2) (mt hC hc hc' ec) (hO _ _)
  have k5 := H.at'' sc' p3 (mt hC hc' hc (Ne.symm ec)) (hO _ _)
  simp only [Fd_F] at h
  linarith

/-- The same with `a` a centre with four extra neighbours. -/
theorem tri_centre (hx : IsEmbedding G x) (hO : ∀ v u, ¬Om v u) (hm : ∀ v, ¬IsShared G v → mm G v = 2)
    {A B C : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hC : C ∈ bases G) (dAB : Disjoint A B) (dBC : Disjoint B C)
    (dCA : Disjoint C A) {a a' b b' c c' : V} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C)
    (hc' : c' ∈ C) (p1 : Partner G a' b) (p2 : Partner G b' c) (p3 : Partner G c' a) (sa : IsShared G a)
    (ma : mm G a = 4) (sa' : ¬IsShared G a') (sb : ¬IsShared G b) (sb' : ¬IsShared G b') (sc : ¬IsShared G c)
    (sc' : ¬IsShared G c') : 200 ≤ 1000 * (g a' b + g b a' + (g b' c + g c b') + (g c' a + g a c')) := by
  have nAB : ∀ {u v}, u ∈ A → v ∈ B → u ≠ v := fun h h' e => Finset.disjoint_left.1 dAB h (e ▸ h')
  have nBC : ∀ {u v}, u ∈ B → v ∈ C → u ≠ v := fun h h' e => Finset.disjoint_left.1 dBC h (e ▸ h')
  have nCA : ∀ {u v}, u ∈ C → v ∈ A → u ≠ v := fun h h' e => Finset.disjoint_left.1 dCA h (e ▸ h')
  have sq := noSquare_of hx
  have mt : ∀ {t : Finset V} {u v : V}, t ∈ bases G → u ∈ t → v ∈ t → u ≠ v → v ∈ mates G u := fun ht hu hv h =>
    mem_mates.2 ⟨tri_adj ht hu hv h, _, ht, hu, hv⟩
  have pa : Plain G a := ⟨fun k => by have := k.2; omega, fun k => by have := k.2.1; omega⟩
  have ea : a ≠ a' := fun e => sa' (e ▸ sa)
  have k1 := H.at'' sa' p1 (mt hA ha' ha (Ne.symm ea)) (hO _ _)
  have n0 := H.nonneg a c'
  by_cases eb : b = b'
  · subst eb
    by_cases ec : c = c'
    · subst ec
      exfalso
      exact sq a' c a b (nCA hc ha').symm (nAB ha hb) (tri_adj hA ha' ha (Ne.symm ea)) p1.1 p3.1 p2.1.symm
    -- `b, a', a, c', c`
    have h := five_g hx (partner_symm p1).1 (tri_adj hA ha' ha (Ne.symm ea)) p3.1.symm (tri_adj hC hc' hc (Ne.symm ec))
      (partner_symm p2).1 (nCA hc ha').symm
    have k0 := twice' H hm sb (partner_symm p1) p2 (nCA hc ha').symm (plain_private H sa') (plain_private H sc)
    have k3 := H.at' sc' p3 (mt hC hc' hc (Ne.symm ec)) (hO _ _)
    have k4 := H.at'' sc (partner_symm p2) (mt hC hc hc' ec) (hO _ _)
    have k1' := H.at' sa' p1 (mt hA ha' ha (Ne.symm ea)) (hO _ _)
    have := five_0134 h
    linarith
  by_cases ec : c = c'
  · subst ec
    -- `c, a, a', b, b'`
    have h := five_g hx p3.1 (tri_adj hA ha ha' ea) p1.1 (tri_adj hB hb hb' eb) p2.1 (nAB ha hb')
    have k0 := twice' H hm sc p3 (partner_symm p2) (nAB ha hb') pa (plain_private H sb')
    have k3 := H.at' sb (partner_symm p1) (mt hB hb hb' eb) (hO _ _)
    have k4 := H.at'' sb' p2 (mt hB hb' hb (Ne.symm eb)) (hO _ _)
    have := five_0234 h
    linarith
  have h := (six_g hx (tri_adj hA ha' ha (Ne.symm ea)) p3.1.symm (tri_adj hC hc' hc (Ne.symm ec)) p2.1.symm
    (tri_adj hB hb' hb (Ne.symm eb)) p1.1.symm (nCA hc' ha').symm (nBC hb' hc').symm (nAB ha' hb').symm)
  have h := (six_g hx (tri_adj hA ha ha' ea) p1.1 (tri_adj hB hb hb' eb) p2.1 (tri_adj hC hc hc' ec) p3.1 (nAB ha hb)
    (nBC hb hc) (nCA hc ha)).2
  have k2 := H.at' sb (partner_symm p1) (mt hB hb hb' eb) (hO _ _)
  have k3 := H.at'' sb' p2 (mt hB hb' hb (Ne.symm eb)) (hO _ _)
  have k4 := H.at' sc (partner_symm p2) (mt hC hc hc' ec) (hO _ _)
  have k5 := H.at'' sc' p3 (mt hC hc' hc (Ne.symm ec)) (hO _ _)
  simp only [Fd_F] at h
  linarith

end

end ThreeBowTies
