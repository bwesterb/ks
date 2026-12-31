import UnreachedComponent.Statement
import OneFailure.Main
import ForcedOne.Main
import NineRequired.General
import NineCover.Consequences

/-! # Section 1: the graph on `O`, its matching, and gluing colourings -/

open scoped InnerProductSpace
open TriangleRules OneCut OneFailure
open SevenPairs (reached subset_reached)

namespace UnreachedComponent

variable {V : Type}

/-- The blocker of an unreached ray (elsewhere a dummy value). -/
noncomputable def blk (x : V → E) (S : Set V) (v : V) : V := by
  classical exact if h : ∃ s, s ∈ blockers (orthGraph x) S v then h.choose else v

/-- The other ray of the base through `v` and its blocker, if it exists; otherwise `v`. -/
noncomputable def mu (x : V → E) (S : Set V) (v : V) : V := by
  classical exact if h : ∃ w ∈ outside x S, (orthGraph x).Adj v w ∧ (orthGraph x).Adj w (blk x S v) then h.choose else v

theorem ColoursOn.mono {G : SimpleGraph V} {Y Z c : Set V} (h : ColoursOn G Y c) (hZ : Z ⊆ Y) : ColoursOn G Z (c ∩ Z) :=
  ⟨Set.inter_subset_right, fun a ha b hb => h.indep a ha.1 b hb.1, fun a ha b hb d hd t =>
    (h.meets a (hZ ha) b (hZ hb) d (hZ hd) t).imp (fun k => ⟨k, ha⟩) (Or.imp (fun k => ⟨k, hb⟩) fun k => ⟨k, hd⟩)⟩

section
variable {S : Set V} {F : Fin 3 → V} {x : V → E} (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)

local notation "𝔾" => orthGraph x
local notation "O" => outside x S
local notation "R" => reached x S
local notation "β" => blk x S
local notation "μ" => mu x S
local notation "A" => Set.range F

theorem not_out {v : V} : v ∉ O ↔ v ∈ R := by simp [outside]
theorem out_iff {v : V} : v ∈ O ↔ v ∉ R := Iff.rfl

include o

theorem axes_out : A ⊆ O := by rintro _ ⟨i, rfl⟩; exact o.axes i

theorem blk_spec {v : V} (hv : v ∈ O) : β v ∈ S ∧ (orthGraph x).Adj v (β v) := by
  obtain ⟨s, hs, -⟩ := o.one v hv
  have e : ∃ s, s ∈ blockers 𝔾 S v := ⟨s, hs⟩
  have : β v = e.choose := by unfold blk; rw [dite_eq_left e]
  rw [this]; exact e.choose_spec

theorem blk_in {v : V} (hv : v ∈ O) : β v ∈ R := subset_reached (blk_spec o hv).1

/-- **The interface**: the only neighbour of `v ∈ O` in `R` is its blocker. -/
theorem nbr {v r : V} (hv : v ∈ O) (hr : r ∈ R) (a : (orthGraph x).Adj v r) : r = β v := by
  by_contra ne
  exact hv (.perp v r _ hr (blk_in o hv) ne a (blk_spec o hv).2)

include hx

theorem mu_spec {v w : V} (hv : v ∈ O) (hw : w ∈ O) (a : (orthGraph x).Adj v w) (b : (orthGraph x).Adj w (β v)) : μ v = w := by
  have e : ∃ w ∈ O, (orthGraph x).Adj v w ∧ (orthGraph x).Adj w (β v) := ⟨w, hw, a, b⟩
  have : μ v = e.choose := by unfold mu; rw [dite_eq_left e]
  obtain ⟨-, a', b'⟩ := e.choose_spec
  rw [this]
  by_contra ne
  exact square_of_ks hx w v _ (β v) (fun k => ne k.symm) (blk_spec o hv).2.ne a.symm a' b' b.symm

theorem mu_cases {v : V} (hv : v ∈ O) : μ v = v ∨ (μ v ∈ O ∧ (orthGraph x).Adj v (μ v) ∧ (orthGraph x).Adj (μ v) (β v) ∧ β (μ v) = β v ∧ μ (μ v) = v) := by
  by_cases e : ∃ w ∈ O, (orthGraph x).Adj v w ∧ (orthGraph x).Adj w (β v)
  · obtain ⟨w, hw, a, b⟩ := e
    rw [mu_spec hx o hv hw a b]
    have k := (nbr o hw (blk_in o hv) b).symm
    exact Or.inr ⟨hw, a, b, k, mu_spec hx o hw hv a.symm (k ▸ (blk_spec o hv).2)⟩
  · left; unfold mu; rw [dite_eq_right e]

theorem mu_ne {v : V} (hv : v ∈ O) (n : μ v ≠ v) : μ v ∈ O ∧ (orthGraph x).Adj v (μ v) ∧ (orthGraph x).Adj (μ v) (β v) ∧ β (μ v) = β v ∧ μ (μ v) = v := (mu_cases hx o hv).resolve_left n

theorem blk_mu {v : V} (hv : v ∈ O) : β (μ v) = β v := by
  rcases mu_cases hx o hv with e | e
  · rw [e]
  · exact e.2.2.2.1

theorem mu_maps {v : V} (hv : v ∈ O) : μ v ∈ O := by
  rcases mu_cases hx o hv with e | e
  · rw [e]; exact hv
  · exact e.1

include h

/-- **Every base through `v ∈ O` other than `F`** consists of `v`, its partner and their blocker. -/
theorem base_through {v p q : V} (hv : v ∈ O) (hb : Base 𝔾 v p q) : (∀ i, F i = v ∨ F i = p ∨ F i = q) ∨
    (μ v ≠ v ∧ ((p = β v ∧ q = μ v) ∨ (q = β v ∧ p = μ v))) := by
  have key : ∀ {p q}, Base 𝔾 v p q → p ∈ S → μ v ≠ v ∧ p = β v ∧ q = μ v := fun {p q} hb hp => by
    obtain rfl := nbr o hv (subset_reached hp) hb.1
    have hq : q ∈ O := fun hq => hb.2.2.ne (nbr o hv hq hb.2.1).symm
    have := mu_spec hx o hv hq hb.2.1 hb.2.2.symm
    exact ⟨this ▸ hb.2.1.ne', rfl, this.symm⟩
  rcases h.met v p q hb with m | m | m | m
  · exact absurd (subset_reached m) hv
  · obtain ⟨k1, k2, k3⟩ := key hb m; exact Or.inr ⟨k1, Or.inl ⟨k2, k3⟩⟩
  · obtain ⟨k1, k2, k3⟩ := key ⟨hb.2.1, hb.1, hb.2.2.symm⟩ m; exact Or.inr ⟨k1, Or.inr ⟨k2, k3⟩⟩
  · exact Or.inl m

omit o hx in
theorem F_inj : Function.Injective F := fun i j e => by by_contra hij; exact (h.base i j hij).ne e

omit o hx in
/-- A base that contains `F` consists of axes. -/
theorem base_is_F {a b c : V} (hF : ∀ i, F i = a ∨ F i = b ∨ F i = c) : a ∈ A ∧ b ∈ A ∧ c ∈ A := by
  classical
  have e : Finset.univ.image F ⊆ {a, b, c} := fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    simpa using hF i
  have e' := Finset.eq_of_subset_of_card_le e (Finset.card_le_three.trans (by rw [Finset.card_image_of_injective _ (F_inj h)]; simp))
  have m : ∀ v ∈ ({a, b, c} : Finset V), v ∈ A := fun v hv => by
    rw [← e'] at hv; obtain ⟨i, -, k⟩ := Finset.mem_image.1 hv; exact ⟨i, k⟩
  exact ⟨m a (by simp), m b (by simp), m c (by simp)⟩

/-- **Gluing**: a colouring of `R` and an independent part of `O` whose blockers are zero, that meets `F` and every pair whose blocker is zero, do not exist together. -/
theorem glue {c T : Set V} (hc : ColoursOn 𝔾 R c) (hT : T ⊆ O) (ind : ∀ v ∈ T, ∀ w ∈ T, ¬(orthGraph x).Adj v w) (h0 : ∀ t ∈ T, β t ∉ c) (hF : ∃ a ∈ A, a ∈ T)
    (hp : ∀ v ∈ O, μ v ≠ v → β v ∈ c ∨ v ∈ T ∨ μ v ∈ T) : False := by
  have cross : ∀ v ∈ c, ∀ w ∈ T, ¬(orthGraph x).Adj w v := fun v hv w hw a => h0 w hw (nbr o (hT hw) (hc.sub hv) a ▸ hv)
  obtain ⟨a, b, d, hb, na, nb, nd⟩ := noColouring_of_ks hx (c ∪ T) (by
    rintro v (hv | hv) w (hw | hw) a
    exacts [hc.indep v hv w hw a, cross v hv w hw a.symm, cross w hw v hv a, ind v hv w hw a])
  have key : ∀ {v p q}, v ∈ O → Base 𝔾 v p q → v ∉ c ∪ T → p ∉ c ∪ T → q ∉ c ∪ T → False := fun {v p q} hv hb n1 n2 n3 => by
    rcases base_through hx h o hv hb with m | ⟨m, k⟩
    · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hF
      rcases m i with e | e | e <;> rw [e] at hi
      exacts [n1 (Or.inr hi), n2 (Or.inr hi), n3 (Or.inr hi)]
    · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hp v hv m with k | k | k
        exacts [n2 (Or.inl k), n1 (Or.inr k), n3 (Or.inr k)]
      · rcases hp v hv m with k | k | k
        exacts [n3 (Or.inl k), n1 (Or.inr k), n2 (Or.inr k)]
  by_cases ha : a ∈ O
  · exact key ha hb na nb nd
  by_cases hb' : b ∈ O
  · exact key hb' ⟨hb.1.symm, hb.2.2, hb.2.1⟩ nb na nd
  by_cases hd : d ∈ O
  · exact key hd ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ nd na nb
  rcases hc.meets a (not_out.1 ha) b (not_out.1 hb') d (not_out.1 hd) hb with k | k | k
  exacts [na (Or.inl k), nb (Or.inl k), nd (Or.inl k)]

/-- **An available axis forces its blocker to one in `R`.** -/
theorem forces_of_available {a : V} (ha : a ∈ A) (hs : ¬Shut 𝔾 O μ a) : ForcesOne 𝔾 R (β a) := by
  unfold Shut at hs
  push Not at hs
  obtain ⟨T, hT, ind, haT, hp⟩ := hs
  intro c hc
  by_contra hn
  refine glue hx h o hc (T := {t | t ∈ T ∧ β t ∉ c}) (fun t ht => hT ht.1) (fun v hv w hw => ind v hv.1 w hw.1) (fun t ht => ht.2) ⟨a, ha, haT, hn⟩ fun v hv n => ?_
  by_cases hb : β v ∈ c
  · exact Or.inl hb
  by_cases hvT : v ∈ T
  · exact Or.inr (Or.inl ⟨hvT, hb⟩)
  · exact Or.inr (Or.inr ⟨hp v hv n hvT, by rw [blk_mu hx o hv]; exact hb⟩)

theorem mu_axis {a : V} (ha : a ∈ A) (hm : μ a ∈ A) : μ a = a := by
  by_contra n
  obtain ⟨-, k1, k2, -⟩ := mu_ne hx o (axes_out o ha) n
  have hs := blk_spec o (axes_out o ha)
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, hj⟩ := hm
  have hij : i ≠ j := fun e => n (by rw [← hj, e])
  exact blocker_one (square_of_ks hx) h hs.1 hij hs.2 (hj ▸ k2)

/-- **The graph on `O`** of section 1. -/
theorem outer (hb : ∀ v, InBase 𝔾 v) (hd : ∀ v a b, ∃ w, (orthGraph x).Adj v w ∧ w ≠ a ∧ w ≠ b) : Outer 𝔾 O A μ where
  axes := axes_out o
  base := by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ n; exact h.base i j fun e => n (congrArg F e)
  tri a ha b hb c hc h1 h2 h3 := by
    rcases h.met a b c ⟨h1, h2, h3⟩ with m | m | m | m
    · exact absurd (subset_reached m) ha
    · exact absurd (subset_reached m) hb
    · exact absurd (subset_reached m) hc
    · exact (base_is_F h m).1
  square a _ b _ c _ d _ := square_of_ks hx a b c d
  maps _ hv := mu_maps hx o hv
  inv v hv := by
    rcases mu_cases hx o hv with e | e
    · rw [e, e]
    · exact e.2.2.2.2
  adj v hv n := (mu_ne hx o hv n).2.1
  mate v hv hA := by
    obtain ⟨p, q, hb⟩ := hb v
    rcases base_through hx h o hv hb with m | m
    · exact absurd (base_is_F h m).1 hA
    · exact m.1
  axis _ ha hm := mu_axis hx h o ha hm
  degree v hv n := by
    obtain ⟨w, a, w1, w2⟩ := hd v (β v) n
    exact ⟨w, fun hw => w1 (nbr o hv hw a), w2, a⟩

/-- **The type test**: a colouring of `R ∪ F` in which the blocker of `v` is one gives an unsuccessful word in which the label of `v` is one. -/
theorem canBeOne_of {c : Set V} (hc : ColoursOn 𝔾 (R ∪ A) c) {v : V} (hv : v ∈ O) (h1 : β v ∈ c) : CanBeOne 𝔾 O A μ v := by
  refine ⟨{u | u ∈ O ∧ β u ∈ c}, fun u hu => hu.1, fun u hu => ⟨mu_maps hx o hu.1, by rw [blk_mu hx o hu.1]; exact hu.2⟩, ⟨hv, h1⟩, ?_, ?_⟩
  · have hF : ∀ i, F i ∈ R ∪ A := fun i => Or.inr ⟨i, rfl⟩
    have key : ∀ i, F i ∈ c → ∃ a ∈ A, a ∉ {u | u ∈ O ∧ β u ∈ c} := fun i hi =>
      ⟨F i, ⟨i, rfl⟩, fun k => hc.indep _ hi _ k.2 (blk_spec o (o.axes i)).2⟩
    rcases hc.meets _ (hF 0) _ (hF 1) _ (hF 2) ⟨h.base 0 1 (by decide), h.base 0 2 (by decide), h.base 1 2 (by decide)⟩ with k | k | k
    exacts [key _ k, key _ k, key _ k]
  · intro T hT ind av hF
    by_contra hno
    push Not at hno
    refine glue hx h o (hc.mono Set.subset_union_left) hT ind (fun t ht k => av t ht ⟨hT ht, k.1⟩) hF fun v hv n => ?_
    by_cases hb : β v ∈ c
    · exact Or.inl ⟨hb, blk_in o hv⟩
    · right
      by_cases hvT : v ∈ T
      · exact Or.inl hvT
      · exact Or.inr (hno v hv n (fun k => hb k.2) hvT)

/-- The blockers of two different pairs whose vertex sets are at distance one or two are different. -/
theorem blk_ne {v w : V} (hv : v ∈ O) (hw : w ∈ O) (n : v ≠ w) (n' : μ v ≠ w) (hj : (orthGraph x).Adj v w ∨ ∃ k ∈ O, (orthGraph x).Adj v k ∧ (orthGraph x).Adj w k) : β v ≠ β w := by
  intro e
  rcases hj with a | ⟨k, hk, a, b⟩
  · exact n' (mu_spec hx o hv hw a (e ▸ (blk_spec o hw).2))
  · exact square_of_ks hx v k w (β v) n (fun e' => hk (e' ▸ blk_in o hv)) a b.symm (e ▸ (blk_spec o hw).2) (blk_spec o hv).2.symm

/-- The blocker of an axis lies in a base of `R`. -/
theorem blk_covered (i : Fin 3) : ∃ y z, y ∈ R ∧ z ∈ R ∧ Base 𝔾 (β (F i)) y z := by
  obtain ⟨s, y, z, c⟩ := compulsory hx h i
  obtain rfl := nbr o (o.axes i) (subset_reached c.centre.1) c.centre.2
  exact ⟨y, z, (c.reached).1, (c.reached).2, c.base⟩

end

end UnreachedComponent
