import CommonVertex.Main
import RigidFifteen.Disjoint

/-! # 049zzo: twenty-one rays with a failure of at most fifteen -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace CommonVertex

variable {X H D A B : Finset Ray}

theorem CV_apart : CV.Pairwise fun v w => OneCopy.cross v w ≠ zero3 := by decide +kernel

theorem exterior13 {U : E ≃ₗᵢ[ℝ] E} {r : Ray} (hr : r ∉ copy U) : degree (copy U) r ≤ 2 ∧ (degree (copy U) r = 2 ↔ r ∈ rays U CV) := by
  have two : r ∈ rays U CV → degree (copy U) r = 2 := fun h => by
    obtain ⟨b, hb, f, hf, fb, -, k⟩ := C_two h
    have : (copy U).filter (fun q => Orth rep r q) = {b, f} := by
      ext q
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact (k q h1).1 h2
      · intro h
        have hq : q ∈ copy U := by rcases h with rfl | rfl; exacts [body_copy hb, hf]
        exact ⟨hq, (k q hq).2 h⟩
    unfold SmallestTwoFailures.degree
    have ne : b ≠ f := by rintro rfl; exact fb hb
    rw [this, Finset.card_pair ne]
  have one : 2 ≤ degree (copy U) r → r ∈ rays U CV := fun h => by
    obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (show 1 < ((copy U).filter fun q => Orth rep r q).card from h)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
    exact two_old_C hr h1 h3 pq h2 h4
  refine ⟨?_, fun h => one h.ge, two⟩
  by_contra k
  have := two (one (by omega))
  omega

theorem exterior15 {t : ℝ} (ht : RigidFifteen.IsRoot t) (h : RigidFifteen.IsCopy (RigidFifteen.part rep D) (RigidFifteen.fifteen t)) {r : Ray} (hr : r ∉ D) : degree D r ≤ 2 := by
  -- the fifteen rays inside `D` and `r`
  have hy := real_part (insert r D)
  obtain ⟨U, f, A⟩ := RigidFifteen.at_of_copy (P := RigidFifteen.PB t) (by norm_num) hy RigidFifteen.PB_fifteen (copy_lift (Finset.subset_insert r D) h)
  have name : ∀ q ∈ D, ∃ i < 15, (f i).1 = q := fun q hq => by
    obtain ⟨i, hi, e⟩ := A.surj ⟨q, Finset.mem_insert_of_mem hq⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
    exact ⟨i, hi, congrArg Subtype.val e⟩
  by_contra k
  obtain ⟨p, q, s, hp, hq, hs, pq, ps, qs⟩ := Finset.two_lt_card_iff.1 (show 2 < (D.filter fun q => Orth rep r q).card by unfold SmallestTwoFailures.degree at k; omega)
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
  obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
  obtain ⟨i, hi, rfl⟩ := name p p1
  obtain ⟨j, hj, rfl⟩ := name q q1
  obtain ⟨l, hl, rfl⟩ := name s s1
  exact A.two (RigidFifteen.sysB ht) hy (w := ⟨r, Finset.mem_insert_self _ _⟩) (fun h => hr (Finset.mem_filter.1 h).2) hi hj hl (fun e => pq (by rw [e])) (fun e => ps (by rw [e])) (fun e => qs (by rw [e])) p2 q2 s2

theorem exterior : Exterior := ⟨fun _ _ h => exterior13 h, fun _ => ⟨card_rays good_CV CV_apart, fun _ h _ h' => C_apart h h'⟩, fun _ ht _ h _ hr => exterior15 ht h hr⟩

theorem least_list : LeastList := fun k M Γ _ _ _ _ P l => by
  obtain ⟨⟨g, σ, hσ⟩, mn⟩ := Finite.exists_min fun x : Γ × P => toLex fun i => x.1 • l (x.2.1 i)
  -- no image is smaller at its first difference
  have no : ∀ (h : Γ) (τ : P) (r : Fin k), (∀ s < r, h • g • l (σ (τ.1 s)) = g • l (σ s)) → g • l (σ r) ≤ h • g • l (σ (τ.1 r)) := fun h τ r e => by
    by_contra lt
    refine absurd (mn (h * g, ⟨σ, hσ⟩ * τ)) (not_le.2 ⟨r, fun s hs => ?_, ?_⟩)
    · show (h * g) • l (σ (τ.1 s)) = g • l (σ s); rw [mul_smul]; exact e s hs
    · show (h * g) • l (σ (τ.1 r)) < g • l (σ r); rw [mul_smul]; exact not_le.1 lt
  refine ⟨g, σ, hσ, fun i => g • l (σ i), fun _ => rfl, fun r h e => no h 1 r e, fun i j ij hs => ?_⟩
  have := no 1 ⟨_, hs⟩ i fun s hs => by
    show (1 : Γ) • g • l (σ (Equiv.swap i j s)) = _
    rw [one_smul, Equiv.swap_apply_of_ne_of_ne hs.ne (hs.trans ij).ne]
  change g • l (σ i) ≤ (1 : Γ) • g • l (σ (Equiv.swap i j i)) at this
  rwa [one_smul, Equiv.swap_apply_left] at this

theorem small_twenty_one (I : Inputs) (S : SearchTwentyOne) : SmallTwentyOne := fun X hX A hA fA cA => by
  have one : OneDeletion X := by
    by_contra k
    obtain ⟨H, hH, h⟩ := exists_least k
    have big : 20 < H.card := by by_contra n; exact h.bad (twenty I H (by omega))
    have e : H = X := Finset.eq_of_subset_of_card_le hH (by omega)
    subst e
    obtain ⟨D, s⟩ := exists_smallest h.failure
    obtain ⟨t, ht⟩ := RigidFifteen.exists_root
    have ext := extends_ H D h s
    have out : ∀ {r}, r ∈ H \ D → r ∉ D := fun h => (Finset.mem_sdiff.1 h).2
    rcases small_cases I.enumeration ht s.minimal ((s.least A hA fA).trans cA) with ⟨U, rfl⟩ | c
    · exact S.1 U H ext (fun r hr => (exterior13 (out hr)).1) (fun r hr r' hr' h1 h2 => C_apart ((exterior13 (out hr)).2.1 h1) ((exterior13 (out hr')).2.1 h2)) (by omega)
    · exact S.2 t ht D H c ext (fun r hr => exterior15 ht c (out hr)) (by omega)
  obtain ⟨v, -, h⟩ := (shared_ray X).1 one ⟨A, hA, fA⟩
  exact ⟨one, v, h A hA fA, h⟩

end CommonVertex
