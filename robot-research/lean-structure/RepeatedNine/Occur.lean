import RepeatedNine.Bases
import RepeatedNine.Slots
import RepeatedNine.Sources

/-!
# Nine bases on every realised graph (056bp41)

READ THIS.  `nine_of`: rays with the right angles of a graph of the list carry nine bases with `J = 31`, at most 25 on any eight, and `E` as listed, and these bases use all rays.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

theorem sizes : ∀ k < 15, piece 50 (fun _ r _ => Nat.ble r.1 26) k = true := by decide +kernel
theorem size_le (m : Graph) : size m ≤ 26 := Nat.le_of_ble_eq_true (parts (c := 50) (N := 15) (f := fun _ r _ => Nat.ble r.1 26) (by norm_num) (by norm_num) sizes m)

attribute [local irreducible] rowOf in
theorem nine_of {V : Type} {x : V → E} {m : Graph} {q : Fin (size m) → V} (r : RealRays x) (g : IsGraph x m q) : ∃ e : Fin 9 → Fin 3 → V, Nine x e ∧ (contacts x e).card = number m ∧ old e = univ.image q := by
  obtain ⟨g1, g2, g3, ⟨g4, g5⟩, g6, g7⟩ := good m
  let e : Fin 9 → Fin 3 → V := fun i a => q ⟨nn (rowOf m) i a, g1 i a⟩
  have eq : ∀ i j a b, e i a = e j b ↔ nn (rowOf m) i a = nn (rowOf m) j b := fun i j a b => g.inj.eq_iff.trans Fin.ext_iff
  have ang : ∀ i j a b, ⟪x (e i a), x (e j b)⟫_ℝ = 0 ↔ jn (rowOf m) (nn (rowOf m) i a) (nn (rowOf m) j b) = true := fun i j a b => g.angle _ _
  have B : Bases x e :=
    { rays := r
      inj := fun i a b k => by by_contra ab; exact (g2 i a b ab).1 ((eq _ _ _ _).1 k)
      base := fun i a b ab => (ang _ _ _ _).2 (g2 i a b ab).2
      different := fun i j k => by
        by_contra ij
        obtain ⟨a, ha⟩ := g3 i j ij
        have : e i a ∈ StrongLinks.setOf e j := k ▸ mem_image.2 ⟨a, mem_univ _, rfl⟩
        obtain ⟨b, -, hb⟩ := mem_image.1 this
        exact ha b ((eq _ _ _ _).1 hb) }
  have sh : ∀ i j, Share e i j ↔ Sh (rowOf m) i j := fun i j => by unfold Share; simp only [eq]
  have mk : ∀ i j, Marked x e i j ↔ Mk (rowOf m) i j := fun i j => by
    unfold Marked; rw [sh]; simp only [ne_eq, ang, Bool.not_eq_true]
  have mM : ∀ p, p ∈ missList (rowOf m) ↔ p ∈ marks x e := fun p => by
    unfold missList marks; rw [List.mem_filter, mem_pairs, decide_eq_true_eq, mem_filter, mk]; simp
  have nd : (missList (rowOf m)).Nodup := pairs_nodup.filter _
  have m5 : (marks x e).card = 5 := by
    rw [← g4, ← List.toFinset_card_of_nodup nd]; congr 1; ext p; rw [List.mem_toFinset, mM]
  have J : (touching x e).card = 31 := by
    have := touching_card (x := x) (e := e); rw [m5, show Nat.choose 9 2 = 36 from rfl] at this; omega
  have deg : ∀ k, missingAt x e k ≤ 2 := fun k => by
    refine le_trans (le_of_eq ?_) (g5 k)
    rw [← List.toFinset_card_of_nodup (nd.filter _)]; unfold missingAt; congr 1; ext p
    rw [List.mem_toFinset, List.mem_filter, mM, decide_eq_true_eq, mem_filter]
  refine ⟨e, ⟨B, J, fun k => ?_⟩, ?_, ?_⟩
  · have := without_card (x := x) e k; have := deg k; omega
  · -- the number of contacts
    obtain ⟨code, hc⟩ : ∃ code : V → ℕ, ∀ i, code (q i) = i.val := ⟨fun v => if h : ∃ i, q i = v then h.choose.val else 0, fun i => by
      have h : ∃ j, q j = q i := ⟨i, rfl⟩
      simp only [dif_pos h]; exact congrArg Fin.val (g.inj h.choose_spec)⟩
    have he : ∀ i a, code (e i a) = nn (rowOf m) i a := fun i a => hc _
    let f : Sym2 V → ℕ × ℕ := Sym2.lift ⟨fun a b => (min (code a) (code b), max (code a) (code b)), fun a b => by simp only [min_comm, max_comm]⟩
    have hf : ∀ a b, f s(a, b) = (min (code a) (code b), max (code a) (code b)) := fun a b => rfl
    rw [show number m = (rowOf m).2.1 from rfl, ← g6, ← List.toFinset_card_of_nodup (List.nodup_dedup _), ← card_image_of_injOn (s := contacts x e) (f := f)]
    · refine congrArg Finset.card (Finset.ext fun p => ?_)
      refine Iff.trans ?_ ((List.mem_toFinset.trans List.mem_dedup).trans mem_cont).symm
      rw [mem_image]; simp only [mem_contacts]
      constructor
      · rintro ⟨_, ⟨⟨i, j⟩, lt, ns, a, b, rfl, zz⟩, rfl⟩
        exact ⟨(i, j), lt, fun k => ns ((sh _ _).2 k), a, b, (ang _ _ _ _).1 zz, by rw [hf, he, he]⟩
      · rintro ⟨⟨i, j⟩, lt, ns, a, b, zz, rfl⟩
        exact ⟨_, ⟨(i, j), lt, fun k => ns ((sh _ _).1 k), a, b, rfl, (ang _ _ _ _).2 zz⟩, by rw [hf, he, he]⟩
    · intro s hs t ht k
      obtain ⟨⟨i, j⟩, -, -, a, b, rfl, -⟩ := mem_contacts.1 hs
      obtain ⟨⟨i', j'⟩, -, -, a', b', rfl, -⟩ := mem_contacts.1 ht
      rw [hf, hf, he, he, he, he, Prod.mk.injEq] at k
      rw [Sym2.eq_iff, eq, eq, eq, eq]; omega
  · ext v; rw [mem_old, mem_image]
    constructor
    · rintro ⟨i, a, rfl⟩; exact ⟨_, mem_univ _, rfl⟩
    · rintro ⟨i, -, rfl⟩
      obtain ⟨j, a, k⟩ := g7 ⟨i.1, i.2.trans_le (size_le m)⟩ i.2
      exact ⟨j, a, congrArg q (Fin.ext k)⟩

/-- `E` does not depend on the order of the bases. -/
theorem contacts_sub {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V} {g : Fin n → Fin n} (hg : Function.Injective g) : contacts x (fun i => e (g i)) ⊆ contacts x e := fun s hs => by
  obtain ⟨⟨i, j⟩, lt, ns, a, b, rfl, zz⟩ := mem_contacts.1 hs
  rw [mem_contacts]
  rcases lt_or_gt_of_ne (hg.ne lt.ne) with k | k
  · exact ⟨(g i, g j), k, ns, a, b, rfl, zz⟩
  · exact ⟨(g j, g i), k, fun ⟨c, d, h⟩ => ns ⟨d, c, h.symm⟩, b, a, Sym2.eq_swap, by rw [real_inner_comm]; exact zz⟩

theorem contacts_order {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V} {g : Fin n → Fin n} (hg : Function.Injective g) : contacts x (fun i => e (g i)) = contacts x e := by
  refine Subset.antisymm (contacts_sub hg) ?_
  let σ : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  have h : (fun i => (fun i => e (g i)) (σ.symm i)) = e := by funext i; exact congrArg e (σ.apply_symm_apply i)
  have := contacts_sub (x := x) (e := fun i => e (g i)) (g := σ.symm) σ.symm.injective
  rwa [h] at this

end RepeatedNine
