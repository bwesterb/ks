import AnyDeletion.Many

/-!
# A single blocker of the deleted ray: no sign is lost (064k section 1)
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {S : Set V} {v s : V} {L : Subfield ℝ} {f : Fin 3 → E}

/-- A single blocker `s` of `v` is a middle: `a·b = (a·s)(s·b)` for two further rays of `S`. -/
theorem middle_single (hx : IsKS x) (d : DeletionColouring (orthGraph x) S v) (hs : ∀ a, a ∈ blockers (orthGraph x) S v ↔ a = s) : ∃ a b, Middle x S s a b := by
  classical
  have sq := square_of_ks hx
  obtain ⟨sS, vs⟩ := (hs s).2 rfl
  have good : ∃ y z, Base (orthGraph x) s y z ∧ (∃ a ∈ S, a ≠ s ∧ (orthGraph x).Adj y a) ∧ ∃ a ∈ S, a ≠ s ∧ (orthGraph x).Adj z a := by
    by_contra hcon
    push Not at hcon
    let r : V → V → Prop := WellOrderingRel
    let Bl : V → Prop := fun y => ∃ a ∈ S, a ≠ s ∧ (orthGraph x).Adj y a
    let M : Set V := {m | ∃ m', Base (orthGraph x) s m m' ∧ m' ≠ v ∧ ¬Bl m ∧ (¬Bl m' → r m m')}
    have MM : ∀ m ∈ M, ∀ l ∈ M, ¬(orthGraph x).Adj m l := by
      rintro m ⟨m', hm, -, fm, rm⟩ l ⟨l', hl, -, fl, rl⟩ a
      have e1 : m' = l := apex sq hm.1 hm.2.1.symm hm.2.2.symm hl.1.symm a.symm
      have e2 : l' = m := apex sq hl.1 hl.2.1.symm hl.2.2.symm hm.1.symm a
      subst e1; subst e2
      exact asymm_of r (rm fl) (rl fm)
    have Mv : ∀ m ∈ M, ¬(orthGraph x).Adj v m := by
      rintro m ⟨m', hm, mv, -⟩ a
      exact mv (apex sq hm.1 hm.2.1.symm hm.2.2.symm vs a)
    obtain ⟨p, q, t, hb, hp, hq, ht⟩ := noColouring_of_ks hx {t | t = v ∨ (t ∈ S ∧ t ≠ s) ∨ t ∈ M} (by
      have vS : ∀ a ∈ S, a ≠ s → ¬(orthGraph x).Adj v a := fun a ha n k => n ((hs a).1 ⟨ha, k⟩)
      have MS : ∀ m ∈ M, ∀ a ∈ S, a ≠ s → ¬(orthGraph x).Adj m a := by rintro m ⟨m', -, -, fm, -⟩ a ha n k; exact fm ⟨a, ha, n, k⟩
      rintro a (rfl | ⟨ha, na⟩ | ha) b (rfl | ⟨hb, nb⟩ | hb) k
      exacts [k.ne rfl, vS b hb nb k, Mv _ hb k, vS a ha na k.symm, d.indep a ha b hb k, MS _ hb _ ha na k.symm, Mv _ ha k.symm, MS _ ha _ hb nb k, MM _ ha _ hb k])
    have key : ∀ {t y z}, Base (orthGraph x) t y z → t ∉ {t | t = v ∨ (t ∈ S ∧ t ≠ s) ∨ t ∈ M} → y ∉ {t | t = v ∨ (t ∈ S ∧ t ≠ s) ∨ t ∈ M} → z ∉ {t | t = v ∨ (t ∈ S ∧ t ≠ s) ∨ t ∈ M} → t ∉ S :=
      fun {t y z} hb ht hy hz tS => by
        obtain rfl : t = s := by by_contra n; exact ht (Or.inr (Or.inl ⟨tS, n⟩))
        have yv : y ≠ v := fun e => hy (Or.inl e)
        have zv : z ≠ v := fun e => hz (Or.inl e)
        by_cases fy : Bl y
        · have fz : ¬Bl z := fun ⟨a, ha, n, k⟩ => hcon y z hb fy a ha n k
          exact hz (Or.inr (Or.inr ⟨y, Base.swap hb, yv, fz, fun n => absurd fy n⟩))
        by_cases fz : Bl z
        · exact hy (Or.inr (Or.inr ⟨z, hb, zv, fy, fun n => absurd fz n⟩))
        rcases trichotomous_of r y z with q | q | q
        · exact hy (Or.inr (Or.inr ⟨z, hb, zv, fy, fun _ => q⟩))
        · exact hb.2.2.ne q
        · exact hz (Or.inr (Or.inr ⟨y, Base.swap hb, yv, fz, fun _ => q⟩))
    rcases d.met p q t hb (fun e => hp (Or.inl e)) (fun e => hq (Or.inl e)) (fun e => ht (Or.inl e)) with m | m | m
    · exact key hb hp hq ht m
    · exact key (Base.rot hb) hq hp ht m
    · exact key (⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ : Base (orthGraph x) t p q) ht hp hq m
  obtain ⟨y, z, hb, ⟨a, ha, as, ya⟩, b, hb', bs, zb⟩ := good
  exact ⟨a, b, middle_of_base hx d.indep hb sS ha hb' as bs ya zb⟩

/-- **A single blocker of `v`**: `S` cannot lie in the three coordinate planes of a frame (the argument of 064i with both signs in one plane, `SignField.no_planes_single`, for any number of
missed bases). -/
theorem no_planes_v (hx : IsKS x) (d : DeletionColouring (orthGraph x) S v) (hs : ∀ a, a ∈ blockers (orthGraph x) S v ↔ a = s)
    (hf : Orthonormal ℝ f) (hp : ∀ v ∈ S, ∃ i, Side (coord x f v) i) : False := by
  have sq := square_of_ks hx
  -- any octant misses a base through `v`, so `v` is on an axis
  have miss : ∀ {f'}, Flip f f' → ¬Pos (coord x f' v) := fun {f'} fl pv => by
    obtain ⟨p, q, r, hb, ⟨np, nq, nr⟩, ns⟩ := octant_misses hx (fl.orthonormal hf)
    have out : ∀ w, (w = p ∨ w = q ∨ w = r) → w ∉ S := fun w hw hS => by
      obtain ⟨m, hm⟩ := hp w hS; exact ns w hw m (fl.side w m hm)
    rcases d.met p q r hb (fun e => np (e ▸ pv)) (fun e => nq (e ▸ pv)) (fun e => nr (e ▸ pv)) with k | k | k
    exacts [out p (Or.inl rfl) k, out q (Or.inr (Or.inl rfl)) k, out r (Or.inr (Or.inr rfl)) k]
  obtain ⟨m, ax⟩ : ∃ m, OnAxis (coord x f v) m := by
    obtain ⟨f', fl, nn⟩ := exists_flip x f v
    obtain ⟨m, hm⟩ := onAxis_of nn (miss fl)
    exact ⟨m, fun n hn => (fl.zero _ n).1 (hm n hn)⟩
  obtain ⟨sS, sF⟩ := (hs s).2 rfl
  have s0 : coord x f s m = 0 := (ax.adj hx hf s).1 sF.2
  have ss : Side (coord x f s) m := by
    obtain ⟨n, hn⟩ := hp s sS
    by_cases e : m = n
    · exact e ▸ hn
    · exact absurd s0 (hn.2 m e)
  obtain ⟨f', fl, sout⟩ := exists_flip_out ss
  have hf' := fl.orthonormal hf
  have ax' : OnAxis (coord x f' v) m := fun n hn => (fl.zero _ n).2 (ax n hn)
  -- the octant without the plane `m`, and the axis `v`
  let C : Set V := {w | Pos (coord x f' w) ∧ coord x f' w m ≠ 0} ∪ {v}
  obtain ⟨p, q, r, hb, np, nq, nr⟩ := noColouring_of_ks hx C (by
    rintro a (ha | rfl) b (hb | rfl) k
    · exact ha.1.oblique hb.1 (by rw [← dot hf']; exact k.2)
    · exact ha.2 ((ax'.adj hx hf' a).1 k.symm.2)
    · exact hb.2 ((ax'.adj hx hf' b).1 k.2)
    · exact k.1 rfl)
  have inplane : ∀ w, w ∉ C → Pos (coord x f' w) → Side (coord x f' w) m := fun w nw pw => by
    have z : coord x f' w m = 0 := by by_contra z; exact nw (Or.inl ⟨pw, z⟩)
    rcases side_or_axis z with k | ⟨l, -, hl⟩
    · exact k
    · obtain ⟨⟨a, b, ab, ha, hb⟩, -⟩ := pw
      have ea : a = l := by by_contra c; exact ha (hl a c)
      have eb : b = l := by by_contra c; exact hb (hl b c)
      exact absurd (ea.trans eb.symm) ab
  have go : ∀ {k p q : V}, Base (orthGraph x) k p q → k ∈ S → k ∉ C → p ∉ C → q ∉ C → False := fun {k p q} hb kS nk np nq => by
    obtain ⟨n, hn⟩ := hp k kS
    have hn' := fl.side k n hn
    have fin : ∀ {p q : V}, Base (orthGraph x) k p q → p ∉ C → q ∉ C → Pos (coord x f' p) → False := fun {p q} hb np nq pp => by
      have sp := inplane p np pp
      have e : n = m := hn'.same sp (by rw [← dot hf']; exact hb.1.2)
      subst e
      have a1 : (orthGraph x).Adj v k := ⟨fun e => d.out (e ▸ kS), (ax'.adj hx hf' k).2 hn'.1⟩
      have a2 : (orthGraph x).Adj v p := ⟨fun e => np (Or.inr e.symm), (ax'.adj hx hf' p).2 sp.1⟩
      exact sq v k q p (fun e => nq (Or.inr e.symm)) hb.1.ne a1 hb.2.1 hb.2.2.symm a2.symm
    rcases base_hit hx hf' hb hn' with c | c | c
    · have e : k = s := (hs k).1 ⟨kS, fun e => d.out (e ▸ kS), (ax'.adj hx hf' k).2 (inplane k nk c).1⟩
      exact sout (e ▸ c)
    · exact fin hb np nq c
    · exact fin (Base.swap hb) nq np c
  rcases d.met p q r hb (fun e => np (Or.inr e)) (fun e => nq (Or.inr e)) (fun e => nr (Or.inr e)) with k | k | k
  · exact go hb k np nq nr
  · exact go (Base.rot hb) k nq np nr
  · exact go (⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ : Base (orthGraph x) r p q) k nr np nq

end AnyDeletion
