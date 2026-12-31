import SixPaths.Overlap
import SixPaths.Space
import HalfTurn.Main

/-! # Section 4: one choice of matchings moves the axes on all rings P at the same time -/

open scoped InnerProductSpace
open SimpleGraph FrameRings
open TriangleRules hiding cross
open BowTies hiding cross

namespace SixPaths

variable {V : Type} {G : SimpleGraph V} {v : V} {l : V → Fin 3}

/-! ### The maps -/

theorem turnAt_trans (m : V → Frame G → Equiv.Perm (Fin 3)) (u : V) (F F' F'' : Frame G) : turnAt m u F' F'' * turnAt m u F F' = turnAt m u F F'' := by
  simp [turnAt, mul_assoc]

variable {L : Slots G} {lab : Frame G → Equiv.Perm (Fin 3)}

theorem labelMaps_incidence (L : Slots G) (lab : Frame G → Equiv.Perm (Fin 3)) : IsIncidence L (labelMaps L lab) := fun F u _ => by
  simp [labelMaps]

/-- The turn is the translation of the labels that takes the label of the pivot in `F` to its label in `F'`. -/
theorem lab_turnAt (u : V) (F F' : Frame G) (s : Fin 3) :
    lab F' (turnAt (labelMaps L lab) u F F' s) = lab F s + (lab F' (L.place F' u) - lab F (L.place F u)) := by
  have h : labelMaps L lab u F' (turnAt (labelMaps L lab) u F F' s) = labelMaps L lab u F s := by
    unfold turnAt; rw [Equiv.Perm.mul_apply, apply_inv]
  simp only [labelMaps, Equiv.Perm.mul_apply, Equiv.coe_addRight] at h
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at h
  rw [h]; abel

/-- **Labels for the frames exist.** -/
theorem exists_frameLabels (hl : ProperOff G v l) (L : Slots G) : ∃ lab, FrameLabels L v l lab := by
  classical
  have h : ∀ F : Frame G, ∃ e : Equiv.Perm (Fin 3), ∀ u ∈ F, u ≠ v → e (L.place F u) = l u := fun F => by
    let g : Fin 3 → Fin 3 := fun s => if h : ∃ u ∈ F, u ≠ v ∧ L.place F u = s then l h.choose else 0
    have hg : ∀ u ∈ F, u ≠ v → g (L.place F u) = l u := fun u hu n => by
      have h : ∃ w ∈ F, w ≠ v ∧ L.place F w = L.place F u := ⟨u, hu, n, rfl⟩
      have e : g (L.place F u) = l h.choose := by simp only [g]; rw [dite_eq_left h]
      rw [e, L.inj F _ h.choose_spec.1 _ hu h.choose_spec.2.2]
    obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (α := Fin 3) (t := (Finset.univ : Finset (Fin 3))) (by simp)
      (s := {s | ∃ u ∈ F, u ≠ v ∧ L.place F u = s}) (f := g) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        rintro _ ⟨u, hu, n, rfl⟩ _ ⟨w, hw, n', rfl⟩ q
        rw [hg u hu n, hg w hw n'] at q
        by_contra hne
        exact hl u w n n' (F.adj hu hw fun e => hne (by rw [e])) q)
    exact ⟨e.trans (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _), fun u hu n => (he _ ⟨u, hu, n, rfl⟩).trans (hg u hu n)⟩
  choose lab h using h
  exact ⟨lab, h⟩

/-! ### The return along a ring through `v` -/

/-- Going round a ring that starts at `v` adds to every label the change of the label of `v`. -/
theorem lab_around (hL : FrameLabels L v l lab) {n : ℕ} {F : ℕ → Frame G} {c : ℕ → V} (h : IsFrameRing n F c) (c0 : c 0 = v) (s : Fin 3) :
    ∀ m, m < n → lab (F (m + 1)) (around (fun k => turnAt (labelMaps L lab) (c k) (F k) (F (k + 1))) (m + 1) s) =
      lab (F 0) s + (lab (F 1) (L.place (F 1) v) - lab (F 0) (L.place (F 0) v)) := by
  intro m
  induction m with
  | zero => intro _; simp only [around, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; rw [lab_turnAt, c0]
  | succ m ih =>
    intro hm
    rw [around, Equiv.Perm.mul_apply, lab_turnAt, ih (by omega)]
    have n0 : c (m + 1) ≠ v := fun e => by have := h.pivots (m + 1) hm 0 (by omega) (e.trans c0.symm); omega
    rw [hL _ _ (h.pivot _ hm).1 n0, hL _ _ (h.pivot _ hm).2 n0, sub_self, add_zero]

/-- **The return moves all three axes if and only if the two frames at `v` give `v` different labels**; otherwise it is the identity. -/
theorem moves_iff (hL : FrameLabels L v l lab) {n : ℕ} {F : ℕ → Frame G} {c : ℕ → V} (hn : 0 < n) (h : IsFrameRing n F c) (c0 : c 0 = v) :
    (MovesAll (around (fun k => turnAt (labelMaps L lab) (c k) (F k) (F (k + 1))) n) ↔ lab (F 1) (L.place (F 1) v) ≠ lab (F 0) (L.place (F 0) v)) ∧
      (lab (F 1) (L.place (F 1) v) = lab (F 0) (L.place (F 0) v) → around (fun k => turnAt (labelMaps L lab) (c k) (F k) (F (k + 1))) n = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key := fun s => lab_around hL h c0 s m (by omega)
  rw [h.closed] at key
  refine ⟨⟨fun hm e => hm 0 ((lab (F 0)).injective ?_), fun hne s e => hne ?_⟩, fun e => Equiv.ext fun s => (lab (F 0)).injective ?_⟩
  · rw [key, e, sub_self, add_zero]
  · have := key s
    rw [e] at this
    exact sub_eq_zero.1 (left_eq_add.1 this)
  · rw [key, e, sub_self, add_zero]; rfl

/-! ### The frames of a simple ring -/

/-- A frame with two points of a base is this base. -/
theorem frame_eq (hG : NoSquare G) {F : Frame G} {t : Finset V} (ht : t ∈ allBases G) {p q : V} (hne : p ≠ q) (h1 : p ∈ F) (h2 : q ∈ F)
    (h1' : p ∈ t) (h2' : q ∈ t) : F.1 = t := by
  rcases F.2 with h | ⟨h, hn⟩
  · exact hG.common h ht hne h1 h2 h1' h2'
  · obtain ⟨z, hz, z1, z2⟩ := exists_third ht.card_eq.ge p q
    have e : ({p, q} : Set V) ⊆ F.1 := by rintro u (rfl | rfl); exacts [h1, h2]
    obtain ⟨w, hw, o⟩ := hn z
    have : w = p ∨ w = q := by
      by_contra! c
      classical
      have := Finset.card_le_card (show ({p, q, w} : Finset V) ⊆ F.1 by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl; exacts [h1, h2, hw])
      rw [h.card_eq, Finset.card_eq_three.2 ⟨p, q, w, hne, c.1.symm, c.2.symm, rfl⟩] at this
      omega
    rcases this with rfl | rfl
    · exact (o (ht.isClique hz h1' z1)).elim
    · exact (o (ht.isClique hz h2' z2)).elim

/-- **A simple incidence ring has a ring of different frames**: `F (m + 1)` is the frame of the edge `c m, c (m + 1)`. -/
theorem IsSimpleRing.frames {n : ℕ} {c : ℕ → V} (h : IsSimpleRing G n c) :
    ∃ F : ℕ → Frame G, IsFrameRing n F c ∧ ∀ m < n, c m ∈ F (m + 1) ∧ c (m + 1) ∈ F (m + 1) := by
  have n3 := h.1.three
  have ex : ∀ m, ∃ F : Frame G, m < n → c m ∈ F ∧ c (m + 1) ∈ F := fun m => by
    by_cases hm : m < n
    · obtain ⟨F, hF⟩ := exists_frame (h.1.adj m hm); exact ⟨F, fun _ => hF⟩
    · obtain ⟨F, hF⟩ := exists_frame (h.1.adj 0 (by omega)); exact ⟨F, fun h => (hm h).elim⟩
  choose f hf using ex
  -- the frames of different edges are different
  have key : ∀ i j, i < j → j < n → f i ≠ f j := by
    intro i j hij hj e
    obtain ⟨p1, p2⟩ := hf i (by omega)
    obtain ⟨p3, p4⟩ := hf j hj
    rw [← e] at p3 p4
    rcases (f i).2 with t | ⟨t, -⟩
    · have := h.2 i (by omega) j hj _ t p1 p2 p3 p4; omega
    · -- a frame of two points
      have two : ∀ z ∈ f i, z = c i ∨ z = c (i + 1) := fun z hz => by
        by_contra! q
        classical
        have := Finset.card_le_card (show ({c i, c (i + 1), z} : Finset V) ⊆ (f i).1 by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl; exacts [p1, p2, hz])
        rw [t.card_eq, Finset.card_eq_three.2 ⟨_, _, z, (h.1.adj i (by omega)).ne, q.1.symm, q.2.symm, rfl⟩] at this
        omega
      have e1 : j = i + 1 := by
        rcases two _ p3 with q | q
        · have := h.1.inj j hj i (by omega) q; omega
        · exact h.1.inj j hj (i + 1) (by omega) q
      subst e1
      rcases two _ p4 with q | q
      · by_cases l : i + 1 + 1 = n
        · rw [l, h.1.closed] at q
          have := h.1.inj 0 (by omega) i (by omega) q; omega
        · have := h.1.inj (i + 1 + 1) (by omega) i (by omega) q; omega
      · exact (h.1.adj (i + 1) hj).ne q.symm
  have inj : ∀ i < n, ∀ j < n, f i = f j → i = j := fun i hi j hj e => by
    rcases lt_trichotomy i j with q | q | q
    · exact (key i j q hj e).elim
    · exact q
    · exact (key j i q hi e.symm).elim
  refine ⟨fun m => if m = 0 then f (n - 1) else f (m - 1), ⟨?_, fun i hi j hj e => ?_, h.1.inj, fun i hi => ⟨?_, ?_⟩⟩, fun m hm => ?_⟩
  · simp [show n ≠ 0 by omega]
  · by_cases c1 : i = 0 <;> by_cases c2 : j = 0 <;> simp only [c1, c2, ite_true, ite_false] at e ⊢
    · have := inj _ (by omega) _ (by omega) e; omega
    · have := inj _ (by omega) _ (by omega) e; omega
    · have := inj _ (by omega) _ (by omega) e; omega
  · by_cases c1 : i = 0
    · subst c1
      have := (hf (n - 1) (by omega)).2
      rw [show n - 1 + 1 = n by omega, h.1.closed] at this
      simpa using this
    · have := (hf (i - 1) (by omega)).2
      rw [show i - 1 + 1 = i by omega] at this
      simpa [c1] using this
  · simpa using (hf i hi).1
  · simpa using hf m hm

/-- In a base with `v` whose two mates do not have the label `j`, the slot of `v` has the label `j`. -/
theorem FrameLabels.missing (hL : FrameLabels L v l lab) (hl : ProperOff G v l) {F : Frame G} (ht : F.1 ∈ allBases G) (hv : v ∈ F) {j : Fin 3}
    (hj : ∀ w ∈ F, w ≠ v → l w ≠ j) : lab F (L.place F v) = j := by
  obtain ⟨p, q, hp, hq, h1, h2, h3, -⟩ := hl.mates ht hv
  have np : lab F (L.place F v) ≠ l p := fun e => h1 (L.inj F _ hv _ hp ((lab F).injective (e.trans (hL F p hp h1).symm))).symm
  have nq : lab F (L.place F v) ≠ l q := fun e => h2 (L.inj F _ hv _ hq ((lab F).injective (e.trans (hL F q hq h2).symm))).symm
  exact fin3_missing h3 np.symm nq.symm (hj p hp h1) (hj q hq h2)

/-- **The two frames at `v` of a cycle P give `v` different labels**: `j` in the first base, `i` in the last one. -/
theorem PathP.frame_labels {i j : Fin 3} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (H : PathP G v l i j k a b F) (hG : NoSquare G)
    (hl : ProperOff G v l) (hL : FrameLabels L v l lab) {F' : ℕ → Frame G} (h : IsFrameRing (2 * k + 1) F' (cycP v k a b))
    (he : ∀ m < 2 * k + 1, cycP v k a b m ∈ F' (m + 1) ∧ cycP v k a b (m + 1) ∈ F' (m + 1)) :
    (F' 1).1 = F 0 ∧ (F' 0).1 = F k ∧ lab (F' 1) (L.place (F' 1) v) = j ∧ lab (F' 0) (L.place (F' 0) v) = i := by
  have pp := H.pos
  have a0 := H.inA 0 pp
  have b0 := H.inB (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at b0
  have h1 := he 0 (by omega)
  rw [cycP_zero, show 0 + 1 = 2 * 0 + 1 by rfl, cycP_a pp] at h1
  have h2 := he (2 * k) (by omega)
  rw [h.closed, cycP_end] at h2
  have h2' := h2.1
  rw [show 2 * k = 2 * (k - 1) + 2 by omega, cycP_b (by omega)] at h2'
  have e1 : (F' 1).1 = F 0 := frame_eq hG (H.base 0 (by omega)) a0.1.1.symm h1.1 h1.2 (H.start_mem hl) a0.2
  have e0 : (F' 0).1 = F k := frame_eq hG (H.base k le_rfl) b0.1.1.symm h2.2 h2' (H.stop_mem hl) b0.2
  refine ⟨e1, e0, hL.missing hl (e1 ▸ H.base 0 (by omega)) h1.1 fun w hw n e => ?_, hL.missing hl (e0 ▸ H.base k le_rfl) h2.2 fun w hw n e => ?_⟩
  · exact H.first w (e1 ▸ hw) ⟨n, e⟩
  · exact H.last w (e0 ▸ hw) ⟨n, e⟩

/-- **Section 4.**  `x` a system of rays, `l` a proper labelling with three labels of all rays but `v`, `L` three axes for each frame, `lab` labels
for the slots of all frames.  The one family of matchings `labelMaps` moves all three axes around **every** cycle `P`, for every pair of
labels and every choice of the path; each such ring turns by more than 180 degrees in total, by less than 90 degrees at each ray. -/
theorem transport {x : V → E} (hx : IsRays x) (hl : ProperOff (orthGraph x) v l) (L : Axes x) {lab : Frame (orthGraph x) → Equiv.Perm (Fin 3)}
    (hL : FrameLabels L.toSlots v l lab) {i j : Fin 3} (hij : i ≠ j) {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (H : PathP (orthGraph x) v l i j k a b F) :
    ∃ F', IsFrameRing (2 * k + 1) F' (cycP v k a b) ∧ (F' 1).1 = F 0 ∧ (F' 0).1 = F k ∧
      let β := fun q => turnAt (labelMaps L.toSlots lab) (cycP v k a b q) (F' q) (F' (q + 1))
      IsRing L.toSlots (2 * k + 1) F' (cycP v k a b) β ∧ Real.pi < L.total (2 * k + 1) F' β ∧
        ∀ q < 2 * k + 1, L.turn (F' q) (F' (q + 1)) (β q) < Real.pi / 2 := by
  have hG := noSquare hx
  obtain ⟨F', h, he⟩ := IsSimpleRing.frames (H.ring hG hl hij)
  obtain ⟨e1, e0, l1, l0⟩ := H.frame_labels hG hl hL h he
  have R : IsRing L.toSlots (2 * k + 1) F' (cycP v k a b) fun q => turnAt (labelMaps L.toSlots lab) (cycP v k a b q) (F' q) (F' (q + 1)) := by
    refine ⟨h.closed, h.different, h.pivot, fun q hq => ?_, (moves_iff hL (by omega) h cycP_zero).1.2 (by rw [l1, l0]; exact hij.symm)⟩
    unfold turnAt
    rw [Equiv.Perm.mul_apply, labelMaps_incidence L.toSlots lab _ _ (h.pivot q hq).1, Equiv.Perm.inv_eq_iff_eq,
      labelMaps_incidence L.toSlots lab _ _ (h.pivot q hq).2]
  exact ⟨F', h, e1, e0, R, HalfTurn.ring_half hx R, fun q hq => R.turn_lt hx hq⟩

end SixPaths
