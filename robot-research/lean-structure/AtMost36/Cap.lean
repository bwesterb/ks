import AtMost36.Ends
import AtMost36.Table
import EndpointCaps.Rows

/-!
# A price certificate with whole bases (own argument, not in the text)

031 bounds the value of each ray separately.  Here the values of the three rays of a base are bounded together, with
what is known about a base as a whole: two bases have at most one right angle between them, and none that is extra if
some third base meets both.  A shared ray divides its value over its two bases.  The rest is as in 031.  Everything
that depends on the line is checked by the kernel.
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open EndpointCaps (between between_le Lo NL thr kind ends valueAt)
open SharedWinner (basesAt)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- No extra pair between two bases that both meet a third one, or that meet each other. -/
theorem between_zero (hN : NoSquare G) {s t u : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (hu : u ∈ bases G)
    {a b : V} (as : a ∈ s) (au : a ∈ u) (bt : b ∈ t) (bu : b ∈ u) : between G s t = 0 := by
  have e : ∀ v ∈ s, ∀ w ∈ t, ¬Partner G v w := by
    intro v vs w wt hp
    have hvt : v ∉ t := fun h => (partner_iff.1 hp).2 ⟨t, ht, h, wt⟩
    have hws : w ∉ s := fun h => (partner_iff.1 hp).2 ⟨s, hs, vs, h⟩
    by_cases hab : a = b
    · subst hab
      have va : v ≠ a := fun h => hvt (h ▸ bt)
      have wa : w ≠ a := fun h => hws (h ▸ as)
      exact hp.2 ⟨a, adj_of hs vs as va, adj_of ht wt bt wa⟩
    have ab := adj_of hu au bu hab
    by_cases hva : v = a
    · subst hva
      by_cases hwb : w = b
      · subst hwb; exact (partner_iff.1 hp).2 ⟨u, hu, au, bu⟩
      · exact hvt (mem_of_two hN ht wt bt hwb hp.1 ab)
    · by_cases hwb : w = b
      · subst hwb
        exact hws (mem_of_two hN hs vs as hva hp.1.symm ab.symm)
      · exact hN v b w a (fun h => hvt (h ▸ bt)) (fun h => hws (h ▸ as)) hp.1 (adj_of hs vs as hva)
          (adj_of ht bt wt (Ne.symm hwb)) ab.symm
  unfold between
  exact Finset.sum_eq_zero fun v hv => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w hw hwt =>
    e v hv w hwt (by simpa [partners] using hw))

theorem sum_thr (s : Finset V) (B : Finset (Finset V)) :
    ∑ v ∈ s, ∑ u ∈ partners G v, thr B u = ∑ t ∈ B, between G s t := by
  unfold thr between
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := B) (t := s)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Finset.sum_comm

theorem thr_NL_sum (hN : NoSquare G) (hf : EndPrices.Flat G) (v : V) :
    ∑ u ∈ partners G v, thr (NL G) u = 2 * ends G 0 v + ends G 1 v := by
  unfold ends
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [EndpointCaps.thr_NL hN hf]
  have := EndpointCaps.kind_lt (G := G) u
  interval_cases kind G u <;> simp

end

theorem ray_mem (i j : ℕ) {p : ℕ} (hp : p < 3) : ray i j p ∈ bs i j := by
  unfold bs; interval_cases p <;> simp

theorem mem_bs {i j : ℕ} {v : Fin 29} (h : v ∈ bs i j) : ∃ p < 3, ray i j p = v := by
  simp only [bs, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  exacts [⟨0, by norm_num, h.symm⟩, ⟨1, by norm_num, h.symm⟩, ⟨2, by norm_num, h.symm⟩]

theorem triples_eq {i : ℕ} (hi : i < 7) :
    FlatFits.triples 29 (EndpointCaps.lines.getD i []) = (Finset.range 11).image (bs i) := by
  have hl := lines_len i hi
  ext t
  unfold FlatFits.triples
  rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    refine ⟨j, Finset.mem_range.2 (hl ▸ hj), ?_⟩
    unfold bs ray
    rw [List.getD_eq_getElem _ _ hj]; rfl
  · rintro ⟨j, hj, rfl⟩
    have hj : j < (EndpointCaps.lines.getD i []).length := hl ▸ Finset.mem_range.1 hj
    refine ⟨_, List.getElem_mem hj, ?_⟩
    unfold bs ray
    rw [List.getD_eq_getElem _ _ hj]; rfl

theorem bs_inj {i : ℕ} (hi : i < 7) : Set.InjOn (bs i) (Finset.range 11 : Set ℕ) := by
  intro j hj j' hj' e
  by_contra hne
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1 (bs_ne i hi j (by simpa using hj) j' (by simpa using hj') hne)
  obtain ⟨h0, h1, h2⟩ := of_decide_eq_true h
  have hp := List.mem_range.1 hp
  have : ray i j p ∈ bs i j' := e ▸ ray_mem i j hp
  simp only [bs, Finset.mem_insert, Finset.mem_singleton] at this
  tauto

/-- The three rays of a base. -/
theorem sum_bs {M : Type*} [AddCommMonoid M] {i j : ℕ} (hi : i < 7) (hj : j < 11) (f : Fin 29 → M) :
    ∑ v ∈ bs i j, f v = f (ray i j 0) + (f (ray i j 1) + f (ray i j 2)) := by
  obtain ⟨h1, h2, h3⟩ := rays_ne i hi j hj
  unfold bs
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3]

theorem list_sum_filter {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (g : α → ℤ) :
    ((l.filter fun a => P a).map g).sum = (l.map fun a => if P a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

theorem list_range_sum (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := rfl

theorem list_sum_product (l l' : List ℕ) (g : ℕ × ℕ → ℤ) :
    ((l.product l').map g).sum = (l.map fun a => (l'.map fun b => g (a, b)).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show (a :: l).product l' = l'.map (Prod.mk a) ++ l.product l' from rfl, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]; rfl

/-- Sums over the places of `v`. -/
theorem sum_places {i : ℕ} (hi : i < 7) (v : Fin 29) (F : ℕ → ℤ) :
    ((places i v).map fun a => F a.1).sum = ∑ j ∈ Finset.range 11, if v ∈ bs i j then F j else 0 := by
  unfold places
  rw [list_sum_filter, list_sum_product, list_range_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2, h3⟩ := rays_ne i hi j (Finset.mem_range.1 hj)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, bs, Finset.mem_insert, Finset.mem_singleton]
  by_cases a : ray i j 0 = v
  · subst a; simp [h1, h2, h1.symm, h2.symm]
  · by_cases b : ray i j 1 = v
    · subst b; simp [h1, h3, h1.symm, h3.symm]
    · by_cases c : ray i j 2 = v
      · subst c; simp [h2, h3, h2.symm, h3.symm]
      · simp [a, b, c, Ne.symm a, Ne.symm b, Ne.symm c]

/-! ### The numbers of the graph are the numbers of the line -/

section
variable {G : SimpleGraph (Fin 29)} {i : ℕ}

theorem sum_bases (hi : i < 7) (hb : bases G = (Finset.range 11).image (bs i)) {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin 29) → M) : ∑ t ∈ bases G, f t = ∑ j ∈ Finset.range 11, f (bs i j) := by
  rw [hb, Finset.sum_image (bs_inj hi)]

theorem sum_at (hi : i < 7) (hb : bases G = (Finset.range 11).image (bs i)) (v : Fin 29)
    (f : Finset (Fin 29) → ℤ) : ∑ t ∈ basesAt (bases G) v, f t = ((places i v).map fun a => f (bs i a.1)).sum := by
  rw [sum_places hi v fun j => f (bs i j)]
  unfold SharedWinner.basesAt
  rw [Finset.sum_filter, sum_bases hi hb]
  exact Finset.sum_congr rfl fun _ _ => by congr

theorem numBases_len (hi : i < 7) (hb : bases G = (Finset.range 11).image (bs i)) (v : Fin 29) :
    numBases G v = (places i v).length := by
  have := sum_at hi hb v fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
  unfold numBases
  exact_mod_cast this

theorem shared_len (hf : EndPrices.Flat G) (hi : i < 7) (hb : bases G = (Finset.range 11).image (bs i)) (v : Fin 29) :
    IsShared G v ↔ (places i v).length = 2 := by
  rw [← numBases_len hi hb, numBases_eq hf]
  split_ifs with h <;> simp [h]

theorem dd_dn (hf : EndPrices.Flat G) (hi : i < 7) (hb : bases G = (Finset.range 11).image (bs i)) {j : ℕ}
    (hj : j < 11) : dd G (bs i j) = dn i j := by
  unfold dd dn
  rw [Finset.card_filter, sum_bs hi hj]
  simp only [shared_len hf hi hb, List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  by_cases a : (places i (ray i j 0)).length = 2 <;> by_cases b : (places i (ray i j 1)).length = 2 <;>
    by_cases c : (places i (ray i j 2)).length = 2 <;> simp [a, b, c]

theorem places_mem {v : Fin 29} {a : ℕ × ℕ} (h : a ∈ places i v) : a.1 < 11 ∧ a.2 < 3 ∧ ray i a.1 a.2 = v := by
  unfold places at h
  rw [List.mem_filter] at h
  have h1 := List.mem_product.1 h.1
  exact ⟨List.mem_range.1 h1.1, List.mem_range.1 h1.2, of_decide_eq_true h.2⟩

theorem zz_zn (hN : NoSquare G) (hf : EndPrices.Flat G) (hi : i < 7)
    (hb : bases G = (Finset.range 11).image (bs i)) (v : Fin 29) : zz G v = zn i v := by
  have h := zz_sum hN v
  have h2 := sum_at hi hb v fun t => (dd G t : ℤ)
  rw [← Nat.cast_sum, ← h] at h2
  have h3 : ((places i v).map fun a => ((dd G (bs i a.1) : ℕ) : ℤ)).sum = (((places i v).map fun a => dn i a.1).sum : ℕ) := by
    rw [List.map_congr_left fun a ha => by rw [dd_dn hf hi hb (places_mem ha).1]]
    induction places i v with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [h3, numBases_len hi hb] at h2
  have h2 : zz G v + (if IsShared G v then (places i v).length else 0) = ((places i v).map fun a => dn i a.1).sum := by
    exact_mod_cast h2
  unfold zn
  simp only [shared_len hf hi hb] at h2
  split_ifs at h2 ⊢ <;> omega

theorem kind_kn (hN : NoSquare G) (hf : EndPrices.Flat G) (hi : i < 7)
    (hb : bases G = (Finset.range 11).image (bs i)) (v : Fin 29) : kind G v = kn i v := by
  unfold EndpointCaps.kind kn
  rw [zz_zn hN hf hi hb]
  simp only [shared_len hf hi hb]

/-- What two bases can share. -/
theorem between_near (hN : NoSquare G) (hb : bases G = (Finset.range 11).image (bs i)) {j j' : ℕ} (hj : j < 11)
    (hj' : j' < 11) : between G (bs i j) (bs i j') ≤ if near i j j' = false then 1 else 0 := by
  have mem : ∀ j < 11, bs i j ∈ bases G := fun j hj => hb ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
  split_ifs with h
  · refine (between_le hN (mem j hj) (mem j' hj')).trans ?_
    split_ifs <;> norm_num
  · rw [Bool.not_eq_false] at h
    unfold near at h
    simp only [List.any_eq_true, Bool.and_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨u, hu, ⟨p, hp, p', hp', e⟩, q, hq, q', hq', e'⟩ := h
    exact (between_zero hN (mem j hj) (mem j' hj') (mem u hu) (ray_mem i j hp) (e ▸ ray_mem i u hp')
      (ray_mem i j' hq) (e' ▸ ray_mem i u hq')).le

theorem length_filter_range (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((List.range n).filter fun j => P j).length = ∑ j ∈ Finset.range n, if P j then 1 else 0 := by
  rw [← Finset.card_filter]; rfl

theorem loose_ends (hN : NoSquare G) (hf : EndPrices.Flat G) (hi : i < 7)
    (hb : bases G = (Finset.range 11).image (bs i)) {j : ℕ} (hj : j < 11) :
    ∑ v ∈ bs i j, ends G 2 v ≤ ((List.range 11).filter fun j' => dn i j' = 0 ∧ near i j j' = false).length := by
  rw [Finset.sum_congr rfl fun v _ => (EndpointCaps.ends_two hN hf v).symm, sum_thr]
  unfold EndpointCaps.Lo
  rw [Finset.sum_filter, sum_bases hi hb, length_filter_range]
  refine Finset.sum_le_sum fun j' hj' => ?_
  have hj' := Finset.mem_range.1 hj'
  have := between_near hN hb hj hj'
  rw [dd_dn hf hi hb hj']
  by_cases h : dn i j' = 0 <;> simp only [h, true_and, false_and, if_true, if_false, le_refl]
  exact this

theorem other_ends (hN : NoSquare G) (hf : EndPrices.Flat G) (hi : i < 7)
    (hb : bases G = (Finset.range 11).image (bs i)) {j : ℕ} (hj : j < 11) :
    ∑ v ∈ bs i j, (2 * ends G 0 v + ends G 1 v) ≤
      ((List.range 11).filter fun j' => dn i j' ≠ 0 ∧ near i j j' = false).length := by
  rw [Finset.sum_congr rfl fun v _ => (thr_NL_sum hN hf v).symm, sum_thr]
  unfold EndpointCaps.NL
  rw [Finset.sum_filter, sum_bases hi hb, length_filter_range]
  refine Finset.sum_le_sum fun j' hj' => ?_
  have hj' := Finset.mem_range.1 hj'
  have := between_near hN hb hj hj'
  rw [dd_dn hf hi hb hj']
  by_cases h : dn i j' = 0 <;> simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, if_true, if_false, le_refl]
  exact this

theorem need_need3 {a b c : Fin 29} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    need G {a, b, c} = need3 (side G {a, b, c} a) (side G {a, b, c} b) (side G {a, b, c} c) := by
  unfold need need3
  have : ({v ∈ ({a, b, c} : Finset (Fin 29)) | side G {a, b, c} v ≤ 1} : Finset (Fin 29)).card =
      (if side G {a, b, c} a ≤ 1 then 1 else 0) + ((if side G {a, b, c} b ≤ 1 then 1 else 0) +
        if side G {a, b, c} c ≤ 1 then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc]
  rw [this]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  generalize side G {a, b, c} a = x
  generalize side G {a, b, c} b = y
  generalize side G {a, b, c} c = z
  split_ifs <;> first | rfl | omega

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hn
  rw [Nat.ble_eq_true_of_le (not_lt.1 hn)] at h; exact absurd h (by simp)

/-- **Soundness of the certificates.** -/
theorem cap_sound (hf : EndPrices.Flat G) (hi : i < 7)
    (hD : bases G = FlatFits.triples 29 (EndpointCaps.lines.getD i [])) (hR : Rules G) (X : Data) (hX : X.Fits i)
    (one : Fin 29 → ℕ → Bool) (h1 : ∀ v, one v (qq G v) = true) (hF : X.Full i one) (ex : Extra)
    (hx : ∀ j < 11, ex (X.cl.getD j 0) (qq G (ray i j 0)) (qq G (ray i j 1)) (qq G (ray i j 2))
      (mm G (ray i j 0)) (mm G (ray i j 1)) (mm G (ray i j 2)) = true)
    (hc : ∀ j < 11, X.checkBase ex (X.cl.getD j 0) = true) : 2 * X.R.h * numExtra G ≤ X.total i := by
  have hb := hD.trans (triples_eq hi)
  have hN := hR.square
  obtain ⟨hOk, hβ, hδ, hX⟩ := hX
  have h11 : (bases G).card = 11 := by rw [hb, Finset.card_image_of_injOn (bs_inj hi), Finset.card_range]
  have mm3 : ∀ v, mm G v = ends G 0 v + ends G 1 v + ends G 2 v := EndpointCaps.mm_eq
  have kk3 : ∀ v, kk G v = zn i v + (ends G 0 v + ends G 1 v + ends G 2 v) + ends G 0 v := fun v => by
    rw [← zz_zn hN hf hi hb, EndpointCaps.kk_eq]
  have k5 : ∀ v, kk G v ≤ if (places i v).length = 2 then 4 else 5 := fun v => by
    simp only [← shared_len hf hi hb]
    split_ifs with h
    exacts [hR.centre v h, hR.private_ v h]
  -- shares
  have shares : ∀ v, ∃ g : ℕ → ℤ, valueAt X.R G v ≤ ∑ j ∈ Finset.range 11, (if v ∈ bs i j then g j else 0) ∧
      ∀ a ∈ places i v, entry i a.1 v (ends G 0 v) (ends G 1 v) (ends G 2 v) (g a.1) ∈ X.t (X.cl.getD a.1 0) a.2 := by
    intro v
    have hk := k5 v
    rw [kk3] at hk
    have hk' : zn i v + (ends G 0 v + ends G 1 v + ends G 2 v) + ends G 0 v ≤ 5 := hk.trans (by split_ifs <;> norm_num)
    have h := hF v (ends G 0 v) (by omega) (ends G 1 v) (by omega) (ends G 2 v) (by omega) hk
      (by rw [EndpointCaps.ends_zero]; exact h1 v)
    have ev : valueAt X.R G v = X.R.value (kn i v) (zn i v) (ends G 0 v) (ends G 1 v) (ends G 2 v) := by
      unfold EndpointCaps.valueAt; rw [kind_kn hN hf hi hb, zz_zn hN hf hi hb]
    unfold Data.fullAt at h
    rcases places_len i hi v with ⟨a, ha, e⟩ | ⟨a, ha, b, hb', e⟩
    · rw [e] at h
      refine ⟨fun _ => valueAt X.R G v, ?_, fun a' ha' => ?_⟩
      · rw [← sum_places hi v fun _ => valueAt X.R G v, e]; simp
      · rw [e, List.mem_singleton] at ha'
        subst ha'; rw [ev]; exact of_decide_eq_true h
    · rw [e] at h
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨x, -, h1, h2⟩ := h
      have hab : a.1 ≠ b.1 := by
        intro h
        have p1 := places_mem ha
        have p2 := places_mem hb'
        have nd : (places i v).Nodup := by
          unfold places
          exact ((List.nodup_range).product (List.nodup_range)).filter _
        rw [e] at nd
        have hne : a ≠ b := by simpa using nd
        refine hne (Prod.ext h ?_)
        obtain ⟨r1, r2, r3⟩ := rays_ne i hi a.1 p1.1
        have e2 : ray i a.1 a.2 = ray i a.1 b.2 := by rw [p1.2.2, h, p2.2.2]
        have q1 := p1.2.1
        have q2 := p2.2.1
        generalize a.2 = m at *
        generalize b.2 = n at *
        interval_cases m <;> interval_cases n <;> first | rfl | exact absurd e2 ‹_› | exact absurd e2.symm ‹_›
      refine ⟨fun j => if j = a.1 then x.val else valueAt X.R G v - x.val, ?_, fun a' ha' => ?_⟩
      · rw [← sum_places hi v fun j => if j = a.1 then x.val else valueAt X.R G v - x.val, e]
        simp [hab.symm]
      · rw [e] at ha'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl
        · simpa using h1
        · dsimp only
          rw [if_neg hab.symm, ev]; exact h2
  choose g g1 g2 using shares
  -- one base
  have base : ∀ j ∈ Finset.range 11, ∑ v ∈ bs i j, g v j ≤ X.W.getD (X.cl.getD j 0) 0 := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    obtain ⟨hd, hL, hN'⟩ := hX j hj
    have pl : ∀ p < 3, (j, p) ∈ places i (ray i j p) := fun p hp => by
      unfold places
      exact List.mem_filter.2 ⟨List.mem_product.2 ⟨List.mem_range.2 hj, List.mem_range.2 hp⟩, decide_eq_true rfl⟩
    have t0 := g2 _ _ (pl 0 (by norm_num))
    have t1 := g2 _ _ (pl 1 (by norm_num))
    have t2 := g2 _ _ (pl 2 (by norm_num))
    have l := (loose_ends hN hf hi hb hj).trans hL
    have n := (other_ends hN hf hi hb hj).trans hN'
    have mt : bs i j ∈ bases G := hb ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
    have rb := hR.ruleB _ mt
    obtain ⟨r1, r2, r3⟩ := rays_ne i hi j hj
    rw [show need G (bs i j) = _ from need_need3 r1 r2 r3, dd_dn hf hi hb hj, ← hd] at rb
    rw [sum_bs hi hj] at l n rb ⊢
    have sd : ∀ v, side G (bs i j) v = (ends G 0 v + ends G 1 v + ends G 2 v) + zn i v +
        (if (places i v).length = 2 then 1 else 0) - dn i j := fun v => by
      unfold side
      rw [mm3, zz_zn hN hf hi hb, dd_dn hf hi hb hj]
      simp only [shared_len hf hi hb]
    have c := hc j hj
    unfold Data.checkBase at c
    rw [List.all_eq_true] at c
    have c := c _ t0
    rw [List.all_eq_true] at c
    have c := c _ t1
    have xj := hx j hj
    simp only [← EndpointCaps.ends_zero, mm3] at xj
    change _ + need3 (side G (bs i j) _) (side G (bs i j) _) (side G (bs i j) _) ≤ _ at rb
    simp only [sd, kk3] at rb
    simp only [entry, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_true] at c
    rcases c with c | c
    · exfalso
      rcases c with c | c
      · have := ble_false c; omega
      · have := ble_false c; omega
    · have c := c _ t2
      simp only [entry, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at c
      rcases c with ((c | c) | c) | c
      · exfalso
        rcases c with c | c
        · have := ble_false c; omega
        · have := ble_false c; omega
      · exfalso
        have := ble_false c; omega
      · rw [xj] at c; exact absurd c (by simp)
      · have := of_decide_eq_true c; linarith
  have h := EndpointCaps.cert hN hf (fun v u h => by have := hR.pair v u h; omega)
    (fun v => by have := k5 v; split_ifs at this <;> omega) (R := X.R) (by rw [h11]; exact hOk)
  have s1 : ∑ v, valueAt X.R G v ≤ ∑ j ∈ Finset.range 11, X.W.getD (X.cl.getD j 0) 0 := by
    refine (Finset.sum_le_sum fun v _ => g1 v).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => le_trans (le_of_eq ?_) (base j hj)
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have h4 : numShared G = 4 := by
    obtain ⟨c1, c2⟩ := counts hf
    rw [Fintype.card_fin] at c1; omega
  have hl : (Lo G).card = ((List.range 11).filter fun j => dn i j = 0).length := by
    unfold EndpointCaps.Lo
    rw [Finset.card_filter, sum_bases hi hb, length_filter_range]
    exact Finset.sum_congr rfl fun j hj => by rw [dd_dn hf hi hb (Finset.mem_range.1 hj)]
  rw [hβ, hδ, h4, hl] at h
  unfold Data.total
  change _ ≤ ∑ j ∈ Finset.range 11, X.W.getD (X.cl.getD j 0) 0 + _ + _
  push_cast at h ⊢
  linarith

end

end AtMost36
