import FourPairContexts.Table

/-!
# From the system to labels, and the shapes that are excluded by hand

* `contexts`: names for the rays of the nine bases carry the table and the two cuts to the rules `Contexts`.
* `no_triple`: no base among the nine consists of three ordinary rays (section 2).
* `two_loose`: at least two of the four slots lie in triples without an ordinary label (section 3).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem
open ActiveProblem.Names (slots extras mem_slots)

set_option linter.unusedSectionVars false

namespace FourPairContexts

variable {V : Type} [Fintype V] {x : V → E} {o y : V}

local notation "𝔾" => orthGraph x

/-! ### Two steps for rays -/

section
variable (C : Case x o y)
include C

/-- **Cut (2)** in the form of the text: `h` an extra neighbour of `X` with `q(h) = 1`, `u` any mate of `h`: `r(u) + k_F(u) ≤ 5`. -/
theorem cut_two (F : SimpleGraph V) (hF : ActivePairs 𝔾 o F) {h u : V} (oh : Extra 𝔾 o h) (h1 : q x h = 1) (hu : Mate 𝔾 h u) :
    mul 𝔾 u + loadF 𝔾 o F u ≤ 5 := by
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by unfold q at h1; omega : 0 < (ordinaryMates x h).card)
  obtain ⟨⟨hv1, t, t1, t2, t3⟩, v2⟩ := mem_mates.1 hv
  obtain ⟨a, s, s1, s2, s3⟩ := id hu
  have e : t = s := Finset.card_le_one.1 (show ((bases 𝔾).filter fun t => h ∈ t).card ≤ 1 from (C.extra_one oh).le) t
    (Finset.mem_filter.2 ⟨t1, t2⟩) s (Finset.mem_filter.2 ⟨s1, s2⟩)
  subst e
  obtain ⟨w, rfl, -⟩ := mem_pair t1 s3 t2 a.ne'
  have au : Act 𝔾 o u := ⟨by rintro rfl; exact oh.2 ⟨_, t1, s3, t2⟩, fun ou => oh.2 ⟨_, triangle oh.1 ou a, by simp, by simp⟩⟩
  refine cut_slot C.setting C.four F hF au t1 oh ?_
  have := C.twelve.one_le u
  have := C.twelve.one_le w
  simp only [Finset.mem_insert, Finset.mem_singleton] at t3
  rcases t3 with rfl | rfl | rfl
  · omega
  · exact absurd rfl hv1.ne
  · omega

/-- `Y` lies in a base that misses `X`. -/
lemma mate_away : 1 ≤ mulAway 𝔾 o y := by
  by_contra n
  have n : ((away 𝔾 o).filter fun t => y ∈ t).card = 0 := by unfold mulAway at n; omega
  obtain ⟨s, t, st, e⟩ := Finset.card_eq_two.1 (show ((bases 𝔾).filter fun t => y ∈ t).card = 2 from C.two)
  have key : ∀ r ∈ (bases 𝔾).filter fun t => y ∈ t, r ∈ bases 𝔾 ∧ o ∈ r ∧ y ∈ r := fun r hr => by
    obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
    refine ⟨r1, ?_, r2⟩
    by_contra k
    exact absurd (Finset.mem_filter.2 ⟨ActiveProblem.mem_away.2 ⟨r1, k⟩, r2⟩) (by rw [Finset.card_eq_zero.1 n]; simp)
  obtain ⟨a1, a2, a3⟩ := key s (by rw [e]; simp)
  obtain ⟨b1, b2, b3⟩ := key t (by rw [e]; simp)
  exact st (base_eq (noSquare C.twelve.ks) a1 b1 C.mate.1.ne a2 a3 b2 b3)

lemma extra_away {h : V} (oh : Extra 𝔾 o h) : 1 ≤ mulAway 𝔾 o h := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (C.twelve.one_le h)
  obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ActiveProblem.mem_away.2 ⟨t1, fun a => oh.2 ⟨t, t1, a, t2⟩⟩, t2⟩⟩

/-- A neighbour of `X` in one of the nine bases is `Y` or an extra neighbour. -/
lemma head_of {h : V} (oh : (𝔾).Adj o h) (a : 1 ≤ mulAway 𝔾 o h) : h ∈ heads x o y := by
  refine mem_heads.2 ?_
  by_contra! k
  have t : Together 𝔾 o h := by by_contra t; exact k.2 ⟨oh, t⟩
  have := mulAway_mate t
  have := C.only h oh k.1
  omega

end

/-! ### Labels -/

section
variable {L : Type} [Fintype L] {B : Finset (Finset L)} {ι : L → V} (C : Case x o y) (N : Names x o B ι)
include C N

lemma slot_head {p : L} : p ∈ slots x o ι ↔ ι p ∈ heads x o y := by
  rw [mem_slots]
  exact ⟨fun h => head_of C h (by rw [← N.times_eq]; exact N.times_pos p), head_adj C⟩

lemma times_ordinary {a : L} : times B a = 2 ↔ ι a ∈ ordinary x o := by rw [N.times_eq, ActiveProblem.mem_ordinary]

/-- `q` for labels is `q` for rays. -/
lemma qL_eq {h : L} (hh : h ∈ slots x o ι) : qL B h = q x (ι h) := by
  refine Finset.card_bij (fun b _ => ι b) (fun b hb => ?_) (fun a _ b _ e => N.inj e) fun u hu => ?_
  · obtain ⟨-, m, t⟩ := Finset.mem_filter.1 hb
    exact mem_mates.2 ⟨N.mates_adj m, ((ordinary_iff' C).1 ((times_ordinary C N).1 t)).1⟩
  · have a := mates_active C ((slot_head C N).1 hh) hu
    obtain ⟨b, rfl⟩ := N.name (v := u) (by rw [ActiveProblem.mem_ordinary.1 a]; norm_num)
    obtain ⟨n, s, h1, h2, h3⟩ := N.mates_of ((ordinary_iff' C).1 a).2.2 (fun e => (mem_mates.1 hu).1.1.ne (by rw [e]) : b ≠ h)
      (together_symm (mem_mates.1 hu).1.2)
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨n.symm, s, h1, h3, h2⟩, (times_ordinary C N).2 a⟩, rfl⟩

lemma slots_image : (slots x o ι).image ι = heads x o y := by
  ext h
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (slot_head C N).1 hp
  · intro hh
    obtain ⟨p, rfl⟩ := N.name (v := h) (by
      rcases mem_heads.1 hh with rfl | e
      exacts [mate_away C, extra_away C e])
    exact ⟨p, (slot_head C N).2 hh, rfl⟩

lemma sum_qL : ∑ h ∈ slots x o ι, qL B h = q x y + ∑ h ∈ extraNbrs x o, q x h := by
  have ny : y ∉ extraNbrs x o := fun h => (C.extra_ne (mem_extra.1 h)) rfl
  rw [← Finset.sum_insert (f := q x) ny]
  change _ = ∑ h ∈ heads x o y, q x h
  rw [← slots_image C N, Finset.sum_image fun a _ b _ e => N.inj e]
  exact Finset.sum_congr rfl fun h hh => qL_eq C N hh

/-- **The rules of 056bf hold** for the names of the rays of the nine bases and every set `F` of extra pairs between active rays. -/
theorem contexts {F : SimpleGraph L} (hF : F ≤ extras x o ι) : ∃ b, ι b = y ∧ Contexts B (slots x o ι) F b := by
  have S := C.setting
  obtain ⟨b, hb⟩ := N.name (v := y) (mate_away C)
  have ex : ∀ {h}, h ∈ slots x o ι → h ≠ b → Extra 𝔾 o (ι h) := fun {h} hh n =>
    (mem_heads.1 ((slot_head C N).1 hh)).resolve_left fun e => n (N.inj (e.trans hb.symm))
  have mb : b ∈ slots x o ι := (slot_head C N).2 (by rw [hb]; exact mem_heads.2 (Or.inl rfl))
  have act : ActivePairs 𝔾 o (F.map ι) := fun u v h => by
    obtain ⟨-, u, v, h', rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).1 h
    exact ⟨(hF h').1.1, ⟨N.ne_pole u, (hF h').2.1⟩, N.ne_pole v, (hF h').2.2⟩
  have R := repeated_count C
  have R2 := repeated_le C
  have sl := sum_le_one C
  refine ⟨b, hb, mb, fun h hh n => ?_, fun h hh h' hh' n n' e e' => ?_, ?_, ?_, fun a ha h2 full => ?_, fun h hh n e u hu => ?_⟩
  · rw [qL_eq C N hh]; exact (one_ordinary C (ex hh n)).1
  · rw [qL_eq C N hh] at e
    rw [qL_eq C N hh'] at e'
    exact N.inj (one_such C (ex hh n) (ex hh' n') e e')
  · rw [qL_eq C N mb, hb]; exact ⟨by omega, mate_le C⟩
  · rw [sum_qL C N]; omega
  · have na : ¬(𝔾).Adj o (ι a) := fun h => ha (mem_slots.2 h)
    rw [N.count_eq S hF na]
    refine cut_full S C.four _ act (N.act ha) (by rw [← N.times_mul S na]; exact h2) fun v ⟨m, t, t1, t2, t3⟩ ov => ?_
    have ot : o ∉ t := fun h => na ((mem_bases.1 t1).1 _ h _ t2 (N.ne_pole a).symm)
    obtain ⟨p, rfl⟩ := N.name (v := v) (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ActiveProblem.mem_away.2 ⟨t1, ot⟩, t3⟩⟩)
    exact full p (mem_slots.2 ov) (N.mates_of na (fun e => m.ne (by rw [e])) ⟨t, t1, t2, t3⟩)
  · rw [qL_eq C N hh] at e
    have m := N.mates_adj hu
    have nu : ¬(𝔾).Adj o (ι u) := fun ou => (ex hh n).2 ⟨_, triangle (ex hh n).1 ou m.1, by simp, by simp⟩
    rw [N.count_eq S hF nu, N.times_mul S nu]
    exact cut_two C _ act (ex hh n) e m

/-- Two triples with two common labels are equal. -/
lemma line {s t : Finset L} (hs : s ∈ B) (ht : t ∈ B) {a b : L} (n : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t :=
  Finset.image_injective N.inj (base_eq (noSquare C.twelve.ks) (ActiveProblem.mem_away.1 (N.base hs)).1 (ActiveProblem.mem_away.1 (N.base ht)).1 (N.inj.ne n)
    (N.mem_image.2 as) (N.mem_image.2 bs) (N.mem_image.2 at') (N.mem_image.2 bt))

/-- **"No base among the nine can consist of three active ordinary rays."** -/
theorem no_triple {F : SimpleGraph L} (hR : Rules B (slots x o ι) F) {b : L} (hC : Contexts B (slots x o ι) F b) {t : Finset L} (ht : t ∈ B) :
    ∃ u ∈ t, times B u ≠ 2 := by
  by_contra! all
  have S := C.setting
  -- each of the three has a mate that is a slot
  have key : ∀ u ∈ t, ∃ p ∈ slots x o ι, Mates B u p := by
    intro u hu
    by_contra! no
    have uP : u ∉ slots x o ι := fun h => by have := hR.slots u h; have := all u hu; omega
    have c := hC.full u uP (all u hu) no
    -- its two mates in `t` already count
    have two : 2 ≤ (Finset.univ.filter fun b => Mates B u b ∧ times B b = 2).card := by
      have : (t.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, N.triple_card S ht]
      refine this.symm.le.trans (Finset.card_le_card fun w hw => ?_)
      obtain ⟨w1, w2⟩ := Finset.mem_erase.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨w1.symm, t, ht, hu, w2⟩, all w w2⟩
    unfold count at c
    -- the other base of `u`
    obtain ⟨r, r1, r2, r3⟩ : ∃ r ∈ B, u ∈ r ∧ r ≠ t := by
      have h2 : (B.filter fun t => u ∈ t).card = 2 := all u hu
      obtain ⟨r, hr, n⟩ := Finset.exists_mem_ne (by rw [h2]; norm_num : 1 < (B.filter fun t => u ∈ t).card) t
      exact ⟨r, (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2, n⟩
    obtain ⟨w, hw⟩ := hR.ordinary_needs u (all u hu) r r1 r2 fun w w1 w2 => by
      by_contra n
      have w3 := (N.times_two S w).resolve_left n
      have wt : w ∉ t := fun h => r3 (line C N r1 ht w2 w1 r2 h hu)
      have : (insert w (t.erase u)).card = 3 := by
        rw [Finset.card_insert_of_notMem fun h => wt (Finset.mem_of_mem_erase h), Finset.card_erase_of_mem hu, N.triple_card S ht]
      have : 3 ≤ (Finset.univ.filter fun b => Mates B u b ∧ times B b = 2).card := by
        rw [← this]
        refine Finset.card_le_card fun v hv => ?_
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨w2.symm, r, r1, r2, w1⟩, w3⟩
        · obtain ⟨v1, v2⟩ := Finset.mem_erase.1 hv
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨v1.symm, t, ht, hu, v2⟩, all v v2⟩
      omega
    have : times B w ≤ ∑ b with F.Adj u b, times B b := Finset.single_le_sum (f := times B) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)
    have := N.times_pos w
    omega
  choose! f f1 f2 using key
  -- three different slots, each with an ordinary mate
  have inj : Set.InjOn f t := fun u hu v hv e => by
    by_contra n
    obtain ⟨n1, r, r1, r2, r3⟩ := f2 u hu
    obtain ⟨n2, s, s1, s2, s3⟩ := f2 v hv
    rw [← e] at s3 n2
    have := Finset.card_le_one.1 (hR.slots _ (f1 u hu)).le r (Finset.mem_filter.2 ⟨r1, r3⟩) s (Finset.mem_filter.2 ⟨s1, s3⟩)
    subst this
    have := line C N r1 ht n r2 s2 hu hv
    subst this
    have := all _ r3
    have := hR.slots _ (f1 u hu)
    omega
  have pos : ∀ u ∈ t, 1 ≤ qL B (f u) := fun u hu => by
    obtain ⟨n1, r, r1, r2, r3⟩ := f2 u hu
    exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨n1.symm, r, r1, r3, r2⟩, all u hu⟩⟩
  have c : (t.image f).card = 3 := by rw [Finset.card_image_of_injOn inj, N.triple_card S ht]
  have c1 : 1 < ((t.image f).erase b).card := by have := Finset.pred_card_le_card_erase (s := t.image f) (a := b); omega
  obtain ⟨p, hp, p', hp', n⟩ := Finset.one_lt_card.1 c1
  obtain ⟨pb, hp⟩ := Finset.mem_erase.1 hp
  obtain ⟨pb', hp'⟩ := Finset.mem_erase.1 hp'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hp'
  have a := hC.low _ (f1 u hu) pb
  have a' := hC.low _ (f1 u' hu') pb'
  have := pos u hu
  have := pos u' hu'
  exact n (hC.one _ (f1 u hu) _ (f1 u' hu') pb pb' (by omega) (by omega))

omit C N in
/-- **"At least two of the pair contexts have q = 0."** -/
theorem two_loose {P : Finset L} {F : SimpleGraph L} {b : L} (hC : Contexts B P F b) (h4 : P.card = 4) :
    ∃ h ∈ P, ∃ h' ∈ P, h ≠ h' ∧ qL B h = 0 ∧ qL B h' = 0 := by
  have c : ((P.erase b).filter fun h => qL B h = 1).card ≤ 1 := Finset.card_le_one.2 fun h hh h' hh' => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hh
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hh'
    obtain ⟨n, h1⟩ := Finset.mem_erase.1 h1
    obtain ⟨n', h1'⟩ := Finset.mem_erase.1 h1'
    exact hC.one h h1 h' h1' n n' h2 h2'
  have d := Finset.card_filter_add_card_filter_not (s := P.erase b) fun h => qL B h = 1
  rw [Finset.card_erase_of_mem hC.mem, h4] at d
  obtain ⟨h, hh, h', hh', n⟩ := Finset.one_lt_card.1 (by omega : 1 < ((P.erase b).filter fun h => ¬qL B h = 1).card)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hh
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hh'
  obtain ⟨m, h1⟩ := Finset.mem_erase.1 h1
  obtain ⟨m', h1'⟩ := Finset.mem_erase.1 h1'
  have := hC.low h h1 m
  have := hC.low h' h1' m'
  exact ⟨h, h1, h', h1', n, by omega, by omega⟩

end
end FourPairContexts
