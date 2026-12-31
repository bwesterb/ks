import ThirteenThreefold.Cases

/-!
# Section 3 of 057zi: no threefold active ray

`Fb x a y z e`: the frame of a base `{a, y, z}`.  General lemmas, for any number of bases: `Fb.axial_card` (the number of bases that meet the frame), `essential` (a base
with a needed private ray has a side at each of the other two rays), `Fb.side_private` (and at the private ray itself).  `exists_flat`: case E, F or G.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (Geo sides triples axial untouched geo base_private)
open ThreeCuts (cuts mem_cuts adj_mem untouched_dir bow Thirteen axis_of_line)
open NineTransfer (ExternalNine)

namespace ThirteenThreefold

open Place

variable {V : Type} [Fintype V] {x : V → E} {a y z : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

/-- The frame of a base. -/
structure Fb (x : V → E) (a y z : V) (e : Fin 3 → E) : Prop where
  ks : IsKS x
  hB : {a, y, z} ∈ bases (orthGraph x)
  he : Orthonormal ℝ e
  la : OnLine x (e 0) a
  ly : OnLine x (e 1) y
  lz : OnLine x (e 2) z

theorem exists_fb (hK : IsKS x) (hB : {a, y, z} ∈ bases 𝔾) : ∃ e, Fb x a y z e := by
  obtain ⟨ay, az, yz⟩ := triad hB
  let f : Fin 3 → E := ![x a, x y, x z]
  have h0 : ∀ i, f i ≠ 0 := by intro i; fin_cases i <;> exact hK.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ay.2
      | exact az.2
      | exact yz.2
      | exact ay.symm.2
      | exact az.symm.2
      | exact yz.symm.2
  exact ⟨unit f, hK, hB, unit_orthonormal h0 ho, (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩, (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩,
    (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩⟩

/-- **An essential frame**: `{a, y, z}` is a base, `z` is in no other base and is needed.  Then some base disjoint from it contains a neighbour of `y`.  Any number of bases.  (Text: "if there
is none, select `Y` in a colouring without `Z`: all its other neighbours are private mates".) -/
theorem essential (hK : IsKS x) (hB : {a, y, z} ∈ bases 𝔾) (h1 : mul 𝔾 z = 1) (hz : Needed 𝔾 z) :
    ∃ t ∈ bases 𝔾, a ∉ t ∧ y ∉ t ∧ z ∉ t ∧ ∃ u ∈ t, (𝔾).Adj y u := by
  obtain ⟨c, zc, ind, hit⟩ := hz
  obtain ⟨ay, az, yz⟩ := triad hB
  have only : ∀ t ∈ bases 𝔾, z ∈ t → t = {a, y, z} := fun t ht zt => base_private h1 ht hB zt (by simp)
  have hit : ∀ t ∈ bases 𝔾, t ≠ {a, y, z} → ∃ v ∈ t, v ∈ c := fun t ht n => hit t (bases_clique (G := 𝔾) ▸ ht) fun q => n (only t ht q)
  obtain ⟨t, ht, miss⟩ := unc hK c ind
  have e1 : t = {a, y, z} := by
    by_contra n; obtain ⟨v, h1, h2⟩ := hit t ht n; exact miss v h1 h2
  subst e1
  have ac : a ∉ c := miss a (by simp)
  obtain ⟨s, hs, miss'⟩ := unc hK (insert y {v | v ∈ c ∧ ¬(𝔾).Adj y v}) (by
    rintro u (rfl | hu) v (rfl | hv) o
    exacts [o.ne rfl, hv.2 o, hu.2 o.symm, ind u hu.1 v hv.1 o])
  have ys : y ∉ s := fun q => miss' y q (Or.inl rfl)
  have ns : s ≠ {a, y, z} := by rintro rfl; exact ys (by simp)
  obtain ⟨u, us, uc⟩ := hit s hs ns
  have yu : (𝔾).Adj y u := by by_contra n; exact miss' u us (Or.inr ⟨uc, n⟩)
  refine ⟨s, hs, fun q => ys ?_, ys, fun q => ns (only s hs q), u, us, yu⟩
  exact close (noSquare hK) hs q us (by rintro rfl; exact ac uc) ay.symm yu

namespace Fb
variable (F : Fb x a y z e)
include F

local notation "pl" => placeOf x e

lemma P : Geo 𝔾 (placeOf x e) (logOf x e) := geo F.ks F.he
lemma pa : pl a = axis 0 := by obtain ⟨r, hr⟩ := F.la; exact axis_of_line F.ks F.he hr
lemma py : pl y = axis 1 := by obtain ⟨r, hr⟩ := F.ly; exact axis_of_line F.ks F.he hr
lemma pz : pl z = axis 2 := by obtain ⟨r, hr⟩ := F.lz; exact axis_of_line F.ks F.he hr

lemma axis_cases {v : V} {j : Fin 3} (h : pl v = axis j) : v = a ∨ v = y ∨ v = z := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [Or.inl (F.P.axis_one 0 v a h F.pa), Or.inr (Or.inl (F.P.axis_one 1 v y h F.py)), Or.inr (Or.inr (F.P.axis_one 2 v z h F.pz))]

lemma mem_axial {t : Finset V} : t ∈ axial 𝔾 (placeOf x e) ↔ t ∈ bases 𝔾 ∧ (a ∈ t ∨ y ∈ t ∨ z ∈ t) := by
  rw [axial, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun ⟨v, hv, j, hj⟩ => ?_, ?_⟩
  · rcases F.axis_cases hj with rfl | rfl | rfl
    exacts [Or.inl hv, Or.inr (Or.inl hv), Or.inr (Or.inr hv)]
  · rintro (h | h | h)
    exacts [⟨a, h, 0, F.pa⟩, ⟨y, h, 1, F.py⟩, ⟨z, h, 2, F.pz⟩]

/-- **The bases that meet the frame**: `r(X) + r(Y) + r(Z) - 2`.  So `L = T + 2 - r(X) - r(Y) - r(Z)` bases miss it. -/
theorem axial_card : (axial 𝔾 (placeOf x e)).card + 2 = mul 𝔾 a + mul 𝔾 y + mul 𝔾 z := by
  obtain ⟨ay, az, yz⟩ := triad F.hB
  have sq := noSquare F.ks
  have two : ∀ {u v t}, (𝔾).Adj u v → u ∈ ({a, y, z} : Finset V) → v ∈ ({a, y, z} : Finset V) → t ∈ bases 𝔾 → u ∈ t → v ∈ t → t = {a, y, z} :=
    fun o h1 h2 ht h3 h4 => base_eq sq ht F.hB o.ne h3 h4 h1 h2
  let A := (bases 𝔾).filter fun t => a ∈ t
  let Y := ((bases 𝔾).filter fun t => y ∈ t).erase {a, y, z}
  let Z := ((bases 𝔾).filter fun t => z ∈ t).erase {a, y, z}
  have mY : ∀ {t}, t ∈ Y ↔ t ≠ {a, y, z} ∧ t ∈ bases 𝔾 ∧ y ∈ t := by intro t; simp [Y]
  have mZ : ∀ {t}, t ∈ Z ↔ t ≠ {a, y, z} ∧ t ∈ bases 𝔾 ∧ z ∈ t := by intro t; simp [Z]
  have mA : ∀ {t}, t ∈ A ↔ t ∈ bases 𝔾 ∧ a ∈ t := by intro t; simp [A]
  have cY : Y.card + 1 = mul 𝔾 y := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨F.hB, by simp⟩)
  have cZ : Z.card + 1 = mul 𝔾 z := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨F.hB, by simp⟩)
  have cA : A.card = mul 𝔾 a := rfl
  have e1 : axial 𝔾 (placeOf x e) = (A ∪ Y) ∪ Z := by
    ext t
    rw [F.mem_axial, Finset.mem_union, Finset.mem_union, mA, mY, mZ]
    by_cases q : t = {a, y, z}
    · subst q; simp [F.hB]
    · tauto
  have d1 : Disjoint A Y := Finset.disjoint_left.2 fun t h1 h2 => (mY.1 h2).1 (two ay (by simp) (by simp) (mA.1 h1).1 (mA.1 h1).2 (mY.1 h2).2.2)
  have d2 : Disjoint (A ∪ Y) Z := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨n, ht, zt⟩ := mZ.1 h2
    rcases Finset.mem_union.1 h1 with h | h
    exacts [n (two az (by simp) (by simp) ht (mA.1 h).2 zt), n (two yz (by simp) (by simp) ht (mY.1 h).2.2 zt)]
  rw [e1, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  omega

/-- A base that misses the frame and contains a neighbour of an axis is a side. -/
lemma side_of {t : Finset V} (ht : t ∈ bases 𝔾) (h1 : a ∉ t) (h2 : y ∉ t) (h3 : z ∉ t) {c u : V} {i : Fin 3} (pc : pl c = axis i) (hu : u ∈ t) (o : (𝔾).Adj c u) :
    t ∈ sides 𝔾 (placeOf x e) i := by
  have no : ∀ v ∈ t, ∀ j, pl v ≠ axis j := fun v hv j hj => by
    rcases F.axis_cases hj with rfl | rfl | rfl
    exacts [h1 hv, h2 hv, h3 hv]
  refine Finset.mem_filter.2 ⟨ht, no, u, hu, ?_⟩
  exact ((F.P.axis_adj i c pc u).1 o).resolve_left fun ⟨j, _, hj⟩ => no u hu j hj

/-- If `Z` is private and needed there is a side at `Y`, and by the symmetric argument one at `X`. -/
theorem side_y (h1 : mul 𝔾 z = 1) (hz : Needed 𝔾 z) : 1 ≤ (sides 𝔾 (placeOf x e) 1).card := by
  obtain ⟨t, ht, h2, h3, h4, u, hu, o⟩ := essential F.ks F.hB h1 hz
  exact Finset.card_pos.2 ⟨t, F.side_of ht h2 h3 h4 F.py hu o⟩

/-- … and one at `Z` itself, as `Z` has an extra neighbour. -/
theorem side_private (h1 : mul 𝔾 z = 1) (hc : ∀ v, Needed 𝔾 v) (h1' : ∀ v, 1 ≤ mul 𝔾 v) : 1 ≤ (sides 𝔾 (placeOf x e) 2).card := by
  obtain ⟨ay, az, yz⟩ := triad F.hB
  obtain ⟨w, o, n⟩ := private_extra hc F.ks h1
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (h1' w)
  obtain ⟨ht, wt⟩ := Finset.mem_filter.1 ht
  have zt : z ∉ t := fun q => n ⟨t, ht, q, wt⟩
  have key : ∀ {c}, c ∈ ({a, y, z} : Finset V) → (𝔾).Adj z c → c ∉ t := fun {c} hc o' q => by
    by_cases k : c = w
    · exact n ⟨_, F.hB, by simp, k ▸ hc⟩
    · exact zt (close (noSquare F.ks) ht q wt k o' o)
  exact Finset.card_pos.2 ⟨t, F.side_of ht (key (by simp) az.symm) (key (by simp) yz.symm) zt F.pz wt o⟩

/-- **056e**: at most thirty rays leave at least seven bases off the frame. -/
theorem seven (H₇ : SevenApart30.SevenSearch) (H : SevenApart30.FourteenInterior) (h30 : Fintype.card V ≤ 30) : mul 𝔾 a + mul 𝔾 y + mul 𝔾 z + 5 ≤ (bases 𝔾).card := by
  have k := SevenApart30.seven_remain H H₇ ⟨F.ks.ne_zero, F.ks.not_parallel⟩ (SixResidual.ks_system F.ks).1
    (SixResidual.ks_system F.ks).2 h30 F.he
  have sub : residual x (QuadrantSwitches.allBases x) e ⊆ bases 𝔾 \ axial 𝔾 (placeOf x e) := fun t ht => by
    unfold SixResidual.residual at ht
    simp only [Finset.mem_filter] at ht
    obtain ⟨h1, h2⟩ := ht
    refine Finset.mem_sdiff.2 ⟨h1, fun q => ?_⟩
    rcases (F.mem_axial.1 q).2 with h | h | h
    exacts [h2 a h 0 F.la, h2 y h 1 F.ly, h2 z h 2 F.lz]
  have c := Finset.card_le_card sub
  have c' := Finset.card_sdiff_add_card_eq_card (s := axial 𝔾 (placeOf x e)) (t := bases 𝔾) fun t ht => (F.mem_axial.1 ht).1
  have := F.axial_card
  have k : 7 ≤ (residual x (QuadrantSwitches.allBases x) e).card := k
  omega

end Fb

lemma sum_base (hB : {a, y, z} ∈ bases 𝔾) (f : V → ℕ) : ∑ v ∈ ({a, y, z} : Finset V), f v = f a + f y + f z := by
  obtain ⟨ay, az, yz⟩ := triad hB
  rw [Finset.sum_insert (by simp [ay.ne, az.ne]), Finset.sum_pair yz.ne]; ring

/-- A base through `a`. -/
lemma as_triple {t : Finset V} (ht : t ∈ bases 𝔾) (h : a ∈ t) : ∃ y z, t = {a, y, z} := by
  obtain ⟨y, hy, ya, -⟩ := third ht a a
  obtain ⟨z, hz, za, zy⟩ := third ht a y
  refine ⟨y, z, (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · rw [(mem_bases.1 ht).2, Finset.card_eq_three.2 ⟨a, y, z, ya.symm, za.symm, zy.symm, rfl⟩]

namespace Four
variable (S : Four x a)
include S

/-- **"The sum `r(Y) + r(Z)` is at most four."** (056e) -/
theorem sum_le (H₇ : SevenApart30.SevenSearch) (H : SevenApart30.FourteenInterior) {t : Finset V} (ht : t ∈ bases 𝔾) (h : a ∈ t) : ∑ v ∈ t, mul 𝔾 v ≤ 8 := by
  obtain ⟨y, z, rfl⟩ := as_triple ht h
  obtain ⟨e, F⟩ := exists_fb S.ks ht
  have := F.seven H₇ H S.sys.order
  rw [sum_base ht]; have := S.sys.thirteen; omega

/-- **The counts of the table** in the frame of a base `{X, Y, Z}`: `s₁ = 5 - r(Y) - r(Z)`, `s₂, s₃ ≤ L - 6`, and the sum of all is `L = 11 - r(Y) - r(Z)`. -/
theorem counts (F : Fb x a y z e) : (sides 𝔾 (placeOf x e) 0).card + mul 𝔾 y + mul 𝔾 z = 5 ∧ (sides 𝔾 (placeOf x e) 1).card + mul 𝔾 y + mul 𝔾 z ≤ 5 ∧
    (sides 𝔾 (placeOf x e) 2).card + mul 𝔾 y + mul 𝔾 z ≤ 5 ∧
    (sides 𝔾 (placeOf x e) 0).card + (sides 𝔾 (placeOf x e) 1).card + (sides 𝔾 (placeOf x e) 2).card + (triples 𝔾 (placeOf x e)).card + mul 𝔾 y + mul 𝔾 z = 11 := by
  have ax := F.axial_card
  have T := S.sys.thirteen
  have f4 := S.four
  have sp := F.P.split
  have six : ∀ i, 6 ≤ (untouched 𝔾 (placeOf x e) i).card := fun i => by rw [untouched_dir S.ks F.he]; exact S.six (e i) (F.he.ne_zero i)
  have fs := fun i => TwoHighStars.Geo.free_split (G := 𝔾) (place := placeOf x e) i
  have f0 := F.P.free_eq F.pa
  have u0 := untouched_count (bow S.ks) a
  rw [f0, S.load_a] at u0
  have := fs 0; have := fs 1; have := fs 2; have := six 1; have := six 2
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Section 3**: without an active ray in three bases one of the cases E, F, G holds in the frame of a suitable base `{X, Y, Z}`. -/
theorem exists_flat (H : ExternalNine) (H' : NineTransfer.Searches) (H₇ : SevenApart30.SevenSearch) (H₁₄ : SevenApart30.FourteenInterior)
    (low : ∀ v, Act 𝔾 a v → mul 𝔾 v ≤ 2) :
    ∃ y z e, Fb x a y z e ∧ (CaseE 𝔾 (placeOf x e) a y z ∨ CaseF 𝔾 (placeOf x e) a y z ∨ CaseG 𝔾 (placeOf x e) a y z) := by
  have N : NineTransfer.Nine x a := ⟨S.ks, S.nine, low⟩
  obtain ⟨n30, -, -, e0, q3⟩ := NineTransfer.equality_profile N H' H (by rw [← ThreeCuts.cuts_eq, S.cuts3]) S.four.ge S.sys.order
  have flat : ∀ {y z : V} {e : Fin 3 → E}, Fb x a y z e → (∀ t ∈ bases 𝔾, a ∈ t → ∑ v ∈ t, mul 𝔾 v ≤ mul 𝔾 a + mul 𝔾 y + mul 𝔾 z) → Flat 𝔾 (placeOf x e) a y z :=
    fun F b => ⟨n30, e0, low, q3, F.py, F.pz, F.hB, b⟩
  have crit := S.sys.critical
  have o1 := S.sys.one_le
  have m4 := S.four
  by_cases big : ∃ t ∈ bases 𝔾, a ∈ t ∧ 8 ≤ ∑ v ∈ t, mul 𝔾 v
  · obtain ⟨t, ht, hat, h8⟩ := big
    obtain ⟨y, z, hB, h8, hyz⟩ : ∃ y z, {a, y, z} ∈ bases 𝔾 ∧ 8 ≤ mul 𝔾 a + mul 𝔾 y + mul 𝔾 z ∧ mul 𝔾 z ≤ mul 𝔾 y := by
      obtain ⟨y, z, rfl⟩ := as_triple ht hat
      rw [sum_base ht] at h8
      rcases le_total (mul 𝔾 z) (mul 𝔾 y) with k | k
      · exact ⟨y, z, ht, h8, k⟩
      · exact ⟨z, y, by rw [Finset.pair_comm]; exact ht, by omega, k⟩
    obtain ⟨e, F⟩ := exists_fb S.ks hB
    have le := S.sum_le H₇ H₁₄ hB (by simp)
    rw [sum_base hB] at le
    have fl := flat F fun t ht h => (S.sum_le H₇ H₁₄ ht h).trans h8
    have y3 := S.nbr_le (triad hB).1
    have z1 := o1 z
    obtain ⟨c0, c1, c2, c3⟩ := S.counts F
    refine ⟨y, z, e, F, ?_⟩
    by_cases k : mul 𝔾 z = 1
    · have := F.side_y k (crit z); have := F.side_private k crit o1
      exact Or.inl ⟨fl, ⟨by omega, k⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
    · exact Or.inr (Or.inl ⟨fl, ⟨by omega, by omega⟩, (sides 𝔾 (placeOf x e) 1).card, by omega, (sides 𝔾 (placeOf x e) 2).card, by omega,
        (triples 𝔾 (placeOf x e)).card, by omega, ⟨by omega, rfl, rfl, rfl⟩⟩)
  · push Not at big
    have sh := (S.horizontals H).1
    rw [e0, add_zero] at sh
    have ne : (Finset.univ.filter fun y => (𝔾).Adj a y ∧ mul 𝔾 y = 2).Nonempty := by
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) sh)
      obtain ⟨-, o, ⟨t, ht, h1, h2⟩, k⟩ := Finset.mem_filter.1 hy
      refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, o, le_antisymm ?_ k⟩⟩
      have b := big t ht h1
      obtain ⟨z, zt, za, zy⟩ := third ht a y
      have tr := triangle o (adj_mem ht h1 zt za.symm) (adj_mem ht h2 zt zy.symm)
      rw [base_eq (noSquare S.ks) ht tr o.ne h1 h2 (by simp) (by simp), sum_base tr] at b
      have := o1 z; omega
    obtain ⟨y, hy, hm⟩ := Finset.exists_max_image _ (support 𝔾 a) ne
    obtain ⟨-, o, y2⟩ := Finset.mem_filter.1 hy
    have tg : Together 𝔾 a y := by
      by_contra n
      have : y ∈ Finset.univ.filter fun y => Extra 𝔾 a y := Finset.mem_filter.2 ⟨Finset.mem_univ _, o, n⟩
      rw [Finset.card_eq_zero.1 e0] at this; simp at this
    obtain ⟨t, ht, h1, h2⟩ := tg
    obtain ⟨z, zt, za, zy⟩ := third ht a y
    have hB := triangle o (adj_mem ht h1 zt za.symm) (adj_mem ht h2 zt zy.symm)
    have b := big _ hB (by simp)
    rw [sum_base hB] at b
    have z1 := o1 z
    obtain ⟨e, F⟩ := exists_fb S.ks hB
    have fl := flat F fun t ht h => by have := big t ht h; omega
    have k : mul 𝔾 z = 1 := by omega
    obtain ⟨c0, c1, c2, c3⟩ := S.counts F
    have := F.side_y k (crit z); have := F.side_private k crit o1
    exact ⟨y, z, e, F, Or.inr (Or.inr ⟨fl, ⟨y2, k⟩, ⟨(sides 𝔾 (placeOf x e) 1).card, by omega, by omega, (sides 𝔾 (placeOf x e) 2).card, by omega, by omega,
      (triples 𝔾 (placeOf x e)).card, by omega, ⟨by omega, rfl, rfl, rfl⟩⟩,
      fun y' o' h' => hm y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, o', h'⟩)⟩)⟩

end Four
end ThirteenThreefold
