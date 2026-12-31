import SecondSphere.Count

/-! # Up to six untouched bases (052h, section 3), and the exchange of `h` and `h'` -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

/-- A mark `A` of `s` *blocks at* the base `t` (with the mark `R`): it is joined to an alternative in `t` that is not in `s`. -/
def Blk (G : SimpleGraph V) (A : V) (s : Finset V) (R : V) (t : Finset V) : Prop := ∃ u ∈ t, u ≠ R ∧ G.Adj A u ∧ u ∉ s

/-- No common neighbour. -/
def NoCN (G : SimpleGraph V) (A C : V) : Prop := ∀ c, G.Adj c A → G.Adj c C → False

lemma NoCN.symm {A C : V} (h : NoCN G A C) : NoCN G C A := fun c a b => h c b a

section One
variable {y : V} {t : Finset V} {R : V}

/-- **(4), in full**: at a single base there are two different remaining bases whose marks block opposite alternatives, so have no common neighbour. -/
theorem Sys.pair (H : Sys G) (K : Spec G x B) (O : One G x B y t R) : ∃ u v s A s' C, u ∈ t ∧ v ∈ t ∧ u ≠ v ∧ u ≠ R ∧ v ≠ R ∧
    s ∈ Rem G x B ∧ s' ∈ Rem G x B ∧ s ≠ s' ∧ Mark G x A s ∧ Mark G x C s' ∧ G.Adj A u ∧ u ∉ s ∧ G.Adj C v ∧ v ∉ s' ∧ NoCN G A C := by
  obtain ⟨u, v, uv, ut, vt, uR, vR, -⟩ := O.mR.others
  obtain ⟨s, A, hs, hA, a, us⟩ := H.blocker K O ut uR
  obtain ⟨s', C, hs', hC, b, vs⟩ := H.blocker K O vt vR
  refine ⟨u, v, s, A, s', C, ut, vt, uv, uR, vR, hs, hs', fun e => ?_, hA, hC, a, us, b, vs, fun c h h' => H.opp O hs hA hs' hC ut vt uR vR uv a b h h'⟩
  subst e
  obtain rfl := H.mark hA hC
  exact H.not_both O hs hA ut vt uv a b

/-- A mark that blocks at `t`, and `R`, have no other common neighbour. -/
lemma Sys.blk_eq (H : Sys G) (O : One G x B y t R) {s : Finset V} {A w : V} (hs : s ∈ Rem G x B) (hA : Mark G x A s) (h : Blk G A s R t) (Rw : G.Adj R w)
    (Aw : G.Adj A w) (ws : w ∈ s) : False := by
  obtain ⟨u, ut, uR, Au, us⟩ := h
  exact us (H.sq (H.rest O.mR ut uR).2 Au Rw Aw (rem_ne O hs hA).symm ▸ ws)

lemma One.grp_eq (H : Sys G) (O : One G x B y t R) : grp G x B y = {t} := by
  ext s
  rw [mem_grp, Finset.mem_singleton]
  constructor
  · rintro ⟨-, sB, m, hm, a⟩; exact O.only s m hm sB a
  · rintro rfl; exact ⟨O.mR.un, O.tB, R, O.mR, O.adj⟩

lemma one_of (yB : y ∈ B) (yf : y ∈ fr G x) (h : (grp G x B y).card = 1) : ∃ t R, One G x B y t R := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
  have mt : t ∈ grp G x B y := by rw [ht]; simp
  obtain ⟨-, tB, R, hR, a⟩ := mem_grp.1 mt
  refine ⟨t, R, yB, yf, hR, tB, a, fun s m hm sB h => ?_⟩
  have : s ∈ grp G x B y := mem_grp.2 ⟨hm.un, sB, m, hm, h⟩
  rwa [ht, Finset.mem_singleton] at this

lemma Sys.rem_two (H : Sys G) (K : Spec G x B) (O : One G x B y t R) : 2 ≤ (Rem G x B).card := by
  obtain ⟨u, v, s, A, s', C, -, -, -, -, -, hs, hs', ne, -⟩ := H.pair K O
  have := Finset.card_le_card (show {s, s'} ⊆ Rem G x B by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
  rwa [Finset.card_pair ne] at this

end One

/-! ### The groups are not empty -/

lemma Sys.grp_card (H : Sys G) (K : Spec G x B) {b : V} (hb : b ∈ B) : 1 ≤ (grp G x B b).card := by
  rcases s_or_f K.un hb with h | h
  · obtain ⟨m, t, hm, a⟩ := K.par b ⟨K.un, h, hb⟩
    refine Finset.card_pos.2 ⟨t, mem_grp.2 ⟨hm.un, fun e => ?_, m, hm, a⟩⟩
    subst e
    exact a.ne (H.mark hm ⟨K.un, h, hb⟩)
  · obtain ⟨t, R, hR, tB, a, -⟩ := H.grp_pos K hb h
    exact Finset.card_pos.2 ⟨t, mem_grp.2 ⟨hR.un, tB, R, hR, a⟩⟩

/-! ### Exactly two remaining bases -/

/-- There are exactly two remaining bases `sA`, `sC`, with the marks `A`, `C`. -/
structure RemTwo (G : SimpleGraph V) (x : V) (B sA : Finset V) (A : V) (sC : Finset V) (C : V) : Prop where
  rA : sA ∈ Rem G x B
  mA : Mark G x A sA
  rC : sC ∈ Rem G x B
  mC : Mark G x C sC
  ne : sA ≠ sC
  all : ∀ s ∈ Rem G x B, s = sA ∨ s = sC

section Two
variable {y : V} {t : Finset V} {R : V} {sA sC : Finset V} {A C : V}

lemma RemTwo.symm (P : RemTwo G x B sA A sC C) : RemTwo G x B sC C sA A := ⟨P.rC, P.mC, P.rA, P.mA, P.ne.symm, fun s h => (P.all s h).symm⟩

lemma rem_two_of (K : Spec G x B) (h : (Rem G x B).card = 2) : ∃ sA A sC C, RemTwo G x B sA A sC C := by
  obtain ⟨s, s', ne, e⟩ := Finset.card_eq_two.1 h
  have h1 : s ∈ Rem G x B := by rw [e]; simp
  have h2 : s' ∈ Rem G x B := by rw [e]; simp
  obtain ⟨A, hA⟩ := K.mkd s (mem_Rem.1 h1).1 (mem_Rem.1 h1).2.1
  obtain ⟨C, hC⟩ := K.mkd s' (mem_Rem.1 h2).1 (mem_Rem.1 h2).2.1
  exact ⟨s, A, s', C, h1, hA, h2, hC, ne, fun z hz => by rw [e] at hz; simpa using hz⟩

/-- The two remaining marks block opposite alternatives of each single base. -/
theorem Sys.pair2 (H : Sys G) (K : Spec G x B) (O : One G x B y t R) (P : RemTwo G x B sA A sC C) : ∃ u v, u ∈ t ∧ v ∈ t ∧ u ≠ v ∧ u ≠ R ∧ v ≠ R ∧
    G.Adj A u ∧ u ∉ sA ∧ G.Adj C v ∧ v ∉ sC ∧ NoCN G A C := by
  obtain ⟨u, v, s, A', s', C', ut, vt, uv, uR, vR, hs, hs', ne, hA, hC, a, us, b, vs, n⟩ := H.pair K O
  rcases P.all s hs with rfl | rfl <;> rcases P.all s' hs' with rfl | rfl
  · exact absurd rfl ne
  · obtain rfl := H.mark hA P.mA; obtain rfl := H.mark hC P.mC
    exact ⟨u, v, ut, vt, uv, uR, vR, a, us, b, vs, n⟩
  · obtain rfl := H.mark hA P.mC; obtain rfl := H.mark hC P.mA
    exact ⟨v, u, vt, ut, uv.symm, vR, uR, b, vs, a, us, n.symm⟩
  · exact absurd rfl ne

lemma Sys.blkA (H : Sys G) (K : Spec G x B) (O : One G x B y t R) (P : RemTwo G x B sA A sC C) : Blk G A sA R t := by
  obtain ⟨u, v, ut, -, -, uR, -, a, us, -⟩ := H.pair2 K O P; exact ⟨u, ut, uR, a, us⟩

lemma Sys.noAC (H : Sys G) (K : Spec G x B) (O : One G x B y t R) (P : RemTwo G x B sA A sC C) : NoCN G A C := by
  obtain ⟨u, v, -, -, -, -, -, -, -, -, -, n⟩ := H.pair2 K O P; exact n

/-- The second step at `A`. -/
lemma Sys.next (H : Sys G) (K : Spec G x B) (O : One G x B y t R) (P : RemTwo G x B sA A sC C) {w : V} (ws : w ∈ sA) (wA : w ≠ A) :
    Obs G x B A w ∨ ∃ m ∈ qs G x y, ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m' ∧ G.Adj m' w := by
  obtain ⟨u, v, ut, vt, uv, uR, vR, a, us, b, vs, n⟩ := H.pair2 K O P
  refine H.step2 K O ut uR P.rA P.mA a us (fun s' A' hs' hA' a' _ => (P.all s' hs').resolve_right fun e => ?_) ws wA
  subst e
  obtain rfl := H.mark hA' P.mC
  exact H.not_both O P.rC P.mC ut vt uv a' b

/-- **What can obstruct the second step at `A`**: only marks of a group with more than one base. -/
lemma Sys.obs_grp (H : Sys G) (K : Spec G x B) (O : One G x B y t R) (P : RemTwo G x B sA A sC C) {w : V} (ws : w ∈ sA) (wA : w ≠ A) (h : Obs G x B A w) :
    ∃ b ∈ B, (∀ t' R', ¬One G x B b t' R') ∧ ∃ M T, Mark G x M T ∧ T ≠ B ∧ G.Adj M b ∧ G.Adj M w := by
  obtain ⟨M, T, hM, TB, MA, Mw⟩ := h
  have Aw := (H.rest P.mA ws wA).2
  by_cases r : T ∈ Rem G x B
  · rcases P.all T r with rfl | rfl
    · exact absurd (H.mark hM P.mA) MA
    · obtain rfl := H.mark hM P.mC
      exact (H.noAC K O P w Aw.symm Mw.symm).elim
  · rw [mem_Rem] at r; push Not at r
    obtain ⟨m, hm, b, bB, a⟩ := r hM.un TB
    obtain rfl := H.mark hm hM
    refine ⟨b, bB, fun t' R' O' => ?_, m, T, hM, TB, a, Mw⟩
    obtain rfl := O'.only T m hM TB a
    obtain rfl := H.mark hM O'.mR
    exact H.blk_eq O' P.rA P.mA (H.blkA K O' P) Mw Aw ws

/-- Two unobstructed alternatives of `A` need two free edges. -/
lemma two_free (H : Sys G) {s : Finset V} (hA : Mark G x A s) (h : ∀ w ∈ s, w ≠ A → ∃ m ∈ qs G x y, ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m' ∧ G.Adj m' w) :
    2 ≤ (qs G x y).card := by
  obtain ⟨w, w', ww, ws, ws', wA, wA', -⟩ := hA.others
  obtain ⟨m, hm, m1, s1, e1, f1, a1⟩ := h w ws wA
  obtain ⟨m2, hm2, m3, s3, e3, f3, a3⟩ := h w' ws' wA'
  have ne : m ≠ m2 := by
    rintro rfl
    obtain rfl := matching H.h4 H.nr (mem_qs.1 hm).1 s1 s3 e1 e3
    exact f1 s ⟨hA.un, s1, H.two hA.un ws ws' ww a1 a3⟩
  rw [← Finset.card_pair ne]
  exact Finset.card_le_card (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)

/-! ### Disjoint bases -/

lemma Sys.dis_grp (H : Sys G) (K : Spec G x B) {M M' b b' : V} {s s' : Finset V} (h : Mark G x M s) (h' : Mark G x M' s') (sB : s ≠ B) (sB' : s' ≠ B)
    (hb : b ∈ B) (hb' : b' ∈ B) (ne : b ≠ b') (a : G.Adj M b) (a' : G.Adj M' b') : Dis G x s s' := fun z zf zs zs' =>
  H.other K (K.nB h sB) (K.nB h' sB') a a' hb hb' ne.symm (H.rest h zs (sf h.s zf).symm).2 (H.rest h' zs' (sf h'.s zf).symm).2

lemma Sys.dis_B (H : Sys G) (K : Spec G x B) (O : One G x B y t R) : Dis G x B t := fun z zf zB zt =>
  H.y_not K O (H.uniq K (K.nB O.mR O.tB) (H.rest O.mR zt (sf O.mR.s zf).symm).2 O.adj zB O.yB ▸ zt)

lemma Sys.dis_rem (H : Sys G) {s : Finset V} (hs : s ∈ Rem G x B) (hA : Mark G x A s) : Dis G x B s := fun z zf zB zs =>
  (mem_Rem.1 hs).2.2 A hA z zB (H.rest hA zs (sf hA.s zf).symm).2

lemma Sys.dis_no (H : Sys G) {s s' : Finset V} (hA : Mark G x A s) (hC : Mark G x C s') (n : NoCN G A C) : Dis G x s s' := fun z zf zs zs' =>
  n z (H.rest hA zs (sf hA.s zf).symm).2.symm (H.rest hC zs' (sf hC.s zf).symm).2.symm

lemma Sys.dis_blk (H : Sys G) (O : One G x B y t R) {s : Finset V} (hs : s ∈ Rem G x B) (hA : Mark G x A s) (h : Blk G A s R t) : Dis G x t s := fun z zf zt zs =>
  H.blk_eq O hs hA h (H.rest O.mR zt (sf O.mR.s zf).symm).2 (H.rest hA zs (sf hA.s zf).symm).2 zs

/-- `B`, single bases and the two remaining bases are pairwise disjoint. -/
def Nice (G : SimpleGraph V) (x : V) (B sA sC t : Finset V) : Prop := t = B ∨ (∃ y R, One G x B y t R) ∨ t = sA ∨ t = sC

lemma Sys.nice (H : Sys G) (K : Spec G x B) (O : One G x B y t R) (P : RemTwo G x B sA A sC C) {s s' : Finset V} (h : Nice G x B sA sC s) (h' : Nice G x B sA sC s')
    (ne : s ≠ s') : Dis G x s s' := by
  rcases h with rfl | ⟨y1, R1, O1⟩ | rfl | rfl <;> rcases h' with rfl | ⟨y2, R2, O2⟩ | rfl | rfl
  · exact absurd rfl ne
  · exact H.dis_B K O2
  · exact H.dis_rem P.rA P.mA
  · exact H.dis_rem P.rC P.mC
  · exact (H.dis_B K O1).symm
  · refine H.dis_grp K O1.mR O2.mR O1.tB O2.tB O1.yB O2.yB (fun e => ne ?_) O1.adj O2.adj
    subst e; exact O2.only s R1 O1.mR O1.tB O1.adj
  · exact H.dis_blk O1 P.rA P.mA (H.blkA K O1 P)
  · exact H.dis_blk O1 P.rC P.mC (H.blkA K O1 P.symm)
  · exact (H.dis_rem P.rA P.mA).symm
  · exact (H.dis_blk O2 P.rA P.mA (H.blkA K O2 P)).symm
  · exact absurd rfl ne
  · exact H.dis_no P.mA P.mC (H.noAC K O P)
  · exact (H.dis_rem P.rC P.mC).symm
  · exact (H.dis_blk O2 P.rC P.mC (H.blkA K O2 P.symm)).symm
  · exact (H.dis_no P.mA P.mC (H.noAC K O P)).symm
  · exact absurd rfl ne

end Two

/-! ### The three members of `B` -/

lemma triple (uB : B ∈ unt G x) {b : V} (hb : b ∈ B) : ∃ b1 b2, B = {b1, b2, b} ∧ b1 ≠ b2 ∧ b1 ≠ b ∧ b2 ≠ b := by
  have hc : (B.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, (mem_bases.1 (mem_unt.1 uB).1).card_eq]
  obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 hc
  have hu := Finset.mem_erase.1 (show u ∈ B.erase b by rw [e]; simp)
  have hv := Finset.mem_erase.1 (show v ∈ B.erase b by rw [e]; simp)
  refine ⟨u, v, ?_, uv, hu.1, hv.1⟩
  rw [← Finset.insert_erase hb, e]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Six untouched bases, three choices** (section 3): `d ≥ 9`, `k ≥ 6`, `n ≥ 40`. -/
theorem Sys.six_free (H : Sys G) (K : Spec G x B) (fB : ∀ b ∈ B, b ∈ fr G x) (hD : (unt G x).card ≤ 6) :
    40 ≤ Fintype.card V ∧ 9 ≤ (nb G x).card ∧ 6 ≤ k G x ∧ (unt G x).card = 6 := by
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < B.card by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num)
  obtain ⟨b1, b2, hB, h12, h13, h23⟩ := triple K.un hb
  have m1 : b1 ∈ B := by simp [hB]
  have m2 : b2 ∈ B := by simp [hB]
  have sp := H.split K hB h12 h13 h23
  have g1 := H.grp_card K m1
  have g2 := H.grp_card K m2
  have g3 := H.grp_card K hb
  have r2 : 2 ≤ (Rem G x B).card := by
    by_contra hr
    have no : ∀ y ∈ B, (grp G x B y).card ≠ 1 := fun y hy e => by
      obtain ⟨t, R, O⟩ := one_of hy (fB y hy) e; exact hr (H.rem_two K O)
    have := no b1 m1; have := no b2 m2; have := no b hb
    omega
  obtain ⟨t1, R1, O1⟩ := one_of m1 (fB _ m1) (by omega)
  obtain ⟨t2, R2, O2⟩ := one_of m2 (fB _ m2) (by omega)
  obtain ⟨t3, R3, O3⟩ := one_of hb (fB _ hb) (by omega)
  obtain ⟨sA, A, sC, C, P⟩ := rem_two_of K (by omega)
  have ones : ∀ y ∈ B, ∃ t R, One G x B y t R := fun y hy => by
    rw [hB] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [⟨_, _, O1⟩, ⟨_, _, O2⟩, ⟨_, _, O3⟩]
  -- two free edges at each choice
  have q2 : ∀ y ∈ B, 2 ≤ (qs G x y).card := fun y hy => by
    obtain ⟨t, R, O⟩ := ones y hy
    refine two_free H P.mA fun w ws wA => (H.next K O P ws wA).resolve_left fun h => ?_
    obtain ⟨b, bB, no, -⟩ := H.obs_grp K O P ws wA h
    obtain ⟨t', R', O'⟩ := ones b bB
    exact no t' R' O'
  have sq : 6 ≤ ∑ y ∈ B, (qs G x y).card := by
    have := Finset.card_nsmul_le_sum B (fun y => (qs G x y).card) 2 q2
    rwa [(mem_bases.1 (mem_unt.1 K.un).1).card_eq] at this
  -- all bases are disjoint
  have nice : ∀ t ∈ unt G x, Nice G x B sA sC t := fun t ht => by
    by_cases e : t = B
    · exact .inl e
    by_cases r : t ∈ Rem G x B
    · exact .inr (.inr (P.all t r))
    · rw [mem_Rem] at r; push Not at r
      obtain ⟨m, hm, b, bB, a⟩ := r ht e
      obtain ⟨t', R', O'⟩ := ones b bB
      exact .inr (.inl ⟨b, R', O'.only t m hm e a ▸ O'⟩)
  have fc := (H.fr_card (B := B) (unt G x) (fun _ h => h) fun s hs t ht ne => H.nice K O1 P (nice s hs) (nice t ht) ne).2 K.un fB
  -- the marks
  have R12 : R1 ≠ R2 := fun e => h12 (H.uniq K (K.nB O1.mR O1.tB) O1.adj (e ▸ O2.adj) m1 m2)
  have R13 : R1 ≠ R3 := fun e => h13 (H.uniq K (K.nB O1.mR O1.tB) O1.adj (e ▸ O3.adj) m1 hb)
  have R23 : R2 ≠ R3 := fun e => h23 (H.uniq K (K.nB O2.mR O2.tB) O2.adj (e ▸ O3.adj) m2 hb)
  have AC : A ≠ C := fun e => by
    obtain ⟨u, v, ut, vt, uv, uR, vR, a, us, b, vs, n⟩ := H.pair2 K O1 P
    exact n u a.symm (e ▸ a.symm)
  have cM : ({R1, R2, R3, A, C} : Finset V).card = 5 := by
    simp [Finset.card_insert_of_notMem, R12, R13, R23, AC, (rem_ne O1 P.rA P.mA).symm, (rem_ne O1 P.rC P.mC).symm, (rem_ne O2 P.rA P.mA).symm, (rem_ne O2 P.rC P.mC).symm,
      (rem_ne O3 P.rA P.mA).symm, (rem_ne O3 P.rC P.mC).symm]
  have cG : ({R1, R2, R3} : Finset V).card = 3 := by simp [Finset.card_insert_of_notMem, R12, R13, R23]
  have tot := H.total K.un (Y := B) (fun y hy => ⟨hy, fB y hy⟩) {R1, R2, R3} {R1, R2, R3, A, C}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, m1, fB _ m1, O1.adj⟩, ⟨_, m2, fB _ m2, O2.adj⟩, ⟨_, hb, fB _ hb, O3.adj⟩])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, O3.mR⟩])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro m (rfl | rfl | rfl | rfl | rfl); exacts [⟨_, O1.mR⟩, ⟨_, O2.mR⟩, ⟨_, O3.mR⟩, ⟨_, P.mA⟩, ⟨_, P.mC⟩])
  have kk := H.q_le_k K.un (Y := B) (fun y hy => ⟨hy, fB y hy⟩)
  rw [cM, cG] at tot
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end SecondSphere
