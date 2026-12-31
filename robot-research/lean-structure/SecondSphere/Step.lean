import SecondSphere.Cost

/-! # One and two steps of repair (052h, section 2) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B : Finset V}

lemma ind2 {a b : V} (h : ¬G.Adj a b) : ∀ y ∈ ({a, b} : Finset V), ∀ y' ∈ ({a, b} : Finset V), ¬G.Adj y y' := by
  have h' : ¬G.Adj b a := fun e => h e.symm
  simp [h, h']

lemma ind3 {a b c : V} (h1 : ¬G.Adj a b) (h2 : ¬G.Adj a c) (h3 : ¬G.Adj b c) :
    ∀ y ∈ ({a, b, c} : Finset V), ∀ y' ∈ ({a, b, c} : Finset V), ¬G.Adj y y' := by
  have h1' : ¬G.Adj b a := fun e => h1 e.symm
  have h2' : ¬G.Adj c a := fun e => h2 e.symm
  have h3' : ¬G.Adj c b := fun e => h3 e.symm
  simp [h1, h2, h3, h1', h2', h3']

/-- The *remaining* bases: untouched, not `B`, the mark not joined to a member of `B`.  (In case 2 the bases with the mark `h` are not remaining.) -/
noncomputable def Rem (G : SimpleGraph V) (x : V) (B : Finset V) : Finset (Finset V) := {t ∈ unt G x | t ≠ B ∧ ∀ m, Mark G x m t → ∀ b ∈ B, ¬G.Adj m b}

/-- The *group* of `b`: the untouched bases other than `B` whose mark is joined to `b`.  In case 2 the group of `h'` consists of the bases with the mark `h`. -/
noncomputable def grp (G : SimpleGraph V) (x : V) (B : Finset V) (b : V) : Finset (Finset V) := {t ∈ unt G x | t ≠ B ∧ ∃ m, Mark G x m t ∧ G.Adj m b}

/-- The *free* edges at `y`, given by the end joined to `y`: no end is a mark. -/
noncomputable def qs (G : SimpleGraph V) (x y : V) : Finset V :=
  {m | m ∈ second G x ∧ Free G x m ∧ G.Adj m y ∧ ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m'}

/-- `w` is joined to a mark other than `A`. -/
def Obs (G : SimpleGraph V) (x : V) (B : Finset V) (A w : V) : Prop := ∃ C t, Mark G x C t ∧ t ≠ B ∧ C ≠ A ∧ G.Adj C w

/-- The group of the choice `y` in `B` is the single base `t`, with the mark `R`. -/
structure One (G : SimpleGraph V) (x : V) (B : Finset V) (y : V) (t : Finset V) (R : V) : Prop where
  yB : y ∈ B
  yf : y ∈ fr G x
  mR : Mark G x R t
  tB : t ≠ B
  adj : G.Adj R y
  only : ∀ t' m, Mark G x m t' → t' ≠ B → G.Adj m y → t' = t

lemma mem_Rem {s : Finset V} : s ∈ Rem G x B ↔ s ∈ unt G x ∧ s ≠ B ∧ ∀ m, Mark G x m s → ∀ b ∈ B, ¬G.Adj m b := by simp [Rem]
lemma mem_grp {s : Finset V} {b : V} : s ∈ grp G x B b ↔ s ∈ unt G x ∧ s ≠ B ∧ ∃ m, Mark G x m s ∧ G.Adj m b := by simp [grp]
lemma mem_qs {m y : V} : m ∈ qs G x y ↔ m ∈ second G x ∧ Free G x m ∧ G.Adj m y ∧ ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m' := by simp [qs]

lemma Spec.nB (K : Spec G x B) {M : V} {t : Finset V} (h : Mark G x M t) (tB : t ≠ B) : M ∉ B := fun hb => tB (K.uni M t hb h)

lemma Sys.uniq (H : Sys G) (K : Spec G x B) {M b b' : V} (hM : M ∉ B) (h : G.Adj M b) (h' : G.Adj M b') (hb : b ∈ B) (hb' : b' ∈ B) : b = b' := by
  by_contra e; exact hM (H.two K.un hb hb' e h h')

/-- Marks of different groups are not joined to a common vertex: no mark of another group blocks an alternative. -/
lemma Sys.other (H : Sys G) (K : Spec G x B) {R M y b u : V} (hR : R ∉ B) (hM : M ∉ B) (Ry : G.Adj R y) (Mb : G.Adj M b) (yB : y ∈ B) (bB : b ∈ B)
    (ne : b ≠ y) (Ru : G.Adj R u) (Mu : G.Adj M u) : False := by
  by_cases uy : u = y
  · subst uy; exact ne (H.uniq K hM Mb Mu bB yB)
  exact H.pent Mu Ru.symm Ry (unt_adj K.un yB bB ne.symm) Mb.symm (fun e => ne (H.uniq K hM Mb (e ▸ Ry) bB yB)) (fun e => hM (e ▸ yB)) uy
    (fun e => uy (H.uniq K hR Ru Ry (e ▸ bB) yB)) (fun e => hR (e ▸ bB))

/-- **A set of farther vertices with a common neighbour never blocks an edge**, so a base must lose its mark. -/
lemma Sys.star (H : Sys G) (K : Spec G x B) (Y : Finset V) (hY : ∀ y ∈ Y, y ∈ fr G x) (ind : ∀ y ∈ Y, ∀ y' ∈ Y, ¬G.Adj y y') {c : V} (hc : ∀ y ∈ Y, G.Adj c y)
    (hit : (∃ y ∈ Y, y ∈ B) ∨ ∃ h', Mark G x h' B ∧ ∀ h t, Mark G x h t → G.Adj h h' → ∃ y ∈ Y, y ∈ t) :
    ∃ t m, Mark G x m t ∧ (∀ y ∈ Y, y ∉ t) ∧ ∃ y ∈ Y, G.Adj y m := by
  refine (K.rep Y hY ind hit).resolve_left ?_
  rintro ⟨m, m', hm, hm', e, ⟨y, hy, a⟩, ⟨y', hy', b⟩⟩
  exact H.no_edge hm hm' e (hY y hy) (hY y' hy') a b (hc y hy) (hc y' hy')

/-- **`a_y ≥ 1`**: more exactly, a base of the group of `y` does not contain `y`. -/
lemma Sys.grp_pos (H : Sys G) (K : Spec G x B) {y : V} (yB : y ∈ B) (yf : y ∈ fr G x) : ∃ t R, Mark G x R t ∧ t ≠ B ∧ G.Adj R y ∧ y ∉ t := by
  obtain ⟨p, hp⟩ : ∃ p, G.Adj p y := by
    have : 1 < B.card := by rw [(mem_bases.1 (mem_unt.1 K.un).1).card_eq]; norm_num
    obtain ⟨p, pB, py⟩ := Finset.exists_mem_ne this y
    exact ⟨p, unt_adj K.un pB yB py⟩
  obtain ⟨t, m, h, d, y', hy', a⟩ := H.star K {y} (by simpa using yf) (by simp) (c := p) (by simpa using hp) (.inl ⟨y, by simp, yB⟩)
  simp only [Finset.mem_singleton, forall_eq] at hy' d
  subst hy'
  exact ⟨t, m, h, fun e => d (e ▸ yB), a.symm, d⟩

section One
variable {y : V} {t : Finset V} {R : V}

lemma Sys.y_not (H : Sys G) (K : Spec G x B) (O : One G x B y t R) : y ∉ t := by
  obtain ⟨t', R', h, tB, a, n⟩ := H.grp_pos K O.yB O.yf
  exact O.only t' R' h tB a ▸ n

lemma Sys.yu (H : Sys G) (K : Spec G x B) (O : One G x B y t R) {u : V} (ut : u ∈ t) (uR : u ≠ R) : ¬G.Adj y u := fun a =>
  H.y_not K O (H.two O.mR.un O.mR.mem ut uR.symm O.adj.symm a)

/-- **One step** (section 2): each alternative `u` of a single base has a blocker: a remaining mark joined to `u`, of a base that does not contain `u`. -/
theorem Sys.blocker (H : Sys G) (K : Spec G x B) (O : One G x B y t R) {u : V} (ut : u ∈ t) (uR : u ≠ R) :
    ∃ s A, s ∈ Rem G x B ∧ Mark G x A s ∧ G.Adj A u ∧ u ∉ s := by
  have fu := H.rest O.mR ut uR
  have yu := H.yu K O ut uR
  obtain ⟨s, A, hA, d, z, hz, a⟩ := H.star K {y, u} (by simp [O.yf, fu.1]) (ind2 yu) (c := R) (by simp [O.adj, fu.2])
    (.inl ⟨y, by simp, O.yB⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz d
  have sB : s ≠ B := fun e => d.1 (e ▸ O.yB)
  have ny : ¬G.Adj A y := fun h => d.2 (O.only s A hA sB h ▸ ut)
  obtain rfl : z = u := hz.resolve_left fun e => ny (e ▸ a.symm)
  refine ⟨s, A, mem_Rem.2 ⟨hA.un, sB, fun m hm b bB mb => ?_⟩, hA, a.symm, d.2⟩
  obtain rfl := H.mark hm hA
  exact H.other K (K.nB O.mR O.tB) (K.nB hA sB) O.adj mb O.yB bB (fun e => ny (e ▸ mb)) fu.2 a.symm

lemma rem_ne (O : One G x B y t R) {s : Finset V} {A : V} (hs : s ∈ Rem G x B) (hA : Mark G x A s) : A ≠ R := fun e =>
  (mem_Rem.1 hs).2.2 A hA y O.yB (e ▸ O.adj)

/-- Only `R` is joined to both alternatives. -/
lemma Sys.not_both (H : Sys G) (O : One G x B y t R) {s : Finset V} {A u v : V} (hs : s ∈ Rem G x B) (hA : Mark G x A s) (ut : u ∈ t) (vt : v ∈ t) (uv : u ≠ v)
    (a : G.Adj A u) (b : G.Adj A v) : False :=
  rem_ne O hs hA (H.mark ⟨O.mR.un, hA.s, H.two O.mR.un ut vt uv a b⟩ O.mR)

/-- Blockers of opposite alternatives have no common neighbour. -/
lemma Sys.opp (H : Sys G) (O : One G x B y t R) {s s' : Finset V} {A C u v c : V} (hs : s ∈ Rem G x B) (hA : Mark G x A s) (hs' : s' ∈ Rem G x B) (hC : Mark G x C s')
    (ut : u ∈ t) (vt : v ∈ t) (uR : u ≠ R) (vR : v ≠ R) (uv : u ≠ v) (a : G.Adj A u) (b : G.Adj C v) (cA : G.Adj c A) (cC : G.Adj c C) : False :=
  H.path3 hA.s hC.s (H.rest O.mR ut uR).1 (H.rest O.mR vt vR).1 (fun e => H.not_both O hs hA ut vt uv a (e ▸ b)) a (unt_adj O.mR.un ut vt uv) b.symm
    (fun h => H.not_both O hs hA ut vt uv a h) (fun h => H.not_both O hs' hC ut vt uv h b) cA cC

/-- **Two steps** (section 2): if the bases blocked at `u` are the single base `s`, with the mark `A`, then each alternative `w` in `s` is joined to a mark other than `A`, or `y` and `w`
block the two ends of a free edge. -/
theorem Sys.step2 (H : Sys G) (K : Spec G x B) (O : One G x B y t R) {u : V} (ut : u ∈ t) (uR : u ≠ R) {s : Finset V} {A : V} (hs : s ∈ Rem G x B) (hA : Mark G x A s)
    (Au : G.Adj A u) (us : u ∉ s) (only : ∀ s' A', s' ∈ Rem G x B → Mark G x A' s' → G.Adj A' u → u ∉ s' → s' = s) {w : V} (ws : w ∈ s) (wA : w ≠ A) :
    Obs G x B A w ∨ ∃ m ∈ qs G x y, ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m' ∧ G.Adj m' w := by
  have fu := H.rest O.mR ut uR
  have fw := H.rest hA ws wA
  have yu := H.yu K O ut uR
  have AR := rem_ne O hs hA
  have ynt := H.y_not K O
  have uw : u ≠ w := fun e => us (e ▸ ws)
  have nuw : ¬G.Adj u w := fun a => us (H.two hA.un hA.mem ws wA.symm Au.symm a)
  have uy : u ≠ y := fun e => ynt (e ▸ ut)
  have yw' : y ≠ w := fun e => (mem_Rem.1 hs).2.2 A hA y O.yB (e ▸ fw.2)
  have nyw : ¬G.Adj y w := fun a => H.pent O.adj.symm fu.2 Au.symm fw.2 a.symm uy.symm (sf hA.s O.yf).symm AR.symm (sf O.mR.s fw.1) uw
  have nRA : ¬G.Adj R A := fun a => H.no_third O.mR.s hA.s a fu.1 fu.2.symm Au.symm
  have ff := K.rep {y, u, w} (by simp [O.yf, fu.1, fw.1])
    (ind3 yu nyw nuw) (.inl ⟨y, by simp, O.yB⟩)
  -- an edge blocked by `y` and `w`
  have edge : ∀ m m', m ∈ second G x → m' ∈ second G x → G.Adj m m' → G.Adj y m → G.Adj w m' → Obs G x B A w ∨ ∃ m ∈ qs G x y, ∃ m' ∈ second G x, G.Adj m m' ∧ Free G x m' ∧ G.Adj m' w := by
    intro m m' hm hm' e ym wm'
    by_cases f' : Free G x m'
    · refine .inr ⟨m, mem_qs.2 ⟨hm, fun t3 h3 => ?_, ym.symm, m', hm', e, f'⟩, m', hm', e, f', wm'.symm⟩
      by_cases e3 : t3 = B
      · subst e3
        obtain ⟨h, th, hh, a⟩ := K.par m h3
        exact f' th (matching H.h4 H.nr hm hh.s hm' a.symm e ▸ hh)
      · obtain rfl := O.only t3 m h3 e3 ym.symm
        obtain rfl := H.mark h3 O.mR
        exact H.pent e.symm fu.2 Au.symm fw.2 wm' (sf hm' fu.1) (fun e' => nRA (e' ▸ e)) AR.symm (sf hm fw.1) uw
    · left
      unfold Free at f'; push Not at f'
      obtain ⟨t', h'⟩ := f'
      refine ⟨m', t', h', fun e' => ?_, fun e' => ?_, wm'.symm⟩
      · subst e'
        exact H.no_third hm hm' e O.yf ym (unt_adj K.un O.yB h'.mem (sf hm' O.yf).symm)
      · subst e'
        exact H.pent ym.symm O.adj.symm fu.2 Au.symm e.symm (fun e' => nRA (e' ▸ e)) (sf hm fu.1) uy.symm (sf hA.s O.yf).symm AR.symm
  rcases ff with ⟨m, m', hm, hm', e, ⟨z, hz, a⟩, ⟨z', hz', b⟩⟩ | ⟨t', C, hC, d, z, hz, a⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    have nyu : ∀ {m m' z z'}, m ∈ second G x → m' ∈ second G x → G.Adj m m' → (z = y ∨ z = u) → (z' = y ∨ z' = u) → G.Adj z m → G.Adj z' m' → False := by
      intro m m' z z' hm hm' e h h' a b
      have k : ∀ z, z = y ∨ z = u → z ∈ fr G x ∧ G.Adj R z := by rintro z (rfl | rfl); exacts [⟨O.yf, O.adj⟩, fu]
      exact H.no_edge hm hm' e (k z h).1 (k z' h').1 a b (k z h).2 (k z' h').2
    have nuw : ∀ {m m' z z'}, m ∈ second G x → m' ∈ second G x → G.Adj m m' → (z = u ∨ z = w) → (z' = u ∨ z' = w) → G.Adj z m → G.Adj z' m' → False := by
      intro m m' z z' hm hm' e h h' a b
      have k : ∀ z, z = u ∨ z = w → z ∈ fr G x ∧ G.Adj A z := by rintro z (rfl | rfl); exacts [⟨fu.1, Au⟩, fw]
      exact H.no_edge hm hm' e (k z h).1 (k z' h').1 a b (k z h).2 (k z' h').2
    rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl
    · exact (nyu hm hm' e (.inl rfl) (.inl rfl) a b).elim
    · exact (nyu hm hm' e (.inl rfl) (.inr rfl) a b).elim
    · exact edge m m' hm hm' e a b
    · exact (nyu hm hm' e (.inr rfl) (.inl rfl) a b).elim
    · exact (nyu hm hm' e (.inr rfl) (.inr rfl) a b).elim
    · exact (nuw hm hm' e (.inl rfl) (.inr rfl) a b).elim
    · exact edge m' m hm' hm e.symm b a
    · exact (nuw hm hm' e (.inr rfl) (.inl rfl) a b).elim
    · exact (nuw hm hm' e (.inr rfl) (.inr rfl) a b).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz d
    have tB : t' ≠ B := fun e => d.1 (e ▸ O.yB)
    have ny : ¬G.Adj C y := fun h => d.2.1 (O.only t' C hC tB h ▸ ut)
    have nu : ¬G.Adj C u := fun h => by
      have : t' ∈ Rem G x B := mem_Rem.2 ⟨hC.un, tB, fun m hm b bB mb => by
        obtain rfl := H.mark hm hC
        exact H.other K (K.nB O.mR O.tB) (K.nB hC tB) O.adj mb O.yB bB (fun e => ny (e ▸ mb)) fu.2 h⟩
      exact d.2.2 (only t' C this hC h d.2.1 ▸ ws)
    rcases hz with rfl | rfl | rfl
    · exact absurd a.symm ny
    · exact absurd a.symm nu
    · exact .inl ⟨C, t', hC, tB, fun e => nu (e ▸ Au), a.symm⟩

end One

end SecondSphere
