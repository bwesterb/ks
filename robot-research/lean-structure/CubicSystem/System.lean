import CubicSystem.Model

/-!
# No colouring (by hand), and every ray, base and extra right angle is needed (kernel)
-/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings

namespace CubicSystem

/-! ### Bases as numbers -/

/-- The bits of a base. -/
def bmask (b : Fin 3 → Ray) : ℕ := 2 ^ code (b 0) ||| 2 ^ code (b 1) ||| 2 ^ code (b 2)

theorem bmask_bit (b : Fin 3 → Ray) (v : Ray) : (bmask b).testBit (code v) = true ↔ ∃ i, b i = v := by
  simp only [bmask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, Fin.exists_fin_succ]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (code_inj h)
    · exact Or.inr (Or.inl (code_inj h))
    · exact Or.inr (Or.inr (Or.inl (code_inj h)))
  · rintro (h | h | h | ⟨i, -⟩)
    · exact Or.inl (Or.inl (congrArg code h))
    · exact Or.inl (Or.inr (congrArg code h))
    · exact Or.inr (congrArg code h)
    · exact i.elim0

/-- The sixteen bases as numbers. -/
def baseBits : List ℕ := [7, 2359297, 150994945, 9663676417, 1096, 137439088640, 4718594, 301989890, 19327352834, 2192, 274877947904, 9437188, 603979780, 38654705668, 800, 68719558656]

set_option maxRecDepth 100000 in
theorem baseBits_eq : bases.map bmask = baseBits := by decide +kernel

theorem bmask_mem {b : Fin 3 → Ray} (h : b ∈ bases) : bmask b ∈ baseBits := baseBits_eq ▸ List.mem_map_of_mem h

/-! ### Section 2: no colouring -/

/-- The cyclic symmetry. -/
def rot (v : Ray) : Ray := (v.1, v.2 + 1)

set_option maxRecDepth 100000 in
theorem rot_listed : ∀ k i l j, Listed (k, i) (l, j) → Listed (rot (k, i)) (rot (l, j)) := by decide +kernel

def rotBits : List ℕ := [7, 4718594, 301989890, 19327352834, 2192, 274877947904, 9437188, 603979780, 38654705668, 800, 68719558656, 2359297, 150994945, 9663676417, 1096, 137439088640]

set_option maxRecDepth 100000 in
theorem rotBits_eq : bases.map (fun b => bmask fun i => rot (b i)) = rotBits := by decide +kernel

theorem rotBits_sub : ∀ x ∈ rotBits, x ∈ baseBits := by decide +kernel

theorem rot_bases {b : Fin 3 → Ray} (hb : b ∈ bases) : ∃ b' ∈ bases, ∀ i, ∃ j, rot (b j) = b' i := by
  have h := rotBits_sub _ (rotBits_eq ▸ List.mem_map_of_mem (f := fun b : Fin 3 → Ray => bmask fun i => rot (b i)) hb)
  rw [← baseBits_eq] at h
  obtain ⟨b', hb', e⟩ := List.mem_map.1 h
  exact ⟨b', hb', fun i => (bmask_bit (fun i => rot (b i)) (b' i)).1 (e ▸ (bmask_bit b' _).2 ⟨i, rfl⟩)⟩

theorem Colours.rot {c : Set Ray} (h : Colours bases c) : Colours bases {v | rot v ∈ c} := by
  refine ⟨fun v hv w hw a => h.indep _ hv _ hw (rot_listed _ _ _ _ a), fun b hb => ?_⟩
  obtain ⟨b', hb', e⟩ := rot_bases hb
  obtain ⟨i, hi⟩ := h.hit b' hb'
  obtain ⟨j, hj⟩ := e i
  exact ⟨j, by rw [Set.mem_ofPred_eq, hj]; exact hi⟩

/-- `lst`: a concrete right angle. -/
macro "lst" : term => `(by decide +kernel)

/-- **`e₀` is 1: contradiction.**  The two cases of the text. -/
theorem e0_ne_one {c : Set Ray} (h : Colours bases c) : e 0 ∉ c := by
  intro he
  have n : ∀ {v w : Ray}, v ∈ c → Listed v w → w ∉ c := fun hv a hw => h.indep _ hv _ hw a
  have m : ∀ x y z : Ray, ![x, y, z] ∈ bases → x ∉ c → y ∉ c → z ∈ c := by
    intro x y z hb hx hy
    obtain ⟨i, hi⟩ := h.hit _ hb
    fin_cases i
    · exact absurd hi hx
    · exact absurd hi hy
    · exact hi
  have m' : ∀ x y z : Ray, ![x, y, z] ∈ bases → x ∉ c → z ∉ c → y ∈ c := by
    intro x y z hb hx hy
    by_contra k; exact hy (m x y z hb hx k)
  have m'' : ∀ x y z : Ray, ![x, y, z] ∈ bases → y ∉ c → z ∉ c → x ∈ c := by
    intro x y z hb hx hy
    by_contra k; exact hy (m x y z hb k hx)
  have e1 : e 1 ∉ c := n he lst
  have e2 : e 2 ∉ c := n he lst
  have s0 : s 0 ∉ c := n he lst
  by_cases D2 : D 2 ∈ c
  · -- first case
    have p2 : p 2 ∉ c := n D2 lst
    have P1 : P 1 ∉ c := n D2 lst
    have p1 : p 1 ∈ c := m' (e 1) (p 1) (P 1) lst e1 P1
    have P2 : P 2 ∈ c := m (e 2) (p 2) (P 2) lst e2 p2
    have C2 : C 2 ∈ c := m (A 1) (B 1) (C 2) lst (n p1 lst) (n P2 lst)
    have r2 : r 2 ∉ c := n C2 lst
    have s1 : s 1 ∉ c := n C2 lst
    have E2 : E' 2 ∈ c := m' (D 0) (E' 2) (s 1) lst (n P2 lst) s1
    have q2 : q 2 ∉ c := n E2 lst
    have Q2 : Q 2 ∈ c := m (e 2) (q 2) (Q 2) lst e2 q2
    have R2 : R 2 ∈ c := m (e 2) (r 2) (R 2) lst e2 r2
    have A0 : A 0 ∈ c := m'' (A 0) (B 0) (C 1) lst (n Q2 lst) (n R2 lst)
    have q1 : q 1 ∉ c := n A0 lst
    have Q1 : Q 1 ∈ c := m (e 1) (q 1) (Q 1) lst e1 q1
    have s2 : s 2 ∈ c := m (D 1) (E' 0) (s 2) lst (n p1 lst) (n Q1 lst)
    exact n s2 lst (m (A 2) (B 2) (C 0) lst (n p1 lst) (n Q1 lst))
  · -- second case
    have E1 : E' 1 ∈ c := m' (D 2) (E' 1) (s 0) lst D2 s0
    have q1 : q 1 ∉ c := n E1 lst
    have Q2 : Q 2 ∉ c := n E1 lst
    have Q1 : Q 1 ∈ c := m (e 1) (q 1) (Q 1) lst e1 q1
    have q2 : q 2 ∈ c := m' (e 2) (q 2) (Q 2) lst e2 Q2
    have p2 : p 2 ∈ c := by
      by_contra p2
      have P2 : P 2 ∈ c := m (e 2) (p 2) (P 2) lst e2 p2
      have s1 : s 1 ∈ c := m (D 0) (E' 2) (s 1) lst (n P2 lst) (n q2 lst)
      exact n s1 lst (m (A 1) (B 1) (C 2) lst (n q2 lst) (n P2 lst))
    have C0 : C 0 ∈ c := m (A 2) (B 2) (C 0) lst (n p2 lst) (n Q1 lst)
    have R1 : R 1 ∉ c := n C0 lst
    have r1 : r 1 ∈ c := m' (e 1) (r 1) (R 1) lst e1 R1
    have s2 : s 2 ∉ c := n C0 lst
    have D1 : D 1 ∈ c := m'' (D 1) (E' 0) (s 2) lst (n Q1 lst) s2
    have p1 : p 1 ∉ c := n D1 lst
    have P1 : P 1 ∈ c := m (e 1) (p 1) (P 1) lst e1 p1
    exact n r1 lst (m (A 0) (B 0) (C 1) lst (n p2 lst) (n P1 lst))

/-- **No colouring.** -/
theorem no_colouring (c : Set Ray) : ¬Colours bases c := by
  intro h
  obtain ⟨i, hi⟩ := h.hit ![e 0, e 1, e 2] (by decide +kernel)
  have a := e0_ne_one h
  have b := e0_ne_one h.rot
  have d := e0_ne_one h.rot.rot
  fin_cases i
  · exact a hi
  · exact b hi
  · exact d hi

/-- **The 39 rays are a Kochen-Specker system.** -/
theorem isKS : IsKS ray := by
  refine ⟨ne_zero, not_parallel, fun c hc => ?_⟩
  have := no_colouring c
  by_contra h
  refine this ⟨fun v hv w hw a => hc v hv w hw a.ne ((orth_iff a.ne).2 a), fun b hb => ?_⟩
  by_contra k
  push Not at k
  have l := base_listed b hb
  have l1 := l 0 1 (by decide); have l2 := l 0 2 (by decide); have l3 := l 1 2 (by decide)
  exact h ⟨b 0, b 1, b 2, l1.ne, l2.ne, l3.ne, (orth_iff l1.ne).2 l1, (orth_iff l2.ne).2 l2, (orth_iff l3.ne).2 l3, k 0, k 1, k 2⟩

/-! ### Certificates: sets of rays as numbers -/

/-- The rays whose bit is set. -/
def ofBits (m : ℕ) : Set Ray := {v | m.testBit (code v) = true}

/-- The neighbours of ray number `a` in `m`. -/
def nb (m a : ℕ) : ℕ := (pairsMask >>> (39 * a)) &&& m

theorem nb_bit (m : ℕ) (v w : Ray) : (nb m (code v)).testBit (code w) = true ↔ Listed v w ∧ w ∈ ofBits m := by
  rw [nb, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, listed_iff]; rfl

theorem hit_of_and {b : Fin 3 → Ray} {m : ℕ} (h : bmask b &&& m ≠ 0) : ∃ i, b i ∈ ofBits m := by
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [bmask, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hn
  obtain ⟨(h | h) | h, hm⟩ := hn
  · exact ⟨0, by rw [← h] at hm; exact hm⟩
  · exact ⟨1, by rw [← h] at hm; exact hm⟩
  · exact ⟨2, by rw [← h] at hm; exact hm⟩

/-- `m` has no two members at a right angle. -/
def Free (m : ℕ) : Prop := ∀ a < 39, m.testBit a = true → nb m a = 0

instance (m : ℕ) : Decidable (Free m) := inferInstanceAs (Decidable (∀ a < 39, m.testBit a = true → nb m a = 0))

theorem Free.indep {m : ℕ} (h : Free m) : ∀ v ∈ ofBits m, ∀ w ∈ ofBits m, ¬Listed v w := by
  intro v hv w hw a
  have := (nb_bit m v w).2 ⟨a, hw⟩
  rw [h _ (code_lt v) hv] at this
  simp at this

/-- For every ray a colouring of the others. -/
def rayCert : List (ℕ × ℕ) :=
  [(0, 4363203010), (1, 4363203009), (2, 2181616065), (3, 37086742785), (4, 143991030081), (5, 281657544897), (6, 37086742785), (7, 143991030081), (8, 281657544897), (9, 281657544897), (10, 37086742785), (11, 143991030081), (12, 36616849729), (13, 6779638465), (14, 6544724417), (15, 6779638465), (16, 6544724417), (17, 36616849729), (18, 5453722050), (19, 22053807153), (20, 6543692225), (21, 5453722050), (22, 22053807153), (23, 6543692225), (24, 5916246074), (25, 6511235521), (26, 36549871937), (27, 5916246074), (28, 6511235521), (29, 36549871937), (30, 34564315714), (31, 4635833985), (32, 17759390977), (33, 34564315714), (34, 4635833985), (35, 17759390977), (36, 6544724417), (37, 36616849729), (38, 6779638465)]
/-- For every base a set that meets all others. -/
def baseCert : List (ℕ × ℕ) :=
  [(7, 488671805888), (2359297, 5453722050), (150994945, 5916246074), (9663676417, 34564315714), (1096, 37086742785), (137439088640, 36616849729), (4718594, 22053807153), (301989890, 6511235521), (19327352834, 4635833985), (2192, 143991030081), (274877947904, 6779638465), (9437188, 6543692225), (603979780, 36549871937), (38654705668, 17759390977), (800, 281657544897), (68719558656, 6544724417)]
/-- For every extra right angle a set that violates it only. -/
def extraCert : List (ℕ × ℕ × ℕ) :=
  [(0, 36, 75264201153), (3, 18, 35995937034), (3, 25, 37086742793), (3, 20, 6783316617), (6, 22, 6783316673), (6, 29, 37086742849), (9, 30, 35638057538), (9, 34, 21815703169), (9, 38, 281657545409), (12, 18, 5453984194), (12, 23, 36616853825), (15, 24, 12972036802), (15, 28, 6779671233), (1, 37, 142892933570), (4, 19, 22054356241), (4, 26, 144229605433), (4, 18, 5931164946), (7, 23, 143991030209), (7, 27, 13089477314), (10, 31, 6783317633), (10, 35, 52119129345), (10, 36, 74643285378), (13, 19, 6779646657), (13, 21, 12972012226), (16, 25, 6544789953), (16, 29, 7260545081), (2, 38, 278150398404), (5, 20, 21815702689), (5, 24, 280810897466), (5, 19, 312199497769), (8, 21, 280333717954), (8, 28, 281657545153), (11, 32, 22054358273), (11, 33, 43154250306), (11, 37, 174055803201), (14, 20, 6544740801), (14, 22, 22058001457), (17, 26, 36616980801), (17, 27, 6050463802)]

set_option maxRecDepth 100000 in
theorem ray_check : ∀ z ∈ rayCert, z.2.testBit z.1 = false ∧ Free z.2 ∧
    ∀ b ∈ baseBits, b.testBit z.1 = false → b &&& z.2 ≠ 0 := by decide +kernel

theorem rayCert_fst : rayCert.map Prod.fst = List.range 39 := by decide +kernel

/-- **Every ray is needed**: without `v` (and the bases through `v`) there is a colouring. -/
theorem ray_needed (v : Ray) : ∃ c : Set Ray, v ∉ c ∧ (∀ a ∈ c, ∀ b ∈ c, ¬Listed a b) ∧
    ∀ b ∈ bases, (∀ i, b i ≠ v) → ∃ i, b i ∈ c := by
  obtain ⟨⟨a, m⟩, hz, rfl : a = code v⟩ := List.mem_map.1 (rayCert_fst ▸ List.mem_range.2 (code_lt v))
  obtain ⟨h1, h2, h3⟩ := ray_check _ hz
  refine ⟨ofBits m, fun h => ?_, h2.indep, fun b hb hv => hit_of_and (h3 _ (bmask_mem hb) ?_)⟩
  · have h' : m.testBit (code v) = true := h
    exact absurd (h1.symm.trans h') (by simp)
  · by_contra k
    obtain ⟨i, hi⟩ := (bmask_bit b v).1 (by simpa using k)
    exact hv i hi

set_option maxRecDepth 100000 in
theorem base_check : ∀ z ∈ baseCert, Free z.2 ∧ ∀ b ∈ baseBits, b ≠ z.1 → b &&& z.2 ≠ 0 := by decide +kernel

theorem baseCert_fst : baseCert.map Prod.fst = baseBits ∧ baseBits.Nodup := by decide +kernel

/-- **Every base is needed**, with all right angles kept. -/
theorem base_needed {a : Fin 3 → Ray} (ha : a ∈ bases) : ∃ c : Set Ray, (∀ v ∈ c, ∀ w ∈ c, ¬Listed v w) ∧
    ∀ b ∈ bases, b ≠ a → ∃ i, b i ∈ c := by
  obtain ⟨⟨a', m⟩, hz, rfl : a' = bmask a⟩ := List.mem_map.1 (baseCert_fst.1 ▸ bmask_mem ha)
  obtain ⟨h1, h2⟩ := base_check _ hz
  refine ⟨_, h1.indep, fun b hb ne => hit_of_and (h2 _ (bmask_mem hb) fun e => ne ?_)⟩
  exact List.inj_on_of_nodup_map (baseBits_eq ▸ baseCert_fst.2) hb ha e

set_option maxRecDepth 100000 in
theorem extra_check : ∀ z ∈ extraCert, (∀ a < 39, z.2.2.testBit a = true →
    nb z.2.2 a = if a = z.1 then 2 ^ z.2.1 else if a = z.2.1 then 2 ^ z.1 else 0) ∧
    ∀ b ∈ baseBits, b &&& z.2.2 ≠ 0 := by decide +kernel

theorem extraCert_fst : extra.map (fun a => (code a.1, code a.2)) = extraCert.map fun z => (z.1, z.2.1) := by decide +kernel

/-- **Every one of the 39 right angles outside bases is needed**: a set that meets every base and has two orthogonal
members only at this pair. -/
theorem extra_needed {a : Ray × Ray} (ha : a ∈ extra) : ∃ c : Set Ray, (∀ v ∈ c, ∀ w ∈ c, Listed v w → (v, w) = a ∨ (w, v) = a) ∧
    ∀ b ∈ bases, ∃ i, b i ∈ c := by
  obtain ⟨⟨i, j, m⟩, hz, e⟩ := List.mem_map.1 (extraCert_fst ▸ List.mem_map_of_mem (f := fun a : Ray × Ray => (code a.1, code a.2)) ha)
  obtain ⟨rfl : i = code a.1, rfl : j = code a.2⟩ := Prod.mk.inj e
  obtain ⟨h1, h2⟩ := extra_check _ hz
  refine ⟨ofBits m, fun v hv w hw l => ?_, fun b hb => hit_of_and (h2 _ (bmask_mem hb))⟩
  have x := (nb_bit _ v w).2 ⟨l, hw⟩
  rw [h1 _ (code_lt v) hv] at x
  split_ifs at x with h h'
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at x
    exact Or.inl (Prod.ext (code_inj h) (code_inj x).symm)
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at x
    exact Or.inr (Prod.ext (code_inj x).symm (code_inj h'))
  · simp at x

/-! ### The same with the definitions of the other libraries -/

/-- `Critical`, written with triples of vertices. -/
theorem critical_of {V : Type} [Fintype V] {G : SimpleGraph V}
    (h1 : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ x ∉ c ∧ y ∉ c ∧ z ∉ c)
    (h2 : ∀ q, ∃ c : Set V, q ∉ c ∧ (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → x ≠ q → y ≠ q → z ≠ q → x ∈ c ∨ y ∈ c ∨ z ∈ c) : Critical G := by
  classical
  constructor
  · intro c hc
    obtain ⟨x, y, z, a1, a2, a3, n1, n2, n3⟩ := h1 c hc
    refine ⟨_, tri_of_adj a1 a2 a3, fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · intro q
    obtain ⟨c, h3, h4, h5⟩ := h2 q
    refine ⟨c, h3, h4, fun t ht hq => ?_⟩
    obtain ⟨x, y, z, a1, a2, a3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases h5 x y z a1 a2 a3 (Ne.symm hq.1) (Ne.symm hq.2.1) (Ne.symm hq.2.2) with h | h | h
    · exact ⟨x, by simp, h⟩
    · exact ⟨y, by simp, h⟩
    · exact ⟨z, by simp, h⟩

/-- **Vertex-critical** (bases: all triangles of the graph of all right angles). -/
theorem critical : Critical (orthGraph ray) := by
  refine critical_of (fun c hc => ?_) fun v => ?_
  · have := no_colouring c
    by_contra h
    push Not at h
    refine this ⟨fun v hv w hw a => hc v hv w hw (orthGraph_adj_iff.2 a), fun b hb => ?_⟩
    by_contra k
    push Not at k
    have l := fun i j ij => orthGraph_adj_iff.2 (base_listed b hb i j ij)
    exact k 2 (h _ _ _ (l 0 1 (by decide)) (l 0 2 (by decide)) (l 1 2 (by decide)) (k 0) (k 1))
  · obtain ⟨c, h1, h2, h3⟩ := ray_needed v
    refine ⟨c, h1, fun a ha b hb h => h2 a ha b hb (orthGraph_adj_iff.1 h), fun x y z a1 a2 a3 n1 n2 n3 => ?_⟩
    obtain ⟨b, hb, ⟨i, hi⟩, ⟨j, hj⟩, k, hk⟩ := triangle (orthGraph_adj_iff.1 a1) (orthGraph_adj_iff.1 a2) (orthGraph_adj_iff.1 a3)
    have ij : i ≠ j := by rintro rfl; exact a1.1 (hi.symm.trans hj)
    have ik : i ≠ k := by rintro rfl; exact a2.1 (hi.symm.trans hk)
    have jk : j ≠ k := by rintro rfl; exact a3.1 (hj.symm.trans hk)
    have all : ∀ m, m = i ∨ m = j ∨ m = k := by intro m; omega
    obtain ⟨m, hm⟩ := h3 b hb fun m => by
      rcases all m with rfl | rfl | rfl
      · rwa [hi]
      · rwa [hj]
      · rwa [hk]
    rcases all m with rfl | rfl | rfl
    · exact Or.inl (hi ▸ hm)
    · exact Or.inr (Or.inl (hj ▸ hm))
    · exact Or.inr (Or.inr (hk ▸ hm))

/-- **The sixteen bases are a minimal list**: every base is needed while all right angles stay. -/
theorem minimal_list : MinimalList ray bases.toFinset where
  axes := fun b hb => ⟨fun _ => ne_zero _, fun i j ij => by
    have := base_listed b (List.mem_toFinset.1 hb) i j ij
    exact (orth_iff this.ne).2 this⟩
  uncol := fun c hc => by
    have := no_colouring c
    by_contra h
    push Not at h
    exact this ⟨fun v hv w hw a => hc v hv w hw a.ne ((orth_iff a.ne).2 a), fun b hb => h b (List.mem_toFinset.2 hb)⟩
  minimal := fun a ha => by
    obtain ⟨c, h1, h2⟩ := base_needed (List.mem_toFinset.1 ha)
    exact ⟨c, fun v hv w hw ne h => h1 v hv w hw ((orth_iff ne).1 h), fun b hb => h2 b (List.mem_toFinset.1 hb)⟩

end CubicSystem
