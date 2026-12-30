import FiveLoose.Hand
import FiveLoose.Labels

/-!
# From rays to labels

`Cfg P l g L`: rays `g 0, g 1, …` with the right angles of the triangles `l` and loose bases `L`.  `chain`: if two of the rays do not
extend over `L`, the loose bases can be numbered such that one of the graphs `roots` is present.  `model`: the labelled rays form a `Model`.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException FiveLoose.Search

namespace FiveLoose
variable {V : Type} {x : V → E}

/-- Orthogonality of labelled rays. -/
def O (x : V → E) (f : ℕ → V) (a b : ℕ) : Prop := a < 30 ∧ b < 30 ∧ (orthGraph x).Adj (f a) (f b)

/-- The loose base number `j`. -/
noncomputable def bs (L0 : ℕ) (f : ℕ → V) (j : ℕ) : Finset V := {f (L0 + 3 * j), f (L0 + 3 * j + 1), f (L0 + 3 * j + 2)}

theorem mem_bs {L0 : ℕ} {f : ℕ → V} {j : ℕ} {v : V} : v ∈ bs L0 f j ↔ ∃ k < 3, v = f (L0 + 3 * j + k) := by
  simp only [bs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩]
  · rintro ⟨k, hk, h⟩
    interval_cases k <;> simp [h]

theorem bs_congr {L0 : ℕ} {f f' : ℕ → V} {j n : ℕ} (hj : L0 + 3 * j + 3 ≤ n) (h : ∀ a < n, f' a = f a) : bs L0 f' j = bs L0 f j := by
  unfold bs; rw [h _ (by omega), h _ (by omega), h _ (by omega)]

/-- The first `i` bases are numbered, `D` are the others. -/
structure Num (L D : Finset (Finset V)) (L0 i : ℕ) (f : ℕ → V) : Prop where
  sub : D ⊆ L
  mem : ∀ j < i, bs L0 f j ∈ L ∧ bs L0 f j ∉ D
  cov : ∀ A ∈ L, A ∈ D ∨ ∃ j < i, bs L0 f j = A
  inj : ∀ j < i, ∀ k < i, bs L0 f j = bs L0 f k → j = k

/-- `f` with the slots of base `i` replaced. -/
def put (f : ℕ → V) (n : ℕ) (a b z : V) : ℕ → V := fun m => if m = n then a else if m = n + 1 then b else if m = n + 2 then z else f m

theorem put_lt {f : ℕ → V} {n : ℕ} {a b z : V} {m : ℕ} (h : m < n) : put f n a b z m = f m := by
  unfold put; simp only [show m ≠ n by omega, show m ≠ n + 1 by omega, show m ≠ n + 2 by omega, ite_false]
theorem put0 {f : ℕ → V} {n : ℕ} {a b z : V} : put f n a b z n = a := by simp [put]
theorem put1 {f : ℕ → V} {n : ℕ} {a b z : V} : put f n a b z (n + 1) = b := by simp [put]
theorem put2 {f : ℕ → V} {n : ℕ} {a b z : V} : put f n a b z (n + 2) = z := by simp [put]

theorem base_eq {A : Finset V} (h : A.card = 3) {a b z : V} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A) (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) :
    ({a, b, z} : Finset V) = A := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  · rw [h, Finset.card_insert_of_notMem (by simp [ab, az]), Finset.card_pair bz]

theorem Num.next {L D : Finset (Finset V)} {L0 i : ℕ} {f : ℕ → V} (N : Num L D L0 i f) {A : Finset V} (hA : A ∈ D) (h3 : A.card = 3) {a b z : V}
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A) (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) :
    Num L (D.erase A) L0 (i + 1) (put f (L0 + 3 * i) a b z) := by
  have old : ∀ j < i, bs L0 (put f (L0 + 3 * i) a b z) j = bs L0 f j := fun j hj => bs_congr (n := L0 + 3 * i) (by omega) fun m hm => put_lt hm
  have new : bs L0 (put f (L0 + 3 * i) a b z) i = A := by
    unfold bs; rw [put0, put1, put2]; exact base_eq h3 ha hb hz ab az bz
  refine ⟨(Finset.erase_subset _ _).trans N.sub, fun j hj => ?_, fun B hB => ?_, fun j hj k hk e => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [old j hj]; exact ⟨(N.mem j hj).1, fun h => (N.mem j hj).2 (Finset.mem_erase.1 h).2⟩
    · rw [new]; exact ⟨N.sub hA, Finset.notMem_erase _ _⟩
  · by_cases e : B = A
    · exact Or.inr ⟨i, by omega, new.trans e.symm⟩
    · rcases N.cov B hB with h | ⟨j, hj, h⟩
      · exact Or.inl (Finset.mem_erase.2 ⟨e, h⟩)
      · exact Or.inr ⟨j, by omega, (old j hj).trans h⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [old j hj, old k hk] at e; exact N.inj j hj k hk e
    · rw [old j hj, new] at e; exact absurd (e ▸ hA) (N.mem j hj).2
    · rw [old k hk, new] at e; exact absurd (e ▸ hA) (N.mem k hk).2
    · rfl

theorem mem_tris {l : List ℕ} {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a, b, c) ∈ roots.tris l ∨ (a, c, b) ∈ roots.tris l ∨ (b, a, c) ∈ roots.tris l ∨ (b, c, a) ∈ roots.tris l ∨ (c, a, b) ∈ roots.tris l ∨
      (c, b, a) ∈ roots.tris l := by
  induction l with
  | nil => simp at ha
  | cons d l ih =>
    simp only [roots.tris, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
    have key : ∀ {u v}, u ∈ l → v ∈ l → u ≠ v → (∃ p q, (p, q) ∈ pairs l ∧ d = d ∧ p = u ∧ q = v) ∨ ∃ p q, (p, q) ∈ pairs l ∧ d = d ∧ p = v ∧ q = u :=
      fun hu hv n => (mem_pairs hu hv n).imp (fun h => ⟨_, _, h, rfl, rfl, rfl⟩) fun h => ⟨_, _, h, rfl, rfl, rfl⟩
    rcases List.mem_cons.1 ha with e | ha'
    · subst e
      have hb := (List.mem_cons.1 hb).resolve_left ab.symm
      have hc := (List.mem_cons.1 hc).resolve_left ac.symm
      rcases key hb hc bc with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
    rcases List.mem_cons.1 hb with e | hb'
    · subst e
      have hc := (List.mem_cons.1 hc).resolve_left bc.symm
      rcases key ha' hc ac with h | h
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
    rcases List.mem_cons.1 hc with e | hc'
    · subst e
      rcases key ha' hb' ab with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rcases ih ha' hb' hc' with h | h | h | h | h | h
    exacts [Or.inl (Or.inr h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr (Or.inl (Or.inr h))), Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))]

theorem O_symm {f : ℕ → V} (a b : ℕ) (h : O x f a b) : O x f b a := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem sub_ed {f : ℕ → V} {G a b : ℕ} (ha : a < 30) (hb : b < 30) (h : (orthGraph x).Adj (f a) (f b)) (hG : Sub G (O x f)) : Sub (Nat.lor (ed a b) G) (O x f) :=
  fun u v hu hv h' => by
    rw [tb_or, ed, tb_or, tb_pow, tb_pow, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
    rcases h' with (h' | h') | h'
    · have h' : 30 * a + b = 30 * u + v := h'
      obtain ⟨rfl, rfl⟩ : a = u ∧ b = v := by omega
      exact ⟨ha, hb, h⟩
    · have h' : 30 * b + a = 30 * u + v := h'
      obtain ⟨rfl, rfl⟩ : b = u ∧ a = v := by omega
      exact ⟨hb, ha, h.symm⟩
    · exact hG u v hu hv h'

theorem roots_zero (L0 i : ℕ) (S : List ℕ) (G : ℕ) : roots L0 0 i S G = (roots.tris S).map fun t =>
    Nat.lor (ed t.1 (L0 + 3 * i)) (Nat.lor (ed t.2.1 (L0 + 3 * i + 1)) (Nat.lor (ed t.2.2 (L0 + 3 * i + 2)) G)) := by
  rw [roots]; exact (fc_eq _ _).trans rfl

theorem roots_succ (L0 r i : ℕ) (S : List ℕ) (G : ℕ) : roots L0 (r + 1) i S G = (pairs S).flatMap fun p =>
    roots L0 r (i + 1) (S ++ [L0 + 3 * i + 2]) (Nat.lor (ed p.1 (L0 + 3 * i)) (Nat.lor (ed p.2 (L0 + 3 * i + 1)) G)) := by
  rw [roots]; exact (fc_eq _ _).trans (fc_eq _ _)

/-- **The numbering.**  `S`: labels of rays that every extension of `T₀` contains. -/
theorem chain {L : Finset (Finset V)} {L0 K G₀ : ℕ} {T₀ : Finset V} (h30 : L0 + 3 * K ≤ 30) (hK : K ≤ 5) (h3 : ∀ A ∈ L, A.card = 3)
    (hP : ∀ L' ⊆ L, L'.card + 1 ≤ K → Ext x T₀ L') :
    ∀ r i (f : ℕ → V) (D : Finset (Finset V)) (S : List ℕ) (G : ℕ), r + 1 + i = K → D.card = r + 1 → Num L D L0 i f →
      (∀ a ∈ S, a < L0 + 3 * i) → Steps x D (S.map f).toFinset →
      (∀ c, Ind x c → (∀ u ∈ T₀, u ∈ c) → (∀ j < i, ∃ v ∈ bs L0 f j, v ∈ c) → ∀ a ∈ S, f a ∈ c) →
      (∀ f', (∀ a < L0 + 3 * i, f' a = f a) → Sub G₀ (O x f') → Sub G (O x f')) →
      ∃ f' : ℕ → V, (∀ a < L0 + 3 * i, f' a = f a) ∧ Num L ∅ L0 K f' ∧ ∃ G' ∈ roots L0 r i S G, Sub G₀ (O x f') → Sub G' (O x f') := by
  intro r
  induction r with
  | zero =>
    intro i f D S G hi hD N hS ⟨A, hA, u, v, a, b, z, F, h⟩ hinv hG
    have hD' : D.erase A = ∅ := Finset.card_eq_zero.1 (by rw [Finset.card_erase_of_mem hA, hD])
    rcases h with ⟨w, hw, wz, wu, wv⟩ | ⟨h1, h2⟩
    swap
    · rw [hD'] at h1 h2; exact absurd (ext_empty h1) h2
    have hu := F.hu; have hv := F.hv; have huv := F.ne
    simp only [List.mem_toFinset, List.mem_map] at hu hv hw
    obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv; obtain ⟨w, hw, rfl⟩ := hw
    have fin : ∀ {u v w a b z}, u ∈ S → v ∈ S → w ∈ S → a ∈ A → b ∈ A → z ∈ A → a ≠ b → a ≠ z → b ≠ z → (orthGraph x).Adj (f u) a →
        (orthGraph x).Adj (f v) b → (orthGraph x).Adj (f w) z → (u, v, w) ∈ roots.tris S →
        ∃ f' : ℕ → V, (∀ a < L0 + 3 * i, f' a = f a) ∧ Num L ∅ L0 K f' ∧ ∃ G' ∈ roots L0 0 i S G, Sub G₀ (O x f') → Sub G' (O x f') := by
      intro u v w a b z hu hv hw ha hb hz ab az bz ua vb wz ht
      have N' := N.next hA (h3 A (N.sub hA)) ha hb hz ab az bz
      rw [hD', (by omega : i + 1 = K)] at N'
      refine ⟨_, fun m hm => put_lt hm, N', _, by rw [roots_zero]; exact List.mem_map.2 ⟨_, ht, rfl⟩, fun h0 => ?_⟩
      have := hS u hu; have := hS v hv; have := hS w hw
      dsimp only
      exact sub_ed (by omega) (by omega) (by rw [put_lt (hS u hu), put0]; exact ua) (sub_ed (by omega) (by omega) (by rw [put_lt (hS v hv), put1]; exact vb)
        (sub_ed (by omega) (by omega) (by rw [put_lt (hS w hw), put2]; exact wz) (hG _ (fun m hm => put_lt hm) h0)))
    rcases mem_tris hu hv hw (fun e => huv (e ▸ rfl)) (fun e => wu (e ▸ rfl)) (fun e => wv (e ▸ rfl)) with h | h | h | h | h | h
    · exact fin hu hv hw F.ha F.hb F.hz F.ab F.az F.bz F.ua F.vb wz h
    · exact fin hu hw hv F.ha F.hz F.hb F.az F.ab F.bz.symm F.ua wz F.vb h
    · exact fin hv hu hw F.hb F.ha F.hz F.ab.symm F.bz F.az F.vb F.ua wz h
    · exact fin hv hw hu F.hb F.hz F.ha F.bz F.ab.symm F.az.symm F.vb wz F.ua h
    · exact fin hw hu hv F.hz F.ha F.hb F.az.symm F.bz.symm F.ab wz F.ua F.vb h
    · exact fin hw hv hu F.hz F.hb F.ha F.bz.symm F.az.symm F.ab.symm wz F.vb F.ua h
  | succ r ih =>
    intro i f D S G hi hD N hS ⟨A, hA, u, v, a, b, z, F, h⟩ hinv hG
    have hu := F.hu; have hv := F.hv; have huv := F.ne
    -- the last ray is still there
    obtain ⟨h1, h2⟩ : Sys x (D.erase A) (insert z (S.map f).toFinset) ∧ ¬Ext x (insert z (S.map f).toFinset) (D.erase A) := by
      refine h.resolve_left fun ⟨w, hw, wz, wu, wv⟩ => ?_
      simp only [List.mem_toFinset, List.mem_map] at hu hv hw
      obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv; obtain ⟨w, hw, rfl⟩ := hw
      obtain ⟨c, c1, c2, c3⟩ := hP (insert A ((Finset.range i).image (bs L0 f))) (fun B hB => by
          rcases Finset.mem_insert.1 hB with rfl | hB
          · exact N.sub hA
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hB; exact (N.mem j (Finset.mem_range.1 hj)).1)
        (by have := (Finset.card_insert_le A ((Finset.range i).image (bs L0 f))).trans (Nat.succ_le_succ Finset.card_image_le)
            rw [Finset.card_range] at this; omega)
      have hSc := hinv c c1 c2 fun j hj => c3 _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
      obtain ⟨y, hy, hyc⟩ := c3 A (Finset.mem_insert_self _ _)
      rw [← base_eq (h3 A (N.sub hA)) F.ha F.hb F.hz F.ab F.az F.bz] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact c1 _ (hSc u hu) _ hyc F.ua
      · exact c1 _ (hSc v hv) _ hyc F.vb
      · exact c1 _ (hSc w hw) _ hyc wz
    simp only [List.mem_toFinset, List.mem_map] at hu hv
    obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv
    have hc : (D.erase A).card = r + 1 := by rw [Finset.card_erase_of_mem hA, hD]; rfl
    have hst := step h1 (by omega) h2
    have fin : ∀ {u v a b}, u ∈ S → v ∈ S → a ∈ A → b ∈ A → a ≠ b → a ≠ z → b ≠ z → (orthGraph x).Adj (f u) a →
        (orthGraph x).Adj (f v) b → (u, v) ∈ pairs S →
        ∃ f' : ℕ → V, (∀ a < L0 + 3 * i, f' a = f a) ∧ Num L ∅ L0 K f' ∧ ∃ G' ∈ roots L0 (r + 1) i S G, Sub G₀ (O x f') → Sub G' (O x f') := by
      intro u v a b hu hv ha hb ab az bz ua vb ht
      have N' := N.next hA (h3 A (N.sub hA)) ha hb F.hz ab az bz
      set f₁ := put f (L0 + 3 * i) a b z with hf₁
      have old : ∀ m < L0 + 3 * i, f₁ m = f m := fun m hm => put_lt hm
      have f0 : f₁ (L0 + 3 * i) = a := put0
      have f1 : f₁ (L0 + 3 * i + 1) = b := put1
      have f2 : f₁ (L0 + 3 * i + 2) = z := put2
      have hset : ((S ++ [L0 + 3 * i + 2]).map f₁).toFinset = insert z (S.map f).toFinset := by
        have e : S.map f₁ = S.map f := List.map_congr_left fun m hm => old m (hS m hm)
        rw [List.map_append, e]; ext y; simp [f2]
      obtain ⟨f', g1, g2, G', g3, g4⟩ := ih (i + 1) f₁ (D.erase A) (S ++ [L0 + 3 * i + 2])
        (Nat.lor (ed u (L0 + 3 * i)) (Nat.lor (ed v (L0 + 3 * i + 1)) G)) (by omega) hc N' (fun m hm => by
          rcases List.mem_append.1 hm with hm | hm
          · have := hS m hm; omega
          · rw [List.mem_singleton] at hm; omega) (by rw [hset]; exact hst) (fun c c1 c2 c3 m hm => by
          have h5 := hinv c c1 c2 fun j hj => by
            have := c3 j (by omega); rwa [bs_congr (n := L0 + 3 * i) (by omega) old] at this
          rcases List.mem_append.1 hm with hm | hm
          · rw [old m (hS m hm)]; exact h5 m hm
          · rw [List.mem_singleton.1 hm, f2]
            obtain ⟨y, hy, hyc⟩ := c3 i (by omega)
            unfold bs at hy; rw [f0, f1, f2] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact absurd ua (c1 _ (h5 u hu) _ hyc)
            · exact absurd vb (c1 _ (h5 v hv) _ hyc)
            · exact hyc) fun f' h5 h6 => by
          have := hS u hu; have := hS v hv
          exact sub_ed (by omega) (by omega) (by rw [h5 u (by omega), h5 _ (by omega), old u (hS u hu), f0]; exact ua)
            (sub_ed (by omega) (by omega) (by rw [h5 v (by omega), h5 _ (by omega), old v (hS v hv), f1]; exact vb)
              (hG f' (fun m hm => (h5 m (by omega)).trans (old m hm)) h6))
      exact ⟨f', fun m hm => (g1 m (by omega)).trans (old m hm), g2, G', by rw [roots_succ]; exact List.mem_flatMap.2 ⟨_, ht, g3⟩, g4⟩
    rcases mem_pairs hu hv (fun e => huv (e ▸ rfl)) with h | h
    · exact fin hu hv F.ha F.hb F.ab F.az F.bz F.ua F.vb h
    · exact fin hv hu F.hb F.ha F.ab.symm F.bz F.az F.vb F.ua h

/-! ### The model -/

/-- Rays `g a`, `a < L0`, with the right angles of the triangles `l`, and `K` loose bases `L`. -/
structure Cfg (P : Par) (l : List (ℕ × ℕ × ℕ)) (x : V → E) (g : ℕ → V) (L : Finset (Finset V)) : Prop where
  rays : IsRays x
  base : ∀ A ∈ L, IsBase x A
  disj : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B
  card : L.card = P.K
  out : ∀ a < P.L0, ∀ A ∈ L, g a ∉ A
  inj : ∀ a < P.L0, ∀ b < P.L0, g a = g b → a = b
  tri : ∀ t ∈ l, (orthGraph x).Adj (g t.1) (g t.2.1) ∧ (orthGraph x).Adj (g t.1) (g t.2.2) ∧ (orthGraph x).Adj (g t.2.1) (g t.2.2)
  nosel : ∀ p ∈ P.prs, ¬Ext x {g p.1, g p.2} L
  alt : ∀ A ∈ P.alts, ∃ e ∈ A, ∀ L' ⊆ L, L'.card ≤ e.2.2 → Ext x {g e.1, g e.2.1} L'

/-- The labels of the parameters are in range. -/
def okPar (P : Par) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  Nat.beq (P.L0 + 3 * P.K) 30 && P.prs.all (fun p => Nat.blt p.1 P.L0 && Nat.blt p.2 P.L0) &&
    P.alts.all (fun A => A.all fun e => Nat.blt e.1 P.L0 && Nat.blt e.2.1 P.L0) &&
    l.all fun t => Nat.blt t.1 P.L0 && Nat.blt t.2.1 P.L0 && Nat.blt t.2.2 P.L0

variable {P : Par} {l : List (ℕ × ℕ × ℕ)} {g f : ℕ → V} {L : Finset (Finset V)}

/-- All labels are different rays. -/
theorem Cfg.inj' (C : Cfg P l x g L) (N : Num L ∅ P.L0 P.K f) (hf : ∀ a < P.L0, f a = g a) {a b : ℕ} (ha : a < P.L0 + 3 * P.K) (hb : b < P.L0 + 3 * P.K)
    (e : f a = f b) : a = b := by
  have loose : ∀ {a}, P.L0 ≤ a → a < P.L0 + 3 * P.K → (a - P.L0) / 3 < P.K ∧ f a ∈ bs P.L0 f ((a - P.L0) / 3) := fun {a} h1 h2 =>
    ⟨by omega, mem_bs.2 ⟨(a - P.L0) % 3, Nat.mod_lt _ (by norm_num), by congr 1; omega⟩⟩
  rcases lt_or_ge a P.L0 with h1 | h1 <;> rcases lt_or_ge b P.L0 with h2 | h2
  · rw [hf a h1, hf b h2] at e; exact C.inj a h1 b h2 e
  · obtain ⟨h3, h4⟩ := loose h2 hb
    rw [← e, hf a h1] at h4; exact absurd h4 (C.out a h1 _ (N.mem _ h3).1)
  · obtain ⟨h3, h4⟩ := loose h1 ha
    rw [e, hf b h2] at h4; exact absurd h4 (C.out b h2 _ (N.mem _ h3).1)
  · obtain ⟨h3, h4⟩ := loose h1 ha
    obtain ⟨h5, h6⟩ := loose h2 hb
    have h7 : (a - P.L0) / 3 = (b - P.L0) / 3 := by
      refine N.inj _ h3 _ h5 ?_
      by_contra n
      exact Finset.disjoint_left.1 (C.disj _ (N.mem _ h3).1 _ (N.mem _ h5).1 n) h4 (e ▸ h6)
    have h8 := (C.base _ (N.mem _ h3).1).2
    set j := (a - P.L0) / 3 with hj
    have h9 : ∀ s < 3, ∀ t < 3, s ≠ t → f (P.L0 + 3 * j + s) ≠ f (P.L0 + 3 * j + t) := by
      have d : f (P.L0 + 3 * j) ≠ f (P.L0 + 3 * j + 1) ∧ f (P.L0 + 3 * j) ≠ f (P.L0 + 3 * j + 2) ∧ f (P.L0 + 3 * j + 1) ≠ f (P.L0 + 3 * j + 2) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold bs at h8 <;> rw [h] at h8
        · have := Finset.card_le_two (a := f (P.L0 + 3 * j + 1)) (b := f (P.L0 + 3 * j + 2))
          rw [Finset.insert_eq_of_mem (by simp)] at h8; omega
        · have := Finset.card_le_two (a := f (P.L0 + 3 * j + 1)) (b := f (P.L0 + 3 * j + 2))
          rw [Finset.insert_eq_of_mem (by simp)] at h8; omega
        · have := Finset.card_le_two (a := f (P.L0 + 3 * j)) (b := f (P.L0 + 3 * j + 2))
          rw [Finset.insert_eq_of_mem (s := {f (P.L0 + 3 * j + 2)}) (by simp)] at h8; omega
      intro s hs t ht n
      interval_cases s <;> interval_cases t <;> first | exact absurd rfl n | exact d.1 | exact d.2.1 | exact d.2.2 | exact d.1.symm | exact d.2.1.symm | exact d.2.2.symm
    by_contra n
    refine h9 ((a - P.L0) % 3) (Nat.mod_lt _ (by norm_num)) ((b - P.L0) % 3) (Nat.mod_lt _ (by norm_num)) (by omega) ?_
    rw [(by omega : P.L0 + 3 * j + (a - P.L0) % 3 = a), (by omega : P.L0 + 3 * j + (b - P.L0) % 3 = b)]; exact e

theorem okPar_spec (h : okPar P l = true) : P.L0 + 3 * P.K = 30 ∧ (∀ p ∈ P.prs, p.1 < P.L0 ∧ p.2 < P.L0) ∧
    (∀ A ∈ P.alts, ∀ e ∈ A, e.1 < P.L0 ∧ e.2.1 < P.L0) ∧ ∀ t ∈ l, t.1 < P.L0 ∧ t.2.1 < P.L0 ∧ t.2.2 < P.L0 := by
  have bl : ∀ {a b}, Nat.blt a b = true → a < b := fun h => Nat.le_of_ble_eq_true h
  simp only [okPar, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1.1, fun p hp => ⟨bl (h.1.1.2 p hp).1, bl (h.1.1.2 p hp).2⟩, fun A hA e he => ⟨bl (h.1.2 A hA e he).1, bl (h.1.2 A hA e he).2⟩,
    fun t ht => ⟨bl (h.2 t ht).1.1, bl (h.2 t ht).1.2, bl (h.2 t ht).2⟩⟩

theorem Cfg.model (C : Cfg P l x g L) (hok : okPar P l = true) (N : Num L ∅ P.L0 P.K f) (hf : ∀ a < P.L0, f a = g a)
    (hcls : ∀ E ∈ P.cls, ∀ σ, perm σ = true → ∃ e ∈ E, ¬O x f (img P.L0 σ e.1) (img P.L0 σ e.2)) : Model P (O x f) := by
  obtain ⟨h30, hp, ha, -⟩ := okPar_spec hok
  have sq := square C.rays
  have cov : ∀ A ∈ L, ∃ j < P.K, bs P.L0 f j = A := fun A hA => (N.cov A hA).resolve_left (by simp)
  have ne : ∀ {a}, a < P.L0 → a < P.L0 + 3 * P.K := fun h => by omega
  refine ⟨h30.le, fun p h => ⟨by have := (hp p h).1; omega, by have := (hp p h).2; omega⟩, fun A hA e he => ⟨by have := (ha A hA e he).1; omega, by have := (ha A hA e he).2; omega⟩,
    O_symm, fun a h => h.2.2.ne rfl, fun a t s b h1 h2 h3 h4 => ?_, fun p hpp c hc => ?_, fun A hA => ?_, hcls⟩
  · rcases sq _ _ _ _ h1.2.2 h2.2.2 h3.2.2 h4.2.2 with e | e
    · exact Or.inl (C.inj' N hf (by have := h1.1; omega) (by have := h3.1; omega) e)
    · exact Or.inr (C.inj' N hf (by have := h1.2.1; omega) (by have := h3.2.1; omega) e)
  · by_contra! hcon
    refine C.nosel p hpp ⟨{v | ∃ a, a < 30 ∧ v = f a ∧ (a = p.1 ∨ a = p.2 ∨ ∃ i < P.K, a = sl P.L0 c i)}, ?_, fun u hu => ?_, fun A hA => ?_⟩
    · rintro _ ⟨a, h1, rfl, h2⟩ _ ⟨b, h3, rfl, h4⟩ e
      rcases h4 with h4 | h4 | ⟨i, hi, h4⟩
      · exact (hcon a b ⟨h1, h3, e⟩ h2).1 h4
      · exact (hcon a b ⟨h1, h3, e⟩ h2).2.1 h4
      · exact (hcon a b ⟨h1, h3, e⟩ h2).2.2 i hi h4
    · obtain ⟨h1, h2⟩ := hp p hpp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨p.1, by omega, (hf _ h1).symm, Or.inl rfl⟩
      · exact ⟨p.2, by omega, (hf _ h2).symm, Or.inr (Or.inl rfl)⟩
    · obtain ⟨j, hj, rfl⟩ := cov A hA
      have := hc j
      exact ⟨f (sl P.L0 c j), mem_bs.2 ⟨c j, hc j, rfl⟩, _, by unfold sl; omega, rfl, Or.inr (Or.inr ⟨j, hj, rfl⟩)⟩
  · obtain ⟨e, he, h1⟩ := C.alt A hA
    obtain ⟨a1, a2⟩ := ha A hA e he
    refine ⟨e, he, fun h => ?_, fun I hI hc => ?_⟩
    · obtain ⟨c, c1, c2, -⟩ := h1 ∅ (by simp) (by simp)
      have := h.2.2; rw [hf _ a1, hf _ a2] at this
      exact c1 _ (c2 _ (by simp)) _ (c2 _ (by simp)) this
    · obtain ⟨c, c1, c2, c3⟩ := h1 (I.image (bs P.L0 f)) (fun B hB => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hB; exact (N.mem j (hI j hj)).1) (Finset.card_image_le.trans hc)
      have ex : ∀ i, ∃ k < 3, i ∈ I → f (P.L0 + 3 * i + k) ∈ c := fun i => by
        by_cases hi : i ∈ I
        · obtain ⟨v, hv, hvc⟩ := c3 _ (Finset.mem_image_of_mem _ hi)
          obtain ⟨k, hk, rfl⟩ := mem_bs.1 hv
          exact ⟨k, hk, fun _ => hvc⟩
        · exact ⟨0, by norm_num, fun h => absurd h hi⟩
      choose k hk hkc using ex
      refine ⟨k, hk, fun i hi => ⟨fun h => ?_, fun h => ?_, fun j hj h => ?_⟩⟩
      · have := h.2.2; rw [hf _ a1] at this
        exact c1 _ (c2 _ (by simp)) _ (hkc i hi) this
      · have := h.2.2; rw [hf _ a2] at this
        exact c1 _ (c2 _ (by simp)) _ (hkc i hi) this
      · exact c1 _ (hkc i hi) _ (hkc j hj) h.2.2

/-- The triangles are present. -/
theorem sub_of_cfg (C : Cfg P l x g L) (hok : okPar P l = true) (N : Num L ∅ P.L0 P.K f) (hf : ∀ a < P.L0, f a = g a) : Sub (base P.K P.L0 l) (O x f) := by
  obtain ⟨h30, -, -, ht⟩ := okPar_spec hok
  have key : ∀ (l : List (ℕ × ℕ × ℕ)) G, Sub G (O x f) → (∀ t ∈ l, O x f t.1 t.2.1 ∧ O x f t.1 t.2.2 ∧ O x f t.2.1 t.2.2) →
      Sub (l.foldr (fun t G => Nat.lor (tri t.1 t.2.1 t.2.2) G) G) (O x f) := by
    intro l
    induction l with
    | nil => intro G h _; exact h
    | cons t l ih =>
      intro G h h1
      obtain ⟨⟨a1, a2, a3⟩, ⟨-, b2, b3⟩, ⟨-, -, c3⟩⟩ := h1 t List.mem_cons_self
      have := sub_ed a1 a2 a3 (sub_ed a1 b2 b3 (sub_ed a2 b2 c3 (ih G h fun t ht => h1 t (List.mem_cons_of_mem _ ht))))
      intro u v hu hv h'
      refine this u v hu hv ?_
      rw [List.foldr_cons, tb_or, tri, tb_or, tb_or] at h'
      rw [tb_or, tb_or, tb_or]
      simpa [Bool.or_assoc] using h'
  refine key _ _ (key _ _ (fun a b _ _ h => ?_) fun t h => ?_) fun t h => ?_
  · rw [tb_eq, Nat.zero_testBit] at h; exact absurd h (by simp)
  · obtain ⟨h1, h2, h3⟩ := ht t h
    have := C.tri t h
    rw [← hf _ h1, ← hf _ h2, ← hf _ h3] at this
    exact ⟨⟨by omega, by omega, this.1⟩, ⟨by omega, by omega, this.2.1⟩, by omega, by omega, this.2.2⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have hj := List.mem_range.1 hj
    have hb := C.base _ (N.mem j hj).1
    have m : ∀ k < 3, f (P.L0 + 3 * j + k) ∈ bs P.L0 f j := fun k hk => mem_bs.2 ⟨k, hk, rfl⟩
    have d : ∀ k < 3, ∀ k' < 3, k ≠ k' → O x f (P.L0 + 3 * j + k) (P.L0 + 3 * j + k') := fun k hk k' hk' n =>
      ⟨by omega, by omega, hb.1 (m k hk) (m k' hk') fun e => n (by have := C.inj' N hf (by omega) (by omega) e; omega)⟩
    exact ⟨d 0 (by omega) 1 (by omega) (by omega), d 0 (by omega) 2 (by omega) (by omega), d 1 (by omega) 2 (by omega) (by omega)⟩

end FiveLoose
