import FiveLoose.Chain
import FiveLoose.Groups
import FiveLoose.Cond

/-!
# No labelled list

`refute4`, `refute3`: the two configurations with 30 rays do not exist.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException FiveLoose.Search

namespace FiveLoose
variable {V : Type} {x : V → E} {P : Par} {l : List (ℕ × ℕ × ℕ)} {g f : ℕ → V} {L : Finset (Finset V)}

/-! ### The two refutations -/

theorem num_start {f : ℕ → V} {L0 : ℕ} : Num L L L0 0 f :=
  ⟨subset_rfl, fun _ h => absurd h (by omega), fun _ h => Or.inl h, fun _ h => absurd h (by omega)⟩

theorem no_ban {R : ℕ → ℕ → Prop} : ∀ a b, a < 30 → b < 30 → tb 0 (30 * a + b) = true → ¬R a b := fun a b _ _ h => by
  rw [tb_eq, Nat.zero_testBit] at h; exact absurd h (by simp)

theorem ext_mono {S : Finset V} {L' : Finset (Finset V)} (h : L' ⊆ L) : Ext x S L → Ext x S L' := fun ⟨c, c1, c2, c3⟩ => ⟨c, c1, c2, fun A hA => c3 A (h hA)⟩

theorem Cfg.sys (C : Cfg P l x g L) {a b : ℕ} (ha : a < P.L0) (hb : b < P.L0) (h : Ext x {g a, g b} ∅) : Sys x L {g a, g b} where
  rays := C.rays
  base := C.base
  disj := C.disj
  ind u hu v hv := by obtain ⟨c, c1, c2, -⟩ := h; exact c1 u (c2 u hu) v (c2 v hv)
  out A hA u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [C.out a ha A hA, C.out b hb A hA]

/-- The labels at the start. -/
theorem start_inv {a b : ℕ} {f : ℕ → V} {T : Finset V} (hT : ([a, b].map f).toFinset = T) (c : Set V) (h : ∀ u ∈ T, u ∈ c) : ∀ m ∈ [a, b], f m ∈ c := fun m hm => by
  subst hT; exact h _ (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩))

/-- **Four bases through `h`, four loose ones.** -/
theorem refute4 {a : ℕ} (ha : a = 13 ∨ a = 16 ∨ a = 17) (C : Cfg (par4 a) bases4 x g L) : False := by
  have hok : okPar (par4 a) bases4 = true := by rcases ha with rfl | rfl | rfl <;> decide
  have a18 : a < 18 := by omega
  have hno : ¬Ext x {g 14, g a} L := by
    rcases ha with rfl | rfl | rfl
    · rw [Finset.pair_comm]; exact C.nosel (13, 14) (by simp [par4])
    · exact C.nosel (14, 16) (by simp [par4])
    · exact C.nosel (14, 17) (by simp [par4])
  have hP : ∀ L' ⊆ L, L'.card ≤ 3 → Ext x {g 14, g a} L' := by
    obtain ⟨e, he, h⟩ := C.alt _ (by simp only [par4, List.mem_singleton] : [(14, a, 3)] ∈ (par4 a).alts)
    rw [List.mem_singleton] at he; subst he; exact h
  have hc : L.card = 4 := C.card
  have hS := C.sys (a := 14) (b := a) (show 14 < 18 by norm_num) a18 (hP ∅ (by simp) (by simp))
  have hset : ([14, a].map g).toFinset = {g 14, g a} := by simp
  obtain ⟨f, f1, N, G, hG, f2⟩ := chain (K := 4) (L0 := 18) (G₀ := base 4 18 bases4) (by norm_num) (by norm_num) (fun A hA => (C.base A hA).2) (fun L' h h' => hP L' h (by omega))
    3 0 g L [14, a] (base 4 18 bases4) rfl hc num_start (by simp [a18]) (by rw [hset]; exact step hS (by omega) hno)
    (fun c _ h _ => start_inv hset c h) fun _ _ h => h
  have M := C.model hok N (fun a ha => f1 a (by exact ha)) (by simp [par4])
  have h1 := f2 (sub_of_cfg C hok N (fun a ha => f1 a (by exact ha)))
  rcases ha with rfl | rfl | rfl
  · exact rFour13 G hG _ M h1 no_ban
  · exact rFour16 G hG _ M h1 no_ban
  · exact rFour17 G hG _ M h1 no_ban

/-- Slots 0 and 1 of the loose bases are not orthogonal to the rays 0 and 7. -/
def Free (x : V → E) (f : ℕ → V) : Prop := ∀ j < 5, ∀ e < 2, ¬(orthGraph x).Adj (f 0) (f (15 + 3 * j + e)) ∧ ¬(orthGraph x).Adj (f 7) (f (15 + 3 * j + e))

theorem tb_fold {n : ℕ} : ∀ l : List ℕ, tb (l.foldr (fun i B => Nat.lor (Nat.pow 2 i) B) 0) n = true → n ∈ l := by
  intro l
  induction l with
  | nil => intro h; rw [List.foldr_nil, tb_eq, Nat.zero_testBit] at h; exact absurd h (by simp)
  | cons a l ih =>
    intro h
    rw [List.foldr_cons, tb_or, tb_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem ban_ok {f : ℕ → V} (h : Free x f) : ∀ a b, a < 30 → b < 30 → tb (ban 0 7) (30 * a + b) = true → ¬O x f a b := fun a b ha hb h1 h2 => by
  have h1 := tb_fold _ h1
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h1
  obtain ⟨i, hi, h1 | h1 | h1 | h1⟩ := h1
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 15 + 3 * i + 0 := by omega
    exact (h i hi 0 (by norm_num)).1 h2.2.2
  · obtain ⟨rfl, rfl⟩ : a = 7 ∧ b = 15 + 3 * i + 0 := by omega
    exact (h i hi 0 (by norm_num)).2 h2.2.2
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 15 + 3 * i + 1 := by omega
    exact (h i hi 1 (by norm_num)).1 h2.2.2
  · obtain ⟨rfl, rfl⟩ : a = 7 ∧ b = 15 + 3 * i + 1 := by omega
    exact (h i hi 1 (by norm_num)).2 h2.2.2

theorem sub_class {G : ℕ} (hG : Sub G (O x f)) : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, O x f (15 + e.1) (15 + e.2)) → Sub (withClass G l) (O x f) := by
  intro l
  induction l with
  | nil => intro _; exact hG
  | cons e l ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    exact sub_ed h1 h2 h3 (ih fun e he => h e (List.mem_cons_of_mem _ he))

theorem ok3 : okPar par3 bases3 = true := by decide
theorem ok3c : okPar par3c bases3 = true := by decide

/-- None of the seven classes occurs. -/
theorem no_class (C : Cfg par3 bases3 x g L) (N : Num L ∅ 15 5 f) (hf : ∀ a < 15, f a = g a) (hF : Free x f) :
    ∀ E ∈ classes, ¬∀ e ∈ E, O x f (15 + e.1) (15 + e.2) := fun E hE h => by
  have M := C.model ok3 N hf (by simp [par3])
  have h1 := sub_class (sub_of_cfg C ok3 N hf) E h
  have h2 := ban_ok hF
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rClass0 _ M h1 h2, rClass1 _ M h1 h2, rClass2 _ M h1 h2, rClass3 _ M h1 h2, rClass4 _ M h1 h2, rClass5 _ M h1 h2, rClass6 _ M h1 h2]

/-- The digit of `σ` in place `i`. -/
def dg (σ i : ℕ) : ℕ := σ / 10 ^ i % 10

theorem perm_inj {σ : ℕ} (h : perm σ = true) : ∀ i < 5, ∀ j < 5, dg σ i / 2 = dg σ j / 2 → i = j := by
  have h1 : 2 ^ (dg σ 0 / 2) + 2 ^ (dg σ 1 / 2) + 2 ^ (dg σ 2 / 2) + 2 ^ (dg σ 3 / 2) + 2 ^ (dg σ 4 / 2) = 31 := by
    have := Nat.eq_of_beq_eq_true h
    simpa [dg] using this
  have lt : ∀ i, dg σ i / 2 < 5 := fun i => by have := Nat.mod_lt (σ / 10 ^ i) (by norm_num : 0 < 10); unfold dg; omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := perm_tab _ (lt 0) _ (lt 1) _ (lt 2) _ (lt 3) _ (lt 4) h1
  intro i hi j hj e
  interval_cases i <;> interval_cases j <;> first | rfl | exact absurd e (by assumption) | exact absurd e.symm (by assumption)

/-- The loose bases renumbered by `σ`. -/
def re (f : ℕ → V) (σ : ℕ) : ℕ → V := fun a => if a < 15 then f a else
  f (15 + 3 * (dg σ ((a - 15) / 3) / 2) + if (a - 15) % 3 = 2 then 2 else (dg σ ((a - 15) / 3) + (a - 15) % 3) % 2)

theorem re_slot (f : ℕ → V) (σ j : ℕ) {e : ℕ} (he : e < 2) : re f σ (15 + 3 * j + e) = f (15 + 3 * (dg σ j / 2) + (dg σ j + e) % 2) := by
  unfold re
  rw [ite_eq_right (by omega), show (15 + 3 * j + e - 15) / 3 = j by omega, show (15 + 3 * j + e - 15) % 3 = e by omega, ite_eq_right (by omega)]

theorem re_two (f : ℕ → V) (σ j : ℕ) : re f σ (15 + 3 * j + 2) = f (15 + 3 * (dg σ j / 2) + 2) := by
  unfold re
  rw [ite_eq_right (by omega), show (15 + 3 * j + 2 - 15) / 3 = j by omega, show (15 + 3 * j + 2 - 15) % 3 = 2 by omega, ite_eq_left rfl]

theorem re_bs (f : ℕ → V) (σ j : ℕ) : bs 15 (re f σ) j = bs 15 f (dg σ j / 2) := by
  have h0 := re_slot f σ j (e := 0) (by norm_num)
  have h1 := re_slot f σ j (e := 1) (by norm_num)
  unfold bs
  rw [re_two, h1]
  rw [add_zero] at h0
  rw [h0]
  rcases Nat.mod_two_eq_zero_or_one (dg σ j) with h | h
  · rw [show (dg σ j + 0) % 2 = 0 by omega, show (dg σ j + 1) % 2 = 1 by omega]; rfl
  · rw [show (dg σ j + 0) % 2 = 1 by omega, show (dg σ j + 1) % 2 = 0 by omega]; exact Finset.insert_comm _ _ _

theorem re_num {σ : ℕ} (hσ : perm σ = true) (N : Num L ∅ 15 5 f) : Num L ∅ 15 5 (re f σ) := by
  have lt : ∀ i, dg σ i / 2 < 5 := fun i => by have := Nat.mod_lt (σ / 10 ^ i) (by norm_num : 0 < 10); unfold dg; omega
  have inj := perm_inj hσ
  refine ⟨by simp, fun j hj => by rw [re_bs]; exact N.mem _ (lt j), fun A hA => Or.inr ?_, fun j hj k hk e => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (N.cov A hA).resolve_left (by simp)
    have hs : (Finset.range 5).image (fun j => dg σ j / 2) = Finset.range 5 := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact Finset.mem_range.2 (lt j)
      · rw [Finset.card_image_of_injOn fun i hi j hj e => inj i (by simpa using hi) j (by simpa using hj) e]
    have : k ∈ (Finset.range 5).image (fun j => dg σ j / 2) := by rw [hs]; exact Finset.mem_range.2 hk
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 this
    exact ⟨j, Finset.mem_range.1 hj, by rw [re_bs]; exact congrArg _ h⟩
  · rw [re_bs, re_bs] at e
    exact inj j hj k hk (N.inj _ (lt j) _ (lt k) e)

theorem class_slots : ∀ E ∈ classes, ∀ e ∈ E, e.1 % 3 < 2 ∧ e.2 % 3 < 2 := by decide

theorem class_lt : ∀ E ∈ classes, ∀ e ∈ E, e.1 < 15 ∧ e.2 < 15 := by decide

theorem img_eq (f : ℕ → V) (σ : ℕ) {s : ℕ} (hs : s % 3 < 2) : re f σ (15 + s) = f (img 15 σ s) := by
  have e : img 15 σ s = 15 + 3 * (dg σ (s / 3) / 2) + (dg σ (s / 3) + s % 3) % 2 := fc_eq _ _
  rw [e, ← re_slot f σ (s / 3) hs]; congr 1; omega

/-- **Three bases through `h`, five loose ones.** -/
theorem refute3 (C : Cfg par3 bases3 x g L) : False := by
  have hno : ¬Ext x {g 0, g 7} L := C.nosel (0, 7) (by simp [par3])
  have hP : ∀ L' ⊆ L, L'.card ≤ 4 → Ext x {g 0, g 7} L' := by
    obtain ⟨e, he, h⟩ := C.alt _ (by simp only [par3]; exact List.mem_cons_self : [(0, 7, 4)] ∈ par3.alts)
    rw [List.mem_singleton] at he; subst he; exact h
  have hc : L.card = 5 := C.card
  have hS := C.sys (a := 0) (b := 7) (show 0 < 15 by norm_num) (show 7 < 15 by norm_num) (hP ∅ (by simp) (by simp))
  have hset : ([0, 7].map g).toFinset = {g 0, g 7} := by simp
  rcases step' hS hno with h2 | hst
  swap
  · obtain ⟨f, f1, N, G, hG, f2⟩ := chain (K := 5) (L0 := 15) (G₀ := base 5 15 bases3) (by norm_num) (by norm_num) (fun A hA => (C.base A hA).2)
      (fun L' h h' => hP L' h (by omega)) 4 0 g L [0, 7] (base 5 15 bases3) rfl hc num_start (by simp) (by rw [hset]; exact hst)
      (fun c _ h _ => start_inv hset c h) fun _ _ h => h
    exact five_all G hG _ (C.model ok3 N (fun a ha => f1 a ha) (by simp [par3])) (f2 (sub_of_cfg C ok3 N fun a ha => f1 a ha)) no_ban
  -- two free slots in every base
  obtain ⟨f, f1, N, hF⟩ : ∃ f : ℕ → V, (∀ a < 15, f a = g a) ∧ Num L ∅ 15 5 f ∧ Free x f := by
    have key : ∀ n, ∀ i (f : ℕ → V) (D : Finset (Finset V)), n + i = 5 → D.card = n → Num L D 15 i f → (∀ a < 15, f a = g a) →
        (∀ j < i, ∀ e < 2, ¬(orthGraph x).Adj (g 0) (f (15 + 3 * j + e)) ∧ ¬(orthGraph x).Adj (g 7) (f (15 + 3 * j + e))) →
        ∃ f : ℕ → V, (∀ a < 15, f a = g a) ∧ Num L ∅ 15 5 f ∧ Free x f := by
      intro n
      induction n with
      | zero =>
        intro i f D hi hD N h1 h2
        rw [Finset.card_eq_zero.1 hD, show i = 5 by omega] at N
        exact ⟨f, h1, N, fun j hj e he => by rw [h1 0 (by norm_num), h1 7 (by norm_num)]; exact h2 j (by omega) e he⟩
      | succ n ih =>
        intro i f D hi hD N h1 h3
        obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < D.card)
        have hA3 := (C.base A (N.sub hA)).2
        obtain ⟨a, ha, b, hb, ab, ha', hb'⟩ := h2 A (N.sub hA)
        obtain ⟨z, hz, za, zb, -⟩ := third hA3 ha hb ab
        have old : ∀ m < 15 + 3 * i, put f (15 + 3 * i) a b z m = f m := fun m hm => put_lt hm
        refine ih (i + 1) _ (D.erase A) (by omega) (by rw [Finset.card_erase_of_mem hA, hD]; rfl) (N.next hA hA3 ha hb hz ab za.symm zb.symm)
          (fun m hm => (old m (by omega)).trans (h1 m hm)) fun j hj e he => ?_
        by_cases hji : j < i
        · rw [old _ (by omega)]; exact h3 j hji e he
        · obtain rfl : j = i := by omega
          have : e = 0 ∨ e = 1 := by omega
          rcases this with rfl | rfl
          · rw [add_zero, put0]; exact ⟨ha' _ (by simp), ha' _ (by simp)⟩
          · rw [put1]; exact ⟨hb' _ (by simp), hb' _ (by simp)⟩
    exact key 5 0 g L rfl hc num_start (fun _ _ => rfl) fun j hj => absurd hj (by omega)
  have C' : Cfg par3c bases3 x g L := ⟨C.rays, C.base, C.disj, C.card, C.out, C.inj, C.tri, C.nosel, fun A hA => absurd hA (by simp [par3c])⟩
  refine rTree _ (C'.model ok3c N f1 fun E hE σ hσ => ?_) (sub_of_cfg C' ok3c N f1) (ban_ok hF)
  by_contra! hcon
  have hE' : E ∈ classes := hE
  refine no_class C (re_num hσ N) (f := re f σ) (fun a ha => by unfold re; rw [ite_eq_left ha]; exact f1 a ha) (fun j hj e he => ?_) E hE' fun e he => ?_
  · have h0 : re f σ 0 = f 0 := by unfold re; rw [ite_eq_left (by norm_num)]
    have h7 : re f σ 7 = f 7 := by unfold re; rw [ite_eq_left (by norm_num)]
    have lt : dg σ j / 2 < 5 := by have := Nat.mod_lt (σ / 10 ^ j) (by norm_num : 0 < 10); unfold dg; omega
    rw [re_slot f σ j he, h0, h7]; exact hF _ lt _ (Nat.mod_lt _ (by norm_num))
  · obtain ⟨s1, s2⟩ := class_slots E hE' e he
    have h := hcon e he
    refine ⟨?_, ?_, ?_⟩
    · have := class_lt E hE' e he; omega
    · have := class_lt E hE' e he; omega
    · rw [img_eq f σ s1, img_eq f σ s2]; exact h.2.2

end FiveLoose
