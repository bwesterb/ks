import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# A small checker for search trees on 30 labelled rays

`R` is a relation on the labels `0 … 29` (orthogonality of labelled rays).  `Model P R` lists what is known: `R` is symmetric, has no
ring of four, certain choices (`prs` and one slot of every loose base) contain two related labels, and of certain pairs (`alts`) one
extends over any few loose bases.  `go` runs through a search tree, given as a list of numbers; `go_sound`: if it accepts there is no `R`.
A graph is a number: bit `30 a + b` says that `a` and `b` are joined.
-/

namespace FiveLoose.Search

/-- `f x`, with `x` evaluated first by the kernel. -/
def fc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

/-- `A` if `x = 0`, else `B`. -/
def zr {α : Type} (x : ℕ) (A B : α) : α := Nat.rec A (fun _ _ => B) x

def tb (G i : ℕ) : Bool := zr (Nat.land (Nat.shiftRight G i) 1) false true
def ix (a b : ℕ) : ℕ := Nat.add (Nat.mul 30 a) b
def ed (a b : ℕ) : ℕ := Nat.lor (Nat.pow 2 (ix a b)) (Nat.pow 2 (ix b a))
def row (G a : ℕ) : ℕ := Nat.land (Nat.shiftRight G (Nat.mul 30 a)) 1073741823

/-- The union of the rows of the labels in `ra`, and `acc`. -/
def nbrs (G n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ acc => acc) (fun _ ih ra acc => zr ra acc (fc (Nat.log2 ra) fun k =>
    fc (Nat.xor ra (Nat.pow 2 k)) fun ra' => ih ra' (Nat.lor acc (Nat.shiftRight G (Nat.mul 30 k))))) n

/-- Label, row and mark of `a` in one number. -/
def rx (G a : ℕ) : ℕ := Nat.lor a (Nat.shiftLeft (Nat.lor (row G a) (Nat.pow 2 (Nat.add 30 a))) 5)

/-- The labels at distance two from `a`, and those known not to be joined to `a`, in the places of `rx`. -/
def nb (G B a : ℕ) : ℕ := Nat.shiftLeft (Nat.lor (Nat.land (nbrs G 30 (row G a) 0) 1073741823) (Nat.shiftLeft (row B a) 30)) 5

/-- The pairs `a, b` with `b` in the list that are not excluded; members are packed by `rx`. -/
def optsA (N a : ℕ) (l : List ℕ) (r : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec r (fun e _ ih => zr (Nat.land N e) ((a, Nat.mod e 32) :: ih) ih) l

/-- All pairs of the list that are not excluded. -/
def opts (G B : ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec [] (fun e l ih => fc (Nat.mod e 32) fun a => fc (nb G B a) fun N => optsA N a l ih) l

/-- The packed list. -/
def pack (G : ℕ) (l : List ℕ) : List ℕ := List.rec [] (fun a _ ih => fc (rx G a) fun e => e :: ih) l

/-- The set of the members of the list. -/
def setOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.lor (Nat.pow 2 a) ih) l

/-- No two members of the list are joined. -/
def indep (G S : ℕ) (l : List ℕ) : Bool := List.rec true (fun a _ ih => zr (Nat.land (Nat.shiftRight G (Nat.mul 30 a)) S) ih false) l

def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l

/-- One slot of each loose base. -/
def slots (n : ℕ) : ℕ → ℕ → List ℕ :=
  Nat.rec (fun _ _ => []) (fun _ ih m c => fc (Nat.add m (Nat.mod c 3)) fun v => v :: ih (Nat.add m 3) (Nat.div c 3)) n

/-- No choice of slots in the bases of `mask` avoids `forb` and right angles; the first slot is `m`. -/
def blk (G n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) (fun _ ih m mask forb => fc m fun m => zr (Nat.mod mask 2) (ih (Nat.add m 3) (Nat.div mask 2) forb)
    (zr (Nat.land (Nat.shiftRight forb m) 1) (ih (Nat.add m 3) (Nat.div mask 2) (Nat.lor forb (Nat.shiftRight G (Nat.mul 30 m)))) true &&
    (zr (Nat.land (Nat.shiftRight forb (Nat.add m 1)) 1) (ih (Nat.add m 3) (Nat.div mask 2) (Nat.lor forb (Nat.shiftRight G (Nat.mul 30 (Nat.add m 1))))) true &&
    zr (Nat.land (Nat.shiftRight forb (Nat.add m 2)) 1) (ih (Nat.add m 3) (Nat.div mask 2) (Nat.lor forb (Nat.shiftRight G (Nat.mul 30 (Nat.add m 2))))) true))) n

/-- Number of bases in the mask. -/
def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => m % 2 + cnt n (m / 2)

structure Par where
  K : ℕ
  L0 : ℕ
  prs : List (ℕ × ℕ)
  alts : List (List (ℕ × ℕ × ℕ))
  cls : List (List (ℕ × ℕ))

/-- `a` and `b` do not extend over the bases of the mask. -/
def bad (P : Par) (G a b mask : ℕ) : Bool :=
  tb G (ix a b) || blk G P.K P.L0 mask (Nat.lor (Nat.shiftRight G (30 * a)) (Nat.shiftRight G (30 * b)))

/-- All pairs of the list fail, with the masks `ms` (digits in base 32). -/
def altbad (P : Par) (G : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (a, b, j) :: l, ms => Nat.ble (cnt P.K (ms % 32)) j && bad P G a b (ms % 32) && altbad P G l (ms / 32)

/-- The image of slot `s` when the loose bases are renumbered: decimal digit `d` of `σ` in place `i` sends slot `e` of base `i` to slot
`d + e` (mod 2) of base `d / 2`. -/
def img (L0 σ s : ℕ) : ℕ :=
  fc (Nat.mod (Nat.div σ (Nat.pow 10 (Nat.div s 3))) 10) fun d => Nat.add (Nat.add L0 (Nat.mul 3 (Nat.div d 2))) (Nat.mod (Nat.add d (Nat.mod s 3)) 2)

def perm (σ : ℕ) : Bool :=
  Nat.beq (2 ^ (σ % 10 / 2) + 2 ^ (σ / 10 % 10 / 2) + 2 ^ (σ / 100 % 10 / 2) + 2 ^ (σ / 1000 % 10 / 2) + 2 ^ (σ / 10000 % 10 / 2)) 31

def isobad (L0 G σ : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (s, t) :: l => tb G (ix (img L0 σ s) (img L0 σ t)) && isobad L0 G σ l

def loop (rec : ℕ → ℕ → List ℕ → Option (List ℕ)) (G : ℕ) (l : List (ℕ × ℕ)) : ℕ → List ℕ → Option (List ℕ) :=
  List.rec (fun _ ts => some ts) (fun p _ ih B ts =>
    Option.rec none (fun ts' => ih (Nat.lor B (Nat.pow 2 (ix p.1 p.2))) ts') (rec (Nat.lor G (ed p.1 p.2)) B ts)) l

/-- A branching node: the pair `p` and the slots `c`. -/
def branch (rec : ℕ → ℕ → List ℕ → Option (List ℕ)) (G B : ℕ) (l : List ℕ) (ts : List ℕ) : Option (List ℕ) :=
  Bool.rec none (loop rec G (opts G B (pack G l)) B ts) (fc (setOf l) fun S => indep G S l)

/-- One node: `k = t % 4` is the kind, `d = t / 4`: 0 a choice, 1 a pair of `alts`, 2 a class, 3 a graph refuted before. -/
def node (P : Par) (kn : List (ℕ × ℕ)) (rec : ℕ → ℕ → List ℕ → Option (List ℕ)) (G B k d : ℕ) (ts : List ℕ) : Option (List ℕ) :=
  zr k
    (Option.rec none (fun p => branch rec G B (p.1 :: p.2 :: slots P.K P.L0 (Nat.div d 16)) ts) P.prs[Nat.mod d 16]?)
    (zr (Nat.sub k 1)
      (Option.rec none (fun A => Bool.rec none (some ts) (altbad P G A (Nat.div d 32))) P.alts[Nat.mod d 32]?)
      (zr (Nat.sub k 2) (Option.rec none (fun E => Bool.rec none (some ts) (perm (Nat.div d 8) && isobad P.L0 G (Nat.div d 8) E)) P.cls[Nat.mod d 8]?)
        (Option.rec none (fun p => Bool.rec none (some ts) (Nat.beq G p.1 && Nat.beq B p.2)) kn[d]?)))

def go (P : Par) (kn : List (ℕ × ℕ)) (n : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (fun _ _ _ => none) (fun _ ih G B ts => List.rec none (fun t ts _ => node P kn ih G B (Nat.mod t 4) (Nat.div t 4) ts) ts) n

/-- All graphs of the list are refuted by the trees in `ts`. -/
def run (P : Par) (kn : List (ℕ × ℕ)) (B : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | G :: Gs, ts => match go P kn 60 G B ts with
    | none => false
    | some ts' => run P kn B Gs ts'

/-- The list of numbers packed in `N`, `27` bits each. -/
def dec : ℕ → ℕ → List ℕ → List ℕ
  | 0, N, l => N :: l
  | d + 1, N, l => dec d (Nat.mod N (Nat.pow 2 (27 * 2 ^ d))) (dec d (Nat.div N (Nat.pow 2 (27 * 2 ^ d))) l)

/-! ### Soundness -/

/-- The slot chosen by `c` in base `i`. -/
def sl (L0 : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ := L0 + 3 * i + c i

structure Model (P : Par) (R : ℕ → ℕ → Prop) : Prop where
  top : P.L0 + 3 * P.K ≤ 30
  prsTop : ∀ p ∈ P.prs, p.1 < 30 ∧ p.2 < 30
  altTop : ∀ A ∈ P.alts, ∀ e ∈ A, e.1 < 30 ∧ e.2.1 < 30
  symm : ∀ a b, R a b → R b a
  irr : ∀ a, ¬R a a
  nosq : ∀ a t s b, R a t → R t s → R s b → R b a → a = s ∨ t = b
  /-- a choice contains two related labels -/
  nosel : ∀ p ∈ P.prs, ∀ c : ℕ → ℕ, (∀ i, c i < 3) → ∃ a b, R a b ∧ (a = p.1 ∨ a = p.2 ∨ ∃ i < P.K, a = sl P.L0 c i) ∧
    (b = p.1 ∨ b = p.2 ∨ ∃ i < P.K, b = sl P.L0 c i)
  /-- one of the pairs extends over few bases -/
  alt : ∀ A ∈ P.alts, ∃ e ∈ A, ¬R e.1 e.2.1 ∧ ∀ I : Finset ℕ, (∀ i ∈ I, i < P.K) → I.card ≤ e.2.2 → ∃ c : ℕ → ℕ, (∀ i, c i < 3) ∧
    ∀ i ∈ I, ¬R e.1 (sl P.L0 c i) ∧ ¬R e.2.1 (sl P.L0 c i) ∧ ∀ j ∈ I, ¬R (sl P.L0 c i) (sl P.L0 c j)
  cls : ∀ E ∈ P.cls, ∀ σ, perm σ = true → ∃ e ∈ E, ¬R (img P.L0 σ e.1) (img P.L0 σ e.2)

/-- All edges of the graph are related. -/
def Sub (G : ℕ) (R : ℕ → ℕ → Prop) : Prop := ∀ a b, a < 30 → b < 30 → tb G (30 * a + b) = true → R a b

theorem fc_eq {α : Type} (x : ℕ) (f : ℕ → α) : fc x f = f x := by cases x <;> rfl

theorem zr_eq {α : Type} (x : ℕ) (A B : α) : zr x A B = if x = 0 then A else B := by cases x <;> rfl

theorem tb_eq (G i : ℕ) : tb G i = G.testBit i := by
  have e : tb G i = if (G >>> i) &&& 1 = 0 then false else true := zr_eq _ _ _
  rw [e, Nat.testBit, Nat.and_comm]
  have : 1 &&& G >>> i = (G >>> i) % 2 := by rw [Nat.and_comm, Nat.and_one_is_mod]
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one (G >>> i) with h | h <;> rw [h] <;> rfl

theorem tb_or (G H i : ℕ) : tb (Nat.lor G H) i = (tb G i || tb H i) := by
  rw [tb_eq, tb_eq, tb_eq]; exact Nat.testBit_or ..

theorem tb_pow (n i : ℕ) : tb (Nat.pow 2 n) i = decide (n = i) := by
  rw [tb_eq]; exact Nat.testBit_two_pow

theorem tb_shift (G n i : ℕ) : tb (Nat.shiftRight G n) i = tb G (n + i) := by
  rw [tb_eq, tb_eq]; exact Nat.testBit_shiftRight ..

theorem tb_row {G a i : ℕ} (h : tb (row G a) i = true) : i < 30 ∧ tb G (30 * a + i) = true := by
  have e : row G a = (G >>> (30 * a)) &&& (2 ^ 30 - 1) := rfl
  rw [tb_eq, e, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  rw [← tb_shift, tb_eq]; exact h.1

theorem exists_tb {n : ℕ} (h : n ≠ 0) : ∃ i, tb n i = true := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne h
  exact ⟨i, by rw [tb_eq]; simpa using hi⟩

theorem tb_log {n : ℕ} (h : n ≠ 0) : tb n (Nat.log2 n) = true := by
  rw [tb_eq]; exact Nat.testBit_log2 h

theorem nbrs_sound {G s : ℕ} : ∀ n ra acc, tb (nbrs G n ra acc) s = true → tb acc s = true ∨ ∃ t, tb ra t = true ∧ tb G (30 * t + s) = true := by
  intro n
  induction n with
  | zero => intro ra acc h; exact Or.inl h
  | succ n ih =>
    intro ra acc h
    have e : nbrs G (n + 1) ra acc = if ra = 0 then acc else nbrs G n (ra ^^^ 2 ^ Nat.log2 ra) (Nat.lor acc (Nat.shiftRight G (30 * Nat.log2 ra))) := by
      change zr ra acc (fc (Nat.log2 ra) _) = _
      rw [zr_eq, fc_eq, fc_eq]; rfl
    rw [e] at h
    by_cases hr : ra = 0
    · rw [ite_eq_left hr] at h; exact Or.inl h
    rw [ite_eq_right hr] at h
    rcases ih _ _ h with h | ⟨t, h1, h2⟩
    · rw [tb_or, tb_shift, Bool.or_eq_true] at h
      exact h.imp_right fun h => ⟨_, tb_log hr, h⟩
    · refine Or.inr ⟨t, ?_, h2⟩
      by_cases e' : Nat.log2 ra = t
      · rw [← e']; exact tb_log hr
      · rw [tb_eq] at h1 ⊢
        rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne e', Bool.xor_false] at h1
        exact h1

theorem tb_and (G H i : ℕ) : tb (Nat.land G H) i = (tb G i && tb H i) := by
  rw [tb_eq, tb_eq, tb_eq]; exact Nat.testBit_and ..

theorem tb_shl (G n i : ℕ) : tb (Nat.shiftLeft G n) i = (decide (n ≤ i) && tb G (i - n)) := by
  rw [tb_eq, tb_eq]; exact Nat.testBit_shiftLeft ..

theorem tb_small {a i n : ℕ} (h : a < 2 ^ n) (hi : n ≤ i) : tb a i = false := by
  rw [tb_eq]; exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))

theorem rx_mod {G a : ℕ} (h : a < 30) : rx G a % 32 = a := by
  have e : rx G a = a ||| (Nat.lor (row G a) (Nat.pow 2 (Nat.add 30 a))) <<< 5 := rfl
  rw [e, show 32 = 2 ^ 5 from rfl, Nat.or_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.or_zero, Nat.mod_eq_of_lt (by omega)]

/-- What it means that a pair is excluded. -/
def Excl (G B a b : ℕ) : Prop := tb B (30 * a + b) = true ∨
  ∃ t s, t < 30 ∧ s < 30 ∧ tb G (30 * a + t) = true ∧ tb G (30 * t + s) = true ∧ tb G (30 * b + s) = true

theorem excl {G B a b : ℕ} (hb : b < 30) (h : Nat.land (nb G B a) (rx G b) ≠ 0) : Excl G B a b := by
  obtain ⟨i, hi⟩ := exists_tb h
  rw [tb_and, nb, tb_shl, tb_or, tb_and, tb_shl, rx, tb_or, tb_shl, tb_or, tb_pow] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hi
  obtain ⟨⟨h5, h1⟩, h2⟩ := hi
  have h2 := (h2.resolve_left (by rw [tb_small (n := 5) (by omega) h5]; simp)).2
  have sm : tb 1073741823 (i - 5) = true → i - 5 < 30 := fun h => by
    by_contra hh
    rw [tb_small (n := 30) (by norm_num) (by omega)] at h; exact absurd h (by simp)
  rcases h2 with h2 | h2
  · obtain ⟨h3, h4⟩ := tb_row h2
    rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · rcases nbrs_sound _ _ _ h1 with h | ⟨t, h6, h7⟩
      · rw [tb_eq, Nat.zero_testBit] at h; exact absurd h (by simp)
      · obtain ⟨h8, h9⟩ := tb_row h6
        exact Or.inr ⟨t, _, h8, h3, h9, h7, h4⟩
    · omega
  · have h2 : 30 + b = i - 5 := h2
    rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · have := sm h1; omega
    · have := (tb_row h1).2
      rw [show i - 5 - 30 = b by omega] at this
      exact Or.inl this

theorem mem_pairs {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (n : a ≠ b) : (a, b) ∈ pairs l ∨ (b, a) ∈ pairs l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.1 ha with e | ha <;> rcases List.mem_cons.1 hb with e' | hb <;> subst_vars
    · exact absurd rfl n
    · exact Or.inl (Or.inl ⟨b, hb, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl, rfl⟩)
    · exact (ih ha hb).imp Or.inr Or.inr

theorem pairs_mem {l : List ℕ} {a b : ℕ} (h : (a, b) ∈ pairs l) : a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [pairs] at h
  | cons c l ih =>
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨b, hb, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem optsA_sound {G B a : ℕ} {r : List (ℕ × ℕ)} : ∀ l : List ℕ, (∀ b ∈ l, b < 30) →
    (∀ b ∈ l, (a, b) ∈ optsA (nb G B a) a (pack G l) r ∨ Excl G B a b) ∧ (∀ p ∈ r, p ∈ optsA (nb G B a) a (pack G l) r) ∧
      ∀ p ∈ optsA (nb G B a) a (pack G l) r, p ∈ r ∨ p.1 = a ∧ p.2 ∈ l := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun b hb => absurd hb (by simp), fun p h => h, fun p h => Or.inl h⟩
  | cons b l ih =>
    intro hl
    obtain ⟨h1, h2, h3⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have hb := hl b List.mem_cons_self
    have e : optsA (nb G B a) a (pack G (b :: l)) r = if Nat.land (nb G B a) (rx G b) = 0 then
        (a, b) :: optsA (nb G B a) a (pack G l) r else optsA (nb G B a) a (pack G l) r := by
      have e1 : pack G (b :: l) = rx G b :: pack G l := fc_eq (rx G b) fun e => e :: pack G l
      rw [e1]
      change zr _ ((a, rx G b % 32) :: _) _ = _
      rw [zr_eq, rx_mod hb]; rfl
    rw [e]
    by_cases h : Nat.land (nb G B a) (rx G b) = 0
    · rw [ite_eq_left h]
      refine ⟨fun c hc => ?_, fun p hp => List.mem_cons_of_mem _ (h2 p hp), fun p hp => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact Or.inl List.mem_cons_self
        · exact (h1 c hc).imp_left (List.mem_cons_of_mem _)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact Or.inr ⟨rfl, List.mem_cons_self⟩
        · exact (h3 p hp).imp_right fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩
    · rw [ite_eq_right h]
      refine ⟨fun c hc => ?_, h2, fun p hp => (h3 p hp).imp_right fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inr (excl hb h)
      · exact h1 c hc

theorem opts_sound {G B : ℕ} : ∀ l : List ℕ, (∀ b ∈ l, b < 30) → (∀ p ∈ pairs l, p ∈ opts G B (pack G l) ∨ Excl G B p.1 p.2) ∧
    ∀ p ∈ opts G B (pack G l), p.1 ∈ l ∧ p.2 ∈ l := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun p hp => absurd hp (by simp [pairs]), fun p hp => absurd hp List.not_mem_nil⟩
  | cons a l ih =>
    intro hl
    have hl' := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨h1, h2⟩ := ih hl'
    have e : opts G B (pack G (a :: l)) = optsA (nb G B a) a (pack G l) (opts G B (pack G l)) := by
      have e1 : pack G (a :: l) = rx G a :: pack G l := fc_eq (rx G a) fun e => e :: pack G l
      rw [e1]
      change fc (rx G a % 32) (fun a => fc (nb G B a) fun N => optsA N a (pack G l) (opts G B (pack G l))) = _
      rw [fc_eq, fc_eq, rx_mod (hl a List.mem_cons_self)]
    rw [e]
    obtain ⟨h3, h4, h5⟩ := optsA_sound (G := G) (B := B) (a := a) (r := opts G B (pack G l)) l hl'
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [pairs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨b, hb, rfl⟩ | hp
      · exact h3 b hb
      · exact (h1 p hp).imp_left (h4 p)
    · rcases h5 p hp with h | ⟨h, h'⟩
      · exact ⟨List.mem_cons_of_mem _ (h2 p h).1, List.mem_cons_of_mem _ (h2 p h).2⟩
      · exact ⟨h ▸ List.mem_cons_self, List.mem_cons_of_mem _ h'⟩

theorem tb_setOf {l : List ℕ} {a : ℕ} (h : a ∈ l) : tb (setOf l) a = true := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    have e : setOf (b :: l) = Nat.lor (Nat.pow 2 b) (setOf l) := rfl
    rw [e, tb_or, tb_pow, Bool.or_eq_true, decide_eq_true_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

theorem indep_sound {G S : ℕ} : ∀ {l : List ℕ}, indep G S l = true → ∀ a ∈ l, ∀ b, tb S b = true → tb G (30 * a + b) = false := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons c l ih =>
    intro h a ha b hb
    have e : indep G S (c :: l) = if Nat.land (Nat.shiftRight G (30 * c)) S = 0 then indep G S l else false := zr_eq _ _ _
    rw [e] at h
    split_ifs at h with h1
    rcases List.mem_cons.1 ha with rfl | ha
    · have h2 : tb (Nat.land (Nat.shiftRight G (30 * a)) S) b = false := by rw [h1, tb_eq, Nat.zero_testBit]
      rw [tb_and, tb_shift, hb, Bool.and_true] at h2; exact h2
    · exact ih h a ha b hb

theorem slots_cons (n m c : ℕ) : slots (n + 1) m c = (m + c % 3) :: slots n (m + 3) (c / 3) := fc_eq (m + c % 3) fun v => v :: slots n (m + 3) (c / 3)

theorem mem_slots {L0 : ℕ} : ∀ n i c v, v ∈ slots n (L0 + 3 * i) c ↔ ∃ j < n, v = L0 + 3 * (i + j) + c / 3 ^ j % 3 := by
  intro n
  induction n with
  | zero => intro i c v; exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨j, hj, _⟩ => absurd hj (by omega)⟩
  | succ n ih =>
    intro i c v
    rw [slots_cons, List.mem_cons, show L0 + 3 * i + 3 = L0 + 3 * (i + 1) by ring, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · refine ⟨j + 1, by omega, ?_⟩
        rw [h, pow_succ', Nat.div_div_eq_div_mul]; congr 2; ring
    · rintro ⟨j, hj, h⟩
      rcases j with - | j
      · exact Or.inl (by simpa using h)
      · refine Or.inr ⟨j, by omega, ?_⟩
        rw [h, pow_succ', Nat.div_div_eq_div_mul]; congr 2; ring

variable {P : Par} {R : ℕ → ℕ → Prop} (M : Model P R)
include M

theorem excl_sound {G B a b : ℕ} (ha : a < 30) (hb : b < 30) (hG : Sub G R) (hB : ∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b)
    (h1 : tb G (30 * a + b) = false) (h2 : tb G (30 * b + a) = false) (h : Excl G B a b) : ¬R a b := by
  rcases h with h | ⟨t, s, t30, s30, h3, h4, h5⟩
  · exact hB a b ha hb h
  · intro hR
    rcases M.nosq a t s b (hG a t ha t30 h3) (hG t s t30 s30 h4) (M.symm _ _ (hG b s hb s30 h5)) (M.symm _ _ hR) with e | e
    · subst e; rw [h5] at h2; exact absurd h2 (by decide)
    · subst e; rw [h3] at h1; exact absurd h1 (by decide)

theorem loop_sound {rec : ℕ → ℕ → List ℕ → Option (List ℕ)} {G : ℕ} (hG : Sub G R)
    (hrec : ∀ G' B ts r, rec G' B ts = some r → Sub G' R → (∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b) → False) :
    ∀ l B ts r, loop rec G l B ts = some r → (∀ p ∈ l, p.1 < 30 ∧ p.2 < 30) →
      (∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b) → ∀ p ∈ l, ¬R p.1 p.2 := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ p hp; simp at hp
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    intro B ts r h ht hB p hp
    obtain ⟨ha, hb⟩ := ht _ List.mem_cons_self
    have ht' := fun p hp => ht p (List.mem_cons_of_mem _ hp)
    have e : loop rec G ((a, b) :: l) B ts =
      Option.rec none (fun ts' => loop rec G l (Nat.lor B (Nat.pow 2 (30 * a + b))) ts') (rec (Nat.lor G (ed a b)) B ts) := rfl
    rw [e] at h
    cases e' : rec (Nat.lor G (ed a b)) B ts with
    | none => rw [e'] at h; exact absurd h (by simp)
    | some ts' =>
      rw [e'] at h
      have hab : ¬R a b := fun hR => hrec _ _ _ _ e' (fun u v hu hv h' => by
        rw [tb_or, ed, tb_or, tb_pow, tb_pow, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
        rcases h' with h' | h' | h'
        · exact hG u v hu hv h'
        · have h' : 30 * a + b = 30 * u + v := h'
          obtain ⟨rfl, rfl⟩ : a = u ∧ b = v := by omega
          exact hR
        · have h' : 30 * b + a = 30 * u + v := h'
          obtain ⟨rfl, rfl⟩ : b = u ∧ a = v := by omega
          exact M.symm _ _ hR) hB
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hab
      · refine ih _ _ _ h ht' (fun u v hu hv h' => ?_) p hp
        rw [tb_or, tb_pow, Bool.or_eq_true, decide_eq_true_eq] at h'
        rcases h' with h' | h'
        · exact hB u v hu hv h'
        · obtain ⟨rfl, rfl⟩ : a = u ∧ b = v := by omega
          exact hab

omit M in
theorem bool_rec {b : Bool} {α : Type} {X : Option α} {r : α} (h : (Bool.rec none X b : Option α) = some r) : b = true ∧ X = some r := by
  cases b
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

/-- In a branching node all pairs of the list are excluded. -/
theorem branch_sound {rec : ℕ → ℕ → List ℕ → Option (List ℕ)} {G B : ℕ} (hG : Sub G R)
    (hrec : ∀ G' B ts r, rec G' B ts = some r → Sub G' R → (∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b) → False)
    (hB : ∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b) {l ts r : List ℕ} (hl : ∀ v ∈ l, v < 30) (h : branch rec G B l ts = some r) :
    ∀ p ∈ pairs l, ¬R p.1 p.2 := by
  obtain ⟨h1, h2⟩ := bool_rec h
  rw [fc_eq] at h1
  obtain ⟨h3, h4⟩ := opts_sound (G := G) (B := B) l hl
  intro p hp
  obtain ⟨a1, a2⟩ := pairs_mem (a := p.1) (b := p.2) hp
  rcases h3 p hp with h | h
  · exact loop_sound M hG hrec _ _ _ _ h2 (fun q hq => ⟨hl _ (h4 q hq).1, hl _ (h4 q hq).2⟩) hB p h
  · exact excl_sound M (hl _ a1) (hl _ a2) hG hB (indep_sound h1 _ a1 _ (tb_setOf a2)) (indep_sound h1 _ a2 _ (tb_setOf a1)) h

omit M in
theorem blk_succ (G n m mask forb : ℕ) : blk G (n + 1) m mask forb = if mask % 2 = 0 then blk G n (m + 3) (mask / 2) forb else
    (tb forb m || blk G n (m + 3) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * m)))) &&
    ((tb forb (m + 1) || blk G n (m + 3) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * (m + 1))))) &&
    (tb forb (m + 2) || blk G n (m + 3) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * (m + 2)))))) := by
  have gen : ∀ (y : ℕ) (b : Bool), zr y b true = (zr y false true || b) := fun y b => by cases y <;> simp [zr]
  have key : ∀ k b, zr (Nat.land (Nat.shiftRight forb k) 1) b true = (tb forb k || b) := fun k b => gen _ b
  change fc m (fun m => zr (mask % 2) (blk G n (m + 3) (mask / 2) forb)
    (zr (Nat.land (Nat.shiftRight forb m) 1) (blk G n (m + 3) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * m)))) true &&
    (zr (Nat.land (Nat.shiftRight forb (m + 1)) 1) (blk G n (m + 3) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * (m + 1))))) true &&
    zr (Nat.land (Nat.shiftRight forb (m + 2)) 1) (blk G n (m + 3) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * (m + 2))))) true))) = _
  rw [fc_eq, zr_eq, key m, key (m + 1), key (m + 2)]

omit M in
theorem blk_sound {L0 G : ℕ} {c : ℕ → ℕ} (hc : ∀ i, c i < 3) : ∀ n i mask forb, blk G n (L0 + 3 * i) mask forb = true →
    (∃ j < n, mask.testBit j = true ∧ tb forb (sl L0 c (i + j)) = true) ∨
    ∃ j < n, ∃ k < n, mask.testBit j = true ∧ mask.testBit k = true ∧ tb G (30 * sl L0 c (i + j) + sl L0 c (i + k)) = true := by
  intro n
  induction n with
  | zero => intro i mask forb h; exact absurd h (by simp [blk])
  | succ n ih =>
    intro i mask forb h
    have up : ∀ j, mask.testBit (j + 1) = (mask / 2).testBit j := fun j => by rw [Nat.testBit_succ]
    have e1 : ∀ j, sl L0 c (i + 1 + j) = sl L0 c (i + (j + 1)) := fun j => by rw [add_right_comm]; rfl
    rw [blk_succ, show L0 + 3 * i + 3 = L0 + 3 * (i + 1) by ring] at h
    by_cases e : mask % 2 = 0
    · rw [ite_eq_left e] at h
      rcases ih _ _ _ h with ⟨j, hj, h1, h2⟩ | ⟨j, hj, k, hk, h1, h2, h3⟩
      · exact Or.inl ⟨j + 1, by omega, by rw [up]; exact h1, by rw [← e1]; exact h2⟩
      · exact Or.inr ⟨j + 1, by omega, k + 1, by omega, by rw [up]; exact h1, by rw [up]; exact h2, by rw [← e1 j, ← e1 k]; exact h3⟩
    · have h0 : mask.testBit 0 = true := by rw [Nat.testBit_zero, decide_eq_true_eq]; omega
      rw [ite_eq_right e] at h
      have key : (tb forb (sl L0 c i) || blk G n (L0 + 3 * (i + 1)) (mask / 2) (Nat.lor forb (Nat.shiftRight G (30 * sl L0 c i)))) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        have := hc i
        unfold sl
        interval_cases c i
        exacts [h.1, h.2.1, h.2.2]
      rw [Bool.or_eq_true] at key
      rcases key with h1 | h1
      · exact Or.inl ⟨0, by omega, h0, h1⟩
      · rcases ih _ _ _ h1 with ⟨j, hj, h1, h2⟩ | ⟨j, hj, k, hk, h1, h2, h3⟩
        · rw [tb_or, tb_shift, Bool.or_eq_true, e1] at h2
          rcases h2 with h2 | h2
          · exact Or.inl ⟨j + 1, by omega, by rw [up]; exact h1, h2⟩
          · exact Or.inr ⟨0, by omega, j + 1, by omega, h0, by rw [up]; exact h1, h2⟩
        · exact Or.inr ⟨j + 1, by omega, k + 1, by omega, by rw [up]; exact h1, by rw [up]; exact h2, by rw [← e1 j, ← e1 k]; exact h3⟩

omit M in
theorem cnt_eq : ∀ n m, cnt n m = ((Finset.range n).filter fun i => m.testBit i = true).card := by
  intro n
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    intro m
    rw [cnt, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', Nat.testBit_zero, add_comm]
    simp only [Nat.testBit_succ]
    congr 1
    split_ifs with h <;> simp at h <;> omega

theorem bad_sound {G a b j mask : ℕ} (hG : Sub G R) (ha : a < 30) (hb : b < 30) (h : bad P G a b mask = true) (hj : cnt P.K mask ≤ j)
    (hn : ¬R a b) (hI : ∀ I : Finset ℕ, (∀ i ∈ I, i < P.K) → I.card ≤ j → ∃ c : ℕ → ℕ, (∀ i, c i < 3) ∧
      ∀ i ∈ I, ¬R a (sl P.L0 c i) ∧ ¬R b (sl P.L0 c i) ∧ ∀ j ∈ I, ¬R (sl P.L0 c i) (sl P.L0 c j)) : False := by
  unfold bad at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hn (hG a b ha hb h)
  obtain ⟨c, hc, h1⟩ := hI ((Finset.range P.K).filter fun i => mask.testBit i = true) (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    (by rw [← cnt_eq]; exact hj)
  have s30 : ∀ i < P.K, sl P.L0 c i < 30 := fun i hi => by have := M.top; have := hc i; unfold sl; omega
  have mm : ∀ i < P.K, mask.testBit i = true → i ∈ (Finset.range P.K).filter fun i => mask.testBit i = true := fun i h h' =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 h, h'⟩
  rcases blk_sound (L0 := P.L0) hc P.K 0 mask _ h with ⟨j, hj, h2, h3⟩ | ⟨j, hj, k, hk, h2, h3, h4⟩
  · rw [zero_add, tb_or, tb_shift, tb_shift, Bool.or_eq_true] at h3
    obtain ⟨h4, h5, -⟩ := h1 j (mm j hj h2)
    rcases h3 with h3 | h3
    · exact h4 (hG _ _ ha (s30 j hj) h3)
    · exact h5 (hG _ _ hb (s30 j hj) h3)
  · rw [zero_add, zero_add] at h4
    exact (h1 j (mm j hj h2)).2.2 k (mm k hk h3) (hG _ _ (s30 j hj) (s30 k hk) h4)

omit M in
theorem altbad_mem {G : ℕ} : ∀ (A : List (ℕ × ℕ × ℕ)) ms, altbad P G A ms = true → ∀ e ∈ A, ∃ mask, cnt P.K mask ≤ e.2.2 ∧ bad P G e.1 e.2.1 mask = true := by
  intro A
  induction A with
  | nil => intro _ _ e he; simp at he
  | cons q l ih =>
    obtain ⟨a, b, j⟩ := q
    intro ms h e he
    simp only [altbad, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, Nat.le_of_ble_eq_true h.1.1, h.1.2⟩
    · exact ih _ h.2 e he

omit M in
theorem isobad_mem {L0 G σ : ℕ} : ∀ l, isobad L0 G σ l = true → ∀ e ∈ l, tb G (30 * img L0 σ e.1 + img L0 σ e.2) = true := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons q l ih =>
    obtain ⟨s, t⟩ := q
    intro h e he
    simp only [isobad, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact ih h.2 e he

/-- The graph `p.1` with the exclusions `p.2` is refuted. -/
def Refuted (P : Par) (G B : ℕ) : Prop :=
  ∀ R, Model P R → Sub G R → (∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b) → False

def AllRef (P : Par) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => Refuted P p.1 p.2 ∧ AllRef P l

omit M in
theorem AllRef.mem {l : List (ℕ × ℕ)} (h : AllRef P l) : ∀ p ∈ l, Refuted P p.1 p.2 := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons q l ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

omit M in
theorem opt_rec {α β : Type} {F : α → Option β} {o : Option α} {r : β} (h : (Option.rec none F o : Option β) = some r) : ∃ a, o = some a ∧ F a = some r := by
  cases o with
  | none => exact absurd h (by simp)
  | some a => exact ⟨a, rfl, h⟩

theorem go_sound (hi : P.cls = [] ∨ P.K = 5) {kn : List (ℕ × ℕ)} (hk : AllRef P kn) : ∀ n G B ts r, go P kn n G B ts = some r → Sub G R →
    (∀ a b, a < 30 → b < 30 → tb B (30 * a + b) = true → ¬R a b) → False := by
  intro n
  induction n with
  | zero => intro G B ts r h; exact absurd h (by simp [go])
  | succ n ih =>
    intro G B ts r h hG hB
    rcases ts with - | ⟨t, ts⟩
    · exact absurd h (by simp [go])
    have h : node P kn (go P kn n) G B (t % 4) (t / 4) ts = some r := h
    generalize t / 4 = d at h
    unfold node at h
    rw [zr_eq, zr_eq, zr_eq] at h
    split_ifs at h with h1 h2 h3
    · obtain ⟨p, hp, h⟩ := opt_rec h
      have hp := List.mem_of_getElem? hp
      have ht := M.top
      obtain ⟨p1, p2⟩ := M.prsTop p hp
      have small : ∀ v ∈ (p.1 :: p.2 :: slots P.K P.L0 (d / 16)), v < 30 := fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact p1
        rcases List.mem_cons.1 hv with rfl | hv
        · exact p2
        obtain ⟨j, hj, rfl⟩ := (mem_slots (L0 := P.L0) _ 0 _ _).1 hv
        have := Nat.mod_lt (d / 16 / 3 ^ j) (by norm_num : 0 < 3)
        omega
      have h1 := branch_sound M hG (fun G' B' ts' r' h' h1 h2 => ih G' B' ts' r' h' h1 h2) hB small h
      obtain ⟨a, b, hR, h2, h3⟩ := M.nosel p hp (fun i => d / 16 / 3 ^ i % 3) fun i => Nat.mod_lt _ (by norm_num)
      have mem : ∀ v, (v = p.1 ∨ v = p.2 ∨ ∃ i < P.K, v = sl P.L0 (fun i => d / 16 / 3 ^ i % 3) i) → v ∈ (p.1 :: p.2 :: slots P.K P.L0 (d / 16)) := fun v hv => by
        rcases hv with rfl | rfl | ⟨i, hi, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((mem_slots (L0 := P.L0) _ 0 _ _).2 ⟨i, hi, by simp [sl]⟩))
      rcases mem_pairs (mem a h2) (mem b h3) (fun e => M.irr a (by rw [← e] at hR; exact hR)) with h4 | h4
      · exact h1 _ h4 hR
      · exact h1 _ h4 (M.symm _ _ hR)
    · obtain ⟨A, hA, h⟩ := opt_rec h
      have hA := List.mem_of_getElem? hA
      obtain ⟨e', he, h1, h2⟩ := M.alt A hA
      obtain ⟨mask, h3, h4⟩ := altbad_mem A _ (bool_rec h).1 e' he
      exact bad_sound M hG (M.altTop A hA e' he).1 (M.altTop A hA e' he).2 h4 h3 h1 h2
    · obtain ⟨E, hE, h⟩ := opt_rec h
      have hE := List.mem_of_getElem? hE
      have e := (bool_rec h).1
      rw [Bool.and_eq_true] at e
      obtain ⟨e', he, h1⟩ := M.cls E hE _ e.1
      have im : ∀ s, img P.L0 (Nat.div d 8) s < 30 := fun s => by
        have := M.top
        rcases hi with hi | hi
        · rw [hi] at hE; simp at hE
        · have hd := Nat.mod_lt (Nat.div d 8 / 10 ^ (s / 3)) (by norm_num : 0 < 10)
          have e2 : img P.L0 (Nat.div d 8) s = P.L0 + 3 * (Nat.div d 8 / 10 ^ (s / 3) % 10 / 2) + (Nat.div d 8 / 10 ^ (s / 3) % 10 + s % 3) % 2 := fc_eq _ _
          rw [e2]; omega
      exact h1 (hG _ _ (im _) (im _) (isobad_mem E e.2 e' he))
    · obtain ⟨p, hp, h⟩ := opt_rec h
      have hp := List.mem_of_getElem? hp
      have e := (bool_rec h).1
      rw [Bool.and_eq_true] at e
      have e1 := Nat.eq_of_beq_eq_true e.1
      have e2 := Nat.eq_of_beq_eq_true e.2
      subst e1; subst e2
      exact hk.mem p hp R M hG hB

omit M in
theorem run_sound (hi : P.cls = [] ∨ P.K = 5) {kn : List (ℕ × ℕ)} (hk : AllRef P kn) {B : ℕ} :
    ∀ Gs ts, run P kn B Gs ts = true → ∀ G ∈ Gs, Refuted P G B := by
  intro Gs
  induction Gs with
  | nil => intro _ _ G hG; simp at hG
  | cons G Gs ih =>
    intro ts h G' hG'
    unfold run at h
    cases e : go P kn 60 G B ts with
    | none => rw [e] at h; exact absurd h (by simp)
    | some ts' =>
      rw [e] at h
      rcases List.mem_cons.1 hG' with rfl | hG'
      · exact fun R M hs hB => go_sound M hi hk _ _ _ _ _ e hs hB
      · exact ih _ h G' hG'

omit M in
/-- One graph. -/
theorem one_sound (hi : P.cls = [] ∨ P.K = 5) {kn : List (ℕ × ℕ)} (hk : AllRef P kn) {B G : ℕ} {ts : List ℕ} (h : run P kn B [G] ts = true) : Refuted P G B :=
  run_sound hi hk _ _ h G List.mem_cons_self

end FiveLoose.Search
