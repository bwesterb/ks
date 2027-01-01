import TwoColumns.Model
import TwoColumns.Statement

/-!
# The strings of the colourings of the two configurations (the small checks of 057zzbi)

READ THIS.  A colouring is written as a whole number (`c.testBit i`: the ray `i` is 1).  `col11`, `col10`: the listed sets are colourings (`s = true`: the rays 0 and 3 are at a right angle).  `even4`: the four rays of the prism;
`odd_T`: the marks of section 4 with a basis; `table6`: the table of section 5; `five`: the marks of section 4 with the four rays of a prism on the other side.  By the kernel.
-/

open Finset ParityBlocks

namespace TwoColumns

def cs11 : List ℕ := [17052, 17690, 18757, 37445, 70698, 76035, 149782, 168470, 169056, 172688, 202790, 207008]
def cs10 (s : Bool) : List ℕ := if s then [17052, 17690, 18710, 18757, 37398, 37445, 37984, 41616, 70698, 71718, 75936, 76035] else [17052, 17690, 17737, 18710, 18757, 37398, 37445, 37984, 41616, 70159, 70698, 71718, 74377, 75936, 76035]

/-- The right angles of the prism, with or without `0, 3`. -/
def near10 (s : Bool) (v w : Fin 17) : Bool := near ten v w || (s && (v == 0 && w == 3 || v == 3 && w == 0))

/-- The values of the colouring `c` at the places `p`. -/
def bits (p : List ℕ) (c : ℕ) : List Bool := p.map c.testBit

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

theorem col11 : ∀ m ∈ cs11, (∀ t ∈ eleven, ∃ v ∈ t, m.testBit v.1 = true) ∧ ∀ v w : Fin 18, m.testBit v.1 = true → m.testBit w.1 = true → near eleven v w = false := by decide +kernel
theorem col10 : ∀ s, ∀ m ∈ cs10 s, (∀ t ∈ ten, ∃ v ∈ t, m.testBit v.1 = true) ∧ ∀ v w : Fin 17, m.testBit v.1 = true → m.testBit w.1 = true → near10 s v w = false := by decide +kernel

/-- Every even string at the four rays that respects the right angle `0, 3` occurs. -/
theorem even4 : ∀ s a b c d : Bool, (a ^^ b ^^ c ^^ d) = false → ¬(s = true ∧ a = true ∧ d = true) → ∃ m ∈ cs10 s, bits [0, 1, 2, 3] m = [a, b, c, d] := by decide +kernel

/-- Three terminals and a basis `p, u, v` with one of them: every string that is odd at the terminals and one once in the basis occurs. -/
theorem odd_T : ∀ e ∈ [((1 : Fin 18), (6 : Fin 18), (7 : Fin 18)), (2, 10, 13), (17, 0, 3)], ∀ a b c u v : Bool, (a ^^ b ^^ c) = true →
    [if e.1 = 1 then a else if e.1 = 2 then b else c, u, v].count true = 1 → ∃ m ∈ cs11, bits [1, 2, 17, e.2.1.1, e.2.2.1] m = [a, b, c, u, v] := by decide +kernel
theorem ends_bases : ∀ t ∈ eleven, (t.toFinset ∩ ends3).Nonempty → ∃ e ∈ [((1 : Fin 18), (6 : Fin 18), (7 : Fin 18)), (2, 10, 13), (17, 0, 3)], t.toFinset = {e.1, e.2.1, e.2.2} := by decide +kernel

theorem list_bases : ∀ e ∈ [((1 : Fin 18), (6 : Fin 18), (7 : Fin 18)), (2, 10, 13), (17, 0, 3)], e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ (e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 17) := by decide +kernel
theorem list_ends : ∀ k ∈ [((1 : Fin 18), (2 : Fin 18), (17 : Fin 18)), (1, 17, 2), (2, 17, 1)], k.1 ≠ k.2.1 ∧ k.1 ≠ k.2.2 ∧ k.2.1 ≠ k.2.2 ∧ ends3 = {k.1, k.2.1, k.2.2} := by decide +kernel

/-- **The table of section 5**: the strings that are odd at the three terminals and respect the right angles occur, but for the six of the table. -/
theorem table6 : ∀ m ∉ ends3, ∀ a b c d : Bool, (a ^^ b ^^ c) = true → (near eleven m 1 = true → d = true → a = false) → (near eleven m 2 = true → d = true → b = false) → (near eleven m 17 = true → d = true → c = false) →
    (∃ k ∈ cs11, bits [1, 2, 17, m.1] k = [a, b, c, d]) ∨ ∃ e ∈ six, e.1 = m ∧ d = true ∧ a = decide (e.2 = 1) ∧ b = decide (e.2 = 2) ∧ c = decide (e.2 = 17) := by decide +kernel

/-! ### Five marks with the four rays of a prism -/

/-- The value `a, b, c, d, e` as a number. -/
def num (b : List Bool) : ℕ := b.foldr (fun x n => 2 * n + x.toNat) 0
theorem num_inj : ∀ {b c : List Bool}, b.length = c.length → num b = num c → b = c
  | [], [], _, _ => rfl
  | x :: b, y :: c, l, h => by
    simp only [num, List.foldr_cons] at h
    have h' : 2 * num b + x.toNat = 2 * num c + y.toNat := h
    have : x = y := by cases x <;> cases y <;> simp at h' ⊢ <;> omega
    subst this
    rw [num_inj (by simpa using l) (by omega : num b = num c)]

/-- The set of the strings of `cs`, as a number. -/
def strs (cs : List ℕ) (p : List ℕ) : ℕ := cs.foldr (fun c a => a ||| 2 ^ num (bits p c)) 0
theorem mem_strs {p : List ℕ} {k : ℕ} : ∀ {cs : List ℕ}, (strs cs p).testBit k = true → ∃ c ∈ cs, num (bits p c) = k
  | [], h => by simp [strs] at h
  | c :: cs, h => by
    have h' : (strs cs p ||| 2 ^ num (bits p c)).testBit k = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h'
    rcases h' with h' | h'
    · obtain ⟨d, hd, e⟩ := mem_strs h'; exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
    · exact ⟨c, List.mem_cons_self, by simpa using h'⟩

theorem common_str {cs ds p q : List ℕ} (l : p.length = q.length) (h : strs cs p &&& strs ds q ≠ 0) : ∃ c ∈ cs, ∃ d ∈ ds, bits p c = bits q d := by
  obtain ⟨k, hk⟩ : ∃ k, (strs cs p &&& strs ds q).testBit k = true := by
    by_contra n; push Not at n
    exact h (Nat.eq_of_testBit_eq fun i => by simpa using n i)
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨c, hc, e⟩ := mem_strs hk.1; obtain ⟨d, hd, e'⟩ := mem_strs hk.2
  exact ⟨c, hc, d, hd, num_inj (by simp [bits, l]) (e.trans e'.symm)⟩

/-- The right angles between four places, and between these and a fifth. -/
def ang {n : ℕ} (r : Fin n → Fin n → Bool) (a b c d : Fin n) : List Bool := [r a b, r a c, r a d, r b c, r b d, r c d]
def ang5 {n : ℕ} (r : Fin n → Fin n → Bool) (a b c d e : Fin n) : List Bool := [r a e, r b e, r c e, r d e]

def listA : List (ℕ × ℕ × ℕ) := [(0, 0, 144246310), (0, 0, 144246342), (0, 0, 144254500), (0, 0, 144262722), (0, 0, 159973990), (0, 0, 159974502), (0, 0, 159982180), (0, 0, 159990882), (0, 0, 161022534), (0, 0, 161023014), (0, 0, 429392454), (0, 0, 429392934), (0, 0, 2148098630), (0, 0, 2148099110), (0, 0, 2157520454), (0, 0, 2157528614), (0, 0, 2157535750), (0, 0, 2157536262), (0, 0, 2174296646), (0, 0, 2174305318), (0, 0, 2299077734), (0, 0, 2299085414), (0, 0, 2299093030), (0, 0, 2299093062), (0, 0, 2300126246), (0, 0, 2300133958), (0, 0, 2307982950), (0, 0, 2417566214), (0, 0, 2417574918), (0, 0, 2424906310), (0, 0, 2424914982), (0, 0, 2433294374), (0, 0, 2433302598), (0, 0, 2441675366), (0, 0, 2441675878), (0, 0, 2441683014), (0, 0, 2441691174), (0, 0, 2550735910), (0, 0, 2550743622), (0, 0, 2551776806), (0, 0, 2551776838), (0, 0, 2551784454), (0, 0, 2551792134), (0, 4, 134817380), (0, 4, 134825570), (0, 4, 134832710), (0, 4, 134833190), (0, 4, 151593062), (0, 4, 151593542), (0, 4, 151593572), (0, 4, 151594086), (0, 4, 151601254), (0, 4, 151601766), (0, 4, 151602214), (0, 4, 151602274), (0, 4, 151609382), (0, 4, 151609414), (0, 8, 8988260), (0, 8, 8996450), (0, 8, 9003590), (0, 8, 9004070), (0, 8, 10036262), (0, 8, 10036742), (0, 8, 10036772), (0, 8, 10036806), (0, 8, 10043974), (0, 8, 10044934), (0, 8, 10044966), (0, 8, 10044994), (0, 8, 10052102), (0, 8, 10052614), (2, 0, 135873094), (2, 0, 135874054), (2, 0, 135874114), (2, 0, 152650310), (2, 0, 152650818), (2, 0, 403259974), (2, 0, 404292166), (2, 0, 404293190), (2, 0, 404308486), (2, 0, 404308998), (2, 0, 420020806), (2, 0, 420036678), (2, 0, 421003846), (2, 0, 421004358), (2, 8, 1640002), (2, 8, 1655302), (4, 0, 25772134), (4, 0, 25773094), (4, 0, 25773154), (4, 0, 26821670), (4, 0, 26821698), (4, 0, 277431334), (4, 0, 278463526), (4, 0, 278479878), (4, 0, 294192166), (4, 0, 294192230), (4, 0, 294207526), (4, 0, 294207558), (4, 0, 295175206), (4, 0, 295175238), (4, 4, 17368162), (4, 4, 17383462), (8, 0, 135865382), (8, 0, 135865862), (8, 0, 135865892), (8, 0, 152642084), (8, 0, 152642598), (8, 0, 403252262), (8, 0, 404292646), (8, 0, 404293158), (8, 0, 404300294), (8, 0, 404300806), (8, 0, 420021286), (8, 0, 420028454), (8, 0, 421003814), (8, 0, 421004326), (8, 8, 1639972), (8, 8, 1647622), (12, 0, 18351142), (12, 0, 269026342), (16, 0, 25763942), (16, 0, 25764422), (16, 0, 25764452), (16, 0, 26812964), (16, 0, 26812998), (16, 0, 277422662), (16, 0, 278463046), (16, 0, 278471174), (16, 0, 294191686), (16, 0, 294191718), (16, 0, 294199334), (16, 0, 294199366), (16, 0, 295174694), (16, 0, 295174726), (16, 4, 17367652), (16, 4, 17375302), (18, 0, 18350662), (18, 0, 269025862), (32, 0, 143722082), (32, 0, 143722084), (32, 0, 144246308), (32, 0, 144246338), (32, 0, 159450722), (32, 0, 159450724), (32, 0, 159973988), (32, 0, 159974498), (32, 0, 160432742), (32, 0, 160433254), (32, 0, 160433702), (32, 0, 160433734), (32, 0, 160498276), (32, 0, 160498786), (32, 0, 160499236), (32, 0, 160499266), (32, 0, 160956998), (32, 0, 160957478), (32, 4, 151585382), (32, 4, 151585894), (32, 4, 151586402), (32, 4, 151586404), (32, 8, 10028582), (32, 8, 10028614), (32, 8, 10028642), (32, 8, 10028644), (32, 12, 591456), (34, 0, 135857734), (34, 0, 152569414), (34, 0, 152633926), (34, 0, 152634946), (36, 0, 25756774), (36, 0, 26739814), (36, 0, 26805286), (36, 0, 26805346), (38, 0, 18351170), (40, 0, 135857702), (40, 0, 152569382), (40, 0, 152634406), (40, 0, 152634916), (48, 0, 25756262), (48, 0, 26739302), (48, 0, 26804806), (48, 0, 26804836), (56, 0, 18350628)]

def listB : List (Bool × ℕ × ℕ × ℕ) := [(false, 0, 0, 107517537), (false, 0, 0, 308844105), (false, 0, 0, 342398505), (false, 0, 0, 371758185), (false, 0, 0, 373854825), (false, 0, 0, 375424617), (false, 0, 0, 2185827945), (false, 0, 0, 2187400809), (false, 0, 0, 2187925065), (false, 0, 0, 2187925089), (false, 0, 0, 2217285225), (false, 0, 0, 2220955241), (false, 0, 0, 2221479465), (false, 0, 0, 2221479521), (false, 0, 0, 2250315369), (false, 0, 0, 2250839145), (false, 0, 0, 2250839649), (false, 0, 0, 2252412521), (false, 0, 0, 2252935785), (false, 0, 0, 2252936801), (false, 0, 0, 2418611817), (false, 0, 0, 2420708969), (false, 0, 0, 2422806057), (false, 0, 0, 2422806089), (false, 0, 0, 2450069097), (false, 0, 0, 2452165737), (false, 0, 0, 2452166217), (false, 0, 0, 2453739113), (false, 0, 0, 2455832169), (false, 0, 0, 2455836233), (false, 0, 0, 2483623529), (false, 0, 0, 2485196393), (false, 0, 0, 2487816809), (false, 0, 0, 2487817769), (false, 0, 0, 2489386601), (false, 0, 0, 2489390633), (false, 0, 0, 2517176937), (false, 0, 0, 2517177449), (false, 0, 0, 2518746729), (false, 0, 0, 2518750313), (false, 0, 0, 2520843881), (false, 0, 0, 2520846953), (false, 0, 1, 71406185), (false, 0, 1, 71407145), (false, 0, 1, 71407209), (false, 0, 1, 272729705), (false, 0, 1, 272733737), (false, 0, 1, 272733801), (false, 0, 1, 335644265), (false, 0, 1, 335647337), (false, 0, 1, 335648361), (false, 0, 1, 339838569), (false, 0, 1, 339841641), (false, 0, 1, 339842601), (false, 0, 2, 35755113), (false, 0, 2, 35755593), (false, 0, 2, 35755625), (false, 0, 2, 270632553), (false, 0, 2, 270636617), (false, 0, 2, 270636649), (false, 0, 2, 302089833), (false, 0, 2, 302093417), (false, 0, 2, 302093929), (false, 0, 2, 304186985), (false, 0, 2, 304190569), (false, 0, 2, 304191049), (false, 0, 4, 34182249), (false, 0, 4, 34182753), (false, 0, 4, 34182761), (false, 0, 4, 67736169), (false, 0, 4, 67737185), (false, 0, 4, 67737193), (false, 0, 4, 100766313), (false, 0, 4, 100766825), (false, 0, 4, 100767337), (false, 0, 4, 101290601), (false, 0, 4, 101291113), (false, 0, 4, 101291617), (false, 0, 8, 2725449), (false, 0, 8, 2725473), (false, 0, 8, 2725481), (false, 0, 8, 4822569), (false, 0, 8, 4822625), (false, 0, 8, 4822633), (false, 0, 8, 6395433), (false, 0, 8, 6395465), (false, 0, 8, 6395497), (false, 0, 8, 6919721), (false, 0, 8, 6919753), (false, 0, 8, 6919777), (false, 1, 0, 274798113), (false, 1, 0, 274798145), (false, 1, 0, 306255457), (false, 1, 0, 308287041), (false, 1, 0, 337712737), (false, 1, 0, 341841441), (false, 1, 0, 369168993), (false, 1, 0, 369169505), (false, 1, 0, 371201121), (false, 1, 0, 373297761), (false, 1, 1, 272701025), (false, 1, 1, 335615585), (false, 1, 1, 339808865), (false, 1, 1, 339809825), (false, 1, 2, 270603873), (false, 1, 2, 302061153), (false, 1, 2, 304157793), (false, 1, 2, 304158273), (false, 1, 4, 33625185), (false, 1, 4, 67179105), (false, 1, 8, 2168385), (false, 1, 8, 4265505), (false, 2, 0, 71898633), (false, 2, 0, 71898689), (false, 2, 0, 104928841), (false, 2, 0, 105387585), (false, 2, 0, 336139849), (false, 2, 0, 340268553), (false, 2, 0, 369165897), (false, 2, 0, 369169481), (false, 2, 0, 369628233), (false, 2, 0, 373294665), (false, 2, 1, 71374409), (false, 2, 1, 335615561), (false, 2, 1, 339805769), (false, 2, 1, 339809801), (false, 2, 2, 33625161), (false, 2, 2, 268502601), (false, 2, 4, 67704393), (false, 2, 4, 100734537), (false, 2, 4, 101258313), (false, 2, 4, 101258817), (false, 2, 8, 595521), (false, 2, 8, 4265481), (false, 4, 0, 71897193), (false, 4, 0, 71898209), (false, 4, 0, 73471081), (false, 4, 0, 73929825), (false, 4, 0, 273224809), (false, 4, 0, 274793577), (false, 4, 0, 274797641), (false, 4, 0, 275256393), (false, 4, 0, 340267113), (false, 4, 0, 341836905), (false, 4, 1, 71373929), (false, 4, 1, 272700521), (false, 4, 1, 339805289), (false, 4, 1, 339808361), (false, 4, 2, 2167881), (false, 4, 2, 268502121), (false, 4, 4, 595041), (false, 4, 4, 67178601), (false, 4, 8, 4789353), (false, 4, 8, 6362217), (false, 4, 8, 6886473), (false, 4, 8, 6886497), (false, 8, 0, 36247049), (false, 8, 0, 36247073), (false, 8, 0, 102831657), (false, 8, 0, 103290401), (false, 8, 0, 302585385), (false, 8, 0, 304616969), (false, 8, 0, 369165865), (false, 8, 0, 369168937), (false, 8, 0, 369627689), (false, 8, 0, 371197481), (false, 8, 1, 67179049), (false, 8, 1, 268502569), (false, 8, 2, 35722793), (false, 8, 2, 302061097), (false, 8, 2, 304154153), (false, 8, 2, 304158217), (false, 8, 4, 34149929), (false, 8, 4, 100734505), (false, 8, 4, 101257769), (false, 8, 4, 101258785), (false, 8, 8, 595489), (false, 8, 8, 2168329), (false, 16, 0, 36245609), (false, 16, 0, 36246113), (false, 16, 0, 39916137), (false, 16, 0, 40374881), (false, 16, 0, 271127145), (false, 16, 0, 274793065), (false, 16, 0, 274797097), (false, 16, 0, 275255849), (false, 16, 0, 304615529), (false, 16, 0, 308281961), (false, 16, 1, 4264489), (false, 16, 1, 268501609), (false, 16, 2, 35721833), (false, 16, 2, 270602857), (false, 16, 2, 304153193), (false, 16, 2, 304156777), (false, 16, 4, 594529), (false, 16, 4, 33624169), (false, 16, 8, 2691689), (false, 16, 8, 6361705), (false, 16, 8, 6885929), (false, 16, 8, 6885985), (false, 32, 0, 36242537), (false, 32, 0, 36243017), (false, 32, 0, 38340201), (false, 32, 0, 40371785), (false, 32, 0, 69797481), (false, 32, 0, 71893609), (false, 32, 0, 71894569), (false, 32, 0, 73926185), (false, 32, 0, 103285865), (false, 32, 0, 105382505), (false, 32, 1, 4261417), (false, 32, 1, 67175017), (false, 32, 2, 2164297), (false, 32, 2, 33621097), (false, 32, 4, 34145897), (false, 32, 4, 67700329), (false, 32, 4, 101253737), (false, 32, 4, 101254249), (false, 32, 8, 2688617), (false, 32, 8, 4785769), (false, 32, 8, 6882857), (false, 32, 8, 6882889), (true, 0, 0, 38505), (true, 1, 0, 5729), (true, 2, 0, 5705), (true, 4, 0, 5225), (true, 8, 0, 5673), (true, 16, 0, 4713), (true, 32, 0, 1641)]

def codeA (a b c d e : Fin 18) : ℕ × ℕ × ℕ := (num (ang (near eleven) a b c d), num (ang5 (near eleven) a b c d e), strs cs11 [a.1, b.1, c.1, d.1, e.1])
/-- The fifth mark is a ray of the prism, or a further ray with the value 0. -/
def codeB (s : Bool) (a b c d : Fin 17) : Option (Fin 17) → Bool × ℕ × ℕ × ℕ
  | none => (true, num (ang (near10 s) a b c d), 0, strs (cs10 s) [a.1, b.1, c.1, d.1, 20])
  | some e => (false, num (ang (near10 s) a b c d), num (ang5 (near10 s) a b c d e), strs (cs10 s) [a.1, b.1, c.1, d.1, e.1])

theorem mem_listA : ∀ t ∈ [((1 : Fin 18), (2 : Fin 18), (17 : Fin 18)), (1, 17, 2), (2, 17, 1)], ∀ c d : Fin 18, c ∉ ends3 → d ∉ ends3 → c ≠ d → codeA t.1 t.2.1 c d t.2.2 ∈ listA := by decide +kernel
theorem mem_listB : ∀ s, ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∀ e : Option (Fin 17), (∀ i ∈ e, 4 ≤ i.1) → codeB s (a.castLE (by decide)) (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide)) e ∈ listB := by decide +kernel
theorem lists_meet : ∀ a ∈ listA, ∀ b ∈ listB, a.1 = b.2.1 → (b.1 = true ∨ a.2.1 = b.2.2.1) → a.2.2 &&& b.2.2.2 ≠ 0 := by decide +kernel

end TwoColumns
