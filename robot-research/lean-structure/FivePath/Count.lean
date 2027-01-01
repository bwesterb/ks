/-!
# Counting the starting forms (087, section 2): the computation

READ THIS.  `total_eq`: a sum over all `i ≤ j ≤ k < 74` and `w < 10`, computed by the kernel with natural numbers only; it is 42,809.  What the numbers mean is proved in `Starts.lean`.  The tables are packed in one number each:
entry `i` of `CT`, `MT`, `CW`, `MW` has twelve bits, of `ST`, `SW` eight.
-/

namespace FivePath.Count

def CT : Nat := 258019299816989772686686925181559562318400258217426675490519272439045400982620524245881482628614929300549588827348621050724300467013576128671317436373304066391386418750403590594358591972414322387652294554295469616005609694269171904678031179588449957539629440721485824
def MT : Nat := 1029774481983453048726007224599826050439613646280127082761304513732589995523511491337740797215470178860039453898877093465682024435812800678883279052090683356701267310498528856280054140152283655996730216618378175937842409109786271506351892599152430207862083818167988735
def ST : Nat := 4639983312652806572621290953359819539059964851918082567137902833663020174250686834608955410359103255399699790763446524141206611665833624515778148617107161109198505360211373523456
def CW : Nat := 83097032455721462565185851150565376
def MW : Nat := 663293103447543144936507240964420095
def SW : Nat := 42649233720008981414400

def ent (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 12 i)) 4095
def perm (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 8 i)) 255

/-- `f n`, with `n` evaluated first. -/
def force (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n
def sumTo (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun k r => Nat.add (f k) r) n

/-- Each of the three digits is 1, 2 or 3. -/
def okc (c : Nat) : Bool := Nat.beq (Nat.land (Nat.add c 1092) 2184) 0 && Nat.beq (Nat.land (Nat.add c 1911) 2184) 2184

def lo (a b c : Nat) : Nat := bif Nat.ble a b then (bif Nat.ble a c then a else c) else (bif Nat.ble b c then b else c)
def hi (a b c : Nat) : Nat := bif Nat.ble a b then (bif Nat.ble b c then c else b) else (bif Nat.ble a c then c else a)
def mid (a b c : Nat) : Nat := Nat.sub (Nat.add (Nat.add a b) c) (Nat.add (lo a b c) (hi a b c))
def code (i j k w : Nat) : Nat := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul i 74) j) 74) k) 10) w
/-- The code of the form with `x` and `y` exchanged. -/
def swapped (i j k w : Nat) : Nat := code (lo (perm ST i) (perm ST j) (perm ST k)) (mid (perm ST i) (perm ST j) (perm ST k)) (hi (perm ST i) (perm ST j) (perm ST k)) (perm SW w)

/-- The test for one form: `c` and `m` belong to the words of `A`, `B` and of the three components. -/
def test (c m i j k w : Nat) : Bool := Nat.beq (Nat.land m (ent MW w)) 0 && (okc (Nat.add c (ent CW w)) && Nat.ble (code i j k w) (swapped i j k w))

def c0 : Nat := Nat.add (ent CW 4) (ent CW 6)
def m0 : Nat := Nat.land (ent MW 4) (ent MW 6)

def row (c m i j k : Nat) : Nat := sumTo 10 fun w => bif test c m i j k w then 1 else 0
def plane (c m i j : Nat) : Nat := sumTo 74 fun k => bif Nat.ble j k then force (Nat.add c (ent CT k)) fun c => force (Nat.land m (ent MT k)) fun m => row c m i j k else 0
def slice (i : Nat) : Nat := sumTo 74 fun j => bif Nat.ble i j then force (Nat.add (Nat.add c0 (ent CT i)) (ent CT j)) fun c => force (Nat.land (Nat.land m0 (ent MT i)) (ent MT j)) fun m => plane c m i j else 0


/-- **42,809.** -/
theorem total_eq : sumTo 74 slice = 42809 := by decide +kernel

end FivePath.Count
