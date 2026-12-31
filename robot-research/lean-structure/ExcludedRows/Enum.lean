import ExcludedRows.Box
import BlockedCandidates.CheckSound
import TwentyFiveExtra.Statement

/-!
# The rows of `M` and `H = 0` on one graph

`spl caps s`: the lists of numbers `≤ caps` with the sum `s`.  `left`: a split of `M` over the centres and of the `M - 4` private rays with `m = 1` over the bases is excluded by the
inequalities (1) or (2), or it is not worse than one of the rows `rs`.
-/

namespace ExcludedRows

open BlockedCandidates ElevenThrough28

def spl : List ℕ → ℕ → List (List ℕ)
  | [], s => if s = 0 then [[]] else []
  | c :: cs, s => (List.range (min c s + 1)).flatMap fun a => (spl cs (s - a)).map (a :: ·)

lemma mem_spl (f cp : ℕ → ℕ) : ∀ (l : List ℕ), (∀ i ∈ l, f i ≤ cp i) → l.map f ∈ spl (l.map cp) (l.map f).sum
  | [], _ => by simp [spl]
  | i :: l, h => by
    have ih := mem_spl f cp l fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h0 := h i List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, spl, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨f i, by omega, l.map f, by rwa [Nat.add_sub_cancel_left], rfl⟩

/-- The table `W`: slope and offset. -/
def ds (a b m : ℕ) : ℕ × ℕ :=
  if a = 2 then (if b + m ≤ 2 then (60000 * (2 + b), 0) else (120000, 0))
  else if a = 1 ∧ b = 1 then (if m = 0 then (120000, 0) else if m = 1 then (120000, 10986) else (0, 0)) else (0, 0)

/-- The number of the two bases of the centre `c` that have a private ray with `m = 1`. -/
def qn (ks : List ℕ) (c : ℕ) : ℕ := (if ks.getD (c / 11) 0 = 0 then 0 else 1) + if ks.getD (c % 11) 0 = 0 then 0 else 1

/-- `S`, `S'`, and `q` at the five centres `xs` of the ring. -/
def sums (es xs ks : List ℕ) : ℕ × ℕ × List ℕ :=
  (((List.range 12).map fun i => sve full es false i (ks.getD i 0)).sum, ((List.range 12).map fun i => sve full es true i (ks.getD i 0)).sum, xs.map (qn ks))

def prs (es ms : List ℕ) : ℕ := (List.zipWith (fun c m => price (ca es c) (cb es c) m) es ms).sum
def caps (es ms : List ℕ) : ℕ := (List.zipWith (fun c m => if ca es c = 2 then min m 2 else 0) es ms).sum
def cods (es : List ℕ) : ℕ := (es.map fun c => ca es c + cb es c).sum

/-- The right sides of (1) and (2) at `E = 24`, one odd ring, of five bases. -/
def rh1 (es ms : List ℕ) (M : ℕ) : ℕ := 155524 * (48 - M) + prs es ms
def rh2 (es ms : List ℕ) (M : ℕ) : ℕ := 25 * 145450 * (48 - M) + 17 * prs es ms + 8 * (446582 * M + 122963 * cods es) + 8 * 80500

/-- The slopes at the five centres of the ring, `ps` their places in the list. -/
def slopes (es ps ms qs : List ℕ) (i : ℕ) : ℕ × ℕ :=
  let d := ds (ca es (es.getD (ps.getD i 0) 0)) (cb es (es.getD (ps.getD i 0) 0)) (ms.getD (ps.getD i 0) 0)
  let q := 2 - qs.getD i 0
  (d.1 / 2 * q, d.2 / 2 * q)

/-- For the code `11` with `m ≥ 2`: twice `404402`, and twice `V(m + 1)`, are enough for the losses. -/
def bn (a b m : ℕ) : ℕ := if a = 1 ∧ b = 1 ∧ 2 ≤ m then price 1 1 m - min 808804 (2 * ReflectedRepairs.vv (m + 1)) else 0

def bonus (es ps ms qs : List ℕ) (i : ℕ) : ℕ :=
  bn (ca es (es.getD (ps.getD i 0) 0)) (cb es (es.getD (ps.getD i 0) 0)) (ms.getD (ps.getD i 0) 0) / 2 * (2 - qs.getD i 0)

def bons (es ps ms qs : List ℕ) : ℕ := ((List.range 5).map (bonus es ps ms qs)).sum

def leq (P Q : ℕ × ℕ) : Bool := Nat.ble P.1 Q.1 && Nat.ble Q.2 P.2

/-- `s1`, `s2` the left sides. -/
def left (es ps : List ℕ) (H : ℕ) (rs : List Rw) (ms : List ℕ) (r1 r2 : ℕ) (o : ℕ × ℕ × List ℕ) : Bool :=
  let k := bons es ps ms o.2.2
  let s1 := 10 ^ 7 + 129284 * H + o.1 + k
  let s2 := 25 * 10 ^ 7 + 63500 * H + 17 * o.2.1 + 8 * 57000 * caps es ms + 17 * k
  Nat.blt r1 s1 || Nat.blt r2 s2 ||
    (rs.any fun r => Nat.ble r1 (s1 + r.R1) && Nat.ble r2 (s2 + r.R2) &&
      ((List.range 5).all fun i => leq (r.sl.getD i (0, 0)) (slopes es ps ms o.2.2 i)) &&
      (!r.lf || (leq (120000, 0) (slopes es ps ms o.2.2 5) && leq (120000, 0) (slopes es ps ms o.2.2 6))))


def capK (es : List ℕ) : List ℕ := (List.range 12).map fun i => 3 - deg es i

def opts (es xs : List ℕ) (P : ℕ) : List (ℕ × ℕ × List ℕ) := ((spl (capK es) P).map (sums es xs)).dedup


/-- All rows of `M`, `H`: excluded, not worse than a row of `rs`, or an exception. -/
def rowOk (es ps : List ℕ) (rs : List Rw) (M H : ℕ) (exc : List ℕ → ℕ × ℕ × List ℕ → Bool) (os : List (ℕ × ℕ × List ℕ)) : Bool :=
  (spl (es.map fun _ => M) M).all fun ms => os.all fun o => left es ps H rs ms (rh1 es ms M) (rh2 es ms M) o || exc ms o

end ExcludedRows
