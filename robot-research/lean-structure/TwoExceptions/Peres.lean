import OneFailure.ConwayKochen

/-!
# Control: Peres' system (33 rays): every selection with one failure, so every island selection, recovers everything

33 rays are more than the theorem covers.  Kernel computation as for Conway and Kochen (`OneFailure.ConwayKochen.alone`): the complete list of the 200 selections and the closure
of each.  No hypothesis.
-/

open TriangleRules PathsGenerate.Checker SixResidual

namespace TwoExceptions.Peres

open OneFailure OneFailure.Check

set_option maxRecDepth 100000

local notation "ray" => SixResidual.Peres.ray

def tris : List (Tri 33) := SixResidual.Peres.required ++ SixResidual.Peres.optional

def nb (i : ℕ) : ℕ := [2433892896, 4311810112, 1090781200, 16810368, 554172420, 130029569, 153092098, 16786440, 302022664, 939524097, 276832384, 4328783904, 1082196000, 34604160,
  3670017, 9437448, 2147749890, 7516192769, 2147551236, 201342992, 57345, 541081664, 606076960, 37920, 255, 10528, 138936352, 67633728, 1793, 6291984, 4295102468, 458753,
  1073874946].getD i 0

theorem nb_ok : ∀ i : Fin 33, nb i = SixResidual.Peres.tab i ∧ nb i < 2 ^ 33 := by decide +kernel

theorem base_ok : (tris.all fun t => SixResidual.Peres.od t.1 t.2.1 && (SixResidual.Peres.od t.1 t.2.2 && SixResidual.Peres.od t.2.1 t.2.2)) = true := by decide +kernel

theorem all_ok : ∀ a b, SixResidual.Peres.od a b = true → ∀ c, SixResidual.Peres.od a c = true → SixResidual.Peres.od b c = true →
    ∃ t ∈ tris, ({a, b, c} : Finset (Fin 33)) = tset t := by decide +kernel

theorem model : Model (orthGraph ray) nb tris where
  adj i j := by rw [(nb_ok i).1]; exact TenDetermine.Controls.peres_adj
  small i := (nb_ok i).2
  base t ht := by
    have h := List.all_eq_true.1 base_ok t ht
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨TenDetermine.Controls.peres_adj.2 h.1, TenDetermine.Controls.peres_adj.2 h.2.1, TenDetermine.Controls.peres_adj.2 h.2.2⟩
  all a b h1 c h2 h3 := all_ok a b (TenDetermine.Controls.peres_adj.1 h1) c (TenDetermine.Controls.peres_adj.1 h2) (TenDetermine.Controls.peres_adj.1 h3)

/-- The 200 selections, as bit patterns (num/controls.py). -/
def sets : List ℕ :=
  [1770468, 1771116, 3539890, 3540538, 3802022, 3802670, 3867556, 3868204, 4064162, 4064810, 13175237, 13183053, 14355396, 22683392, 22744832, 22943488,
   29584128, 30092032, 31132416, 54973952, 55481856, 56497664, 87170816, 87232256, 87430912, 92498688, 94579456, 95619840, 103027739, 103059603, 104207898,
   117888512, 119969280, 120985088, 137757106, 137757754, 163801344, 172233755, 172265619, 189191168, 403071034, 403095730, 405151802, 405176498, 406192186,
   406192306, 423819264, 423880704, 424079360, 432236544, 440848530, 457625600, 538640868, 538641516, 612436421, 612444237, 629369088, 654758912, 805527660,
   805552356, 806035564, 806060260, 807075948, 807076068, 881027148, 889387008, 889448448, 889647104, 897804288, 923193344, 939679790, 939704486, 939745324,
   939770020, 939941930, 939966626, 1086392785, 1086400601, 1086917057, 1086924873, 1149307345, 1149315161, 1151338899, 1151346715, 1151404433, 1151412249,
   1151598995, 1151606811, 1176765467, 1176797331, 1185153051, 1185153171, 1220544915, 1220552731, 1220610449, 1220618265, 1220805011, 1220812827, 1245971483,
   1246003347, 1254359067, 1254359187, 1686178241, 1686186057, 2151154598, 2151155246, 2170035968, 2234523392, 2571171840, 3036739584, 3087032366, 3087057062,
   3224372146, 3224372794, 3224896418, 3224897066, 3243773696, 3250612992, 3251120896, 3252161280, 3299871634, 3308261120, 3313527552, 3315608320, 3316648704,
   3358589362, 3358590010, 3384830208, 3623903290, 3623927986, 3625984058, 3626008754, 3627024442, 3627024562, 3636488218, 3644909568, 3653265408, 3850397952,
   4110477312, 4118833152, 4160774186, 4160798882, 4308140485, 4308148301, 4332983385, 4333015249, 4333245517, 4333277381, 4333306957, 4333338821, 4333507657,
   4333539521, 4341694541, 4341694661, 4395897945, 4395929809, 4397995033, 4398026897, 4467201049, 4467232913, 4907401669, 4907409485, 4932506701, 4932538565,
   4932568141, 4932600005, 4932768841, 4932800705, 4940955725, 4940955845, 6444024804, 6444025452, 6446121892, 6446122540, 6465001216, 6481778252, 6497031680,
   6497539584, 6498555392, 6529488640, 6559946240, 6562027008, 6563042816, 6631248896, 6866137088, 6899683328, 6980895204, 6980895852, 7096816640, 7247781996,
   7247806692, 7248289900, 7248314596, 7249330284, 7249330404, 7331704832, 7348474052, 7365251072, 7381999660, 7382024356]

theorem runs : (tris.all fun t₀ => run nb (fun ch ex => Nat.beq (Nat.lor ch ex) (2 ^ 33 - 1) && sets.elem ch)
    (tris.filter fun t => !Nat.beq (mask t) (mask t₀)) 0 (mask t₀)) = true := by decide +kernel

def adj : List (ℕ × ℕ) := (List.range 33).map fun v => (2 ^ v, nb v)

theorem adj_ok : Lists (orthGraph ray) adj := by
  refine lists_of (fun i => ?_) (by simp [adj])
  have e : adj.getD i.1 (0, 0) = (2 ^ i.1, nb i) := by simp [adj, List.getD_eq_getElem?_getD]
  rw [e]
  exact ⟨rfl, fun j hj => (model.adj i j).2 hj, model.small i⟩

theorem closures : (sets.all fun s => Nat.beq (close adj 40 s) (2 ^ 33 - 1)) = true := by decide +kernel

/-- **In Peres' system every independent set that meets every base except one recovers all 33 rays, alone.** -/
theorem alone {S : Set (Fin 33)} {F : Fin 3 → Fin 33} (h : IsOneFailure (orthGraph ray) S F) : SevenPairs.reached ray S = Set.univ := by
  obtain ⟨s, hs, rfl⟩ := complete (sets := sets) model runs h
  exact reached_of_close adj_ok (List.all_eq_true.1 closures s hs)

theorem all_valid : (sets.all fun s => Nat.blt s (2 ^ 33) && tris.any (valid nb tris s)) = true := by decide +kernel
theorem nodup : sets.Nodup := by decide +kernel

/-- There are exactly 200 of them. -/
theorem number : {S | ∃ F, IsOneFailure (orthGraph ray) S F}.ncard = 200 := by
  have := count model (fun S F h => complete model runs h) all_valid nodup (fun _ => True) (fun _ => true) (by simp)
  simp only [and_true] at this
  rw [this]; decide +kernel

end TwoExceptions.Peres
