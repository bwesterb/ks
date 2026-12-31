import MarkovOrbit.ExtSound
-- written by py/gen66.py
/-! The 15 last records: nine sets of rays and the way each of them is excluded. -/
namespace MarkovOrbit
theorem rcons {cap a : ℕ} {l : List ℕ} (h : ClosedX cap a) (hl : ∀ r ∈ l, ClosedX cap r) : ∀ r ∈ a :: l, ClosedX cap r := fun r hr => by
  rcases List.mem_cons.1 hr with rfl | hr
  exacts [h, hl r hr]
theorem rnil {cap : ℕ} : ∀ r ∈ ([] : List ℕ), ClosedX cap r := fun _ h => nomatch h
def X0 : Nat := 0x104000082400800007068221b856df
theorem x0 : ClosedX 66 X0 := nodeT_sound (r := 42) (p := 19) (q := 33) (leafG (refs := []) rnil) (by decide +kernel)
def X1 : Nat := 0x164007e1fd1fff
theorem x1 : ClosedX 66 X1 := nodeT_sound (r := 46) (p := 24) (q := 30) (leafG (refs := []) rnil) (by decide +kernel)
def X2 : Nat := 0x1e6003e1f81fff
theorem x2 : ClosedX 66 X2 := nodeT_sound (r := 49) (p := 24) (q := 29) (leafG (refs := []) rnil) (by decide +kernel)
def X3 : Nat := 0x1e6602e1f81edf
theorem x3 : ClosedX 66 X3 := nodeT_sound (r := 41) (p := 20) (q := 33) (leafG (refs := []) rnil) (by decide +kernel)
def X4 : Nat := 0x5000000000180078005a1e51fff
theorem x4 : ClosedX 66 X4 := nodeS_sound (a := 1) (v := 0x270260031f0c07070c46) (leafG (refs := []) rnil) (by decide +kernel)
def X5 : Nat := 0x82000000c000000078005a1e51fff
theorem x5 : ClosedX 66 X5 := nodeB_sound (r := 82) (leafG (refs := []) rnil) (by decide +kernel)
def X6 : Nat := 0x820000008000000078005a1e51fff
theorem x6 : ClosedX 66 X6 := nodeT_sound (r := 48) (p := 21) (q := 32) (leafG (refs := [X5]) (rcons x5 rnil)) (by decide +kernel)
def X7 : Nat := 0x106800df1e71fff
theorem x7 : ClosedX 66 X7 := nodeT_sound (r := 56) (p := 17) (q := 28) (leafG (refs := []) rnil) (by decide +kernel)
def X8 : Nat := 0x480000285000979e79fff
theorem x8 : ClosedX 66 X8 := nodeS_sound (a := 1) (v := 0x270270130f0c06071c46) (leafG (refs := []) rnil) (by decide +kernel)
def X9 : Nat := 0x400000285000979e79fff
theorem x9 : ClosedX 66 X9 := nodeB_sound (r := 82) (leafG (refs := [X8]) (rcons x8 rnil)) (by decide +kernel)
def X10 : Nat := 0x285000979e79fff
theorem x10 : ClosedX 66 X10 := nodeT_sound (r := 48) (p := 21) (q := 32) (leafG (refs := [X9]) (rcons x9 rnil)) (by decide +kernel)
def X11 : Nat := 0x7800de1e79fff
theorem x11 : ClosedX 66 X11 := nodeS_sound (a := 1) (v := 0x27ea45ae4b3020904d21) (leafG (refs := []) rnil) (by decide +kernel)
def XS : List Nat := [X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11]
theorem xs : ∀ r ∈ XS, ClosedX 66 r := (rcons x0 (rcons x1 (rcons x2 (rcons x3 (rcons x4 (rcons x5 (rcons x6 (rcons x7 (rcons x8 (rcons x9 (rcons x10 (rcons x11 rnil))))))))))))
/-- The 15 records that no test excludes. -/
def FS : List Nat := [0x1068007068221b856d8, 0x5028007068221b856d8, 0x680062682a1b856d8, 0x40280062682a1b856d8, 0x20480062682a1b856d8, 0x60080062682a1b856d8, 0x600462602a5b856d8, 0x40200462602a5b856d8, 0x164007e1fd1ff8, 0x1e6003e1f81ff8, 0x1e6602e1f81ed8, 0x28000078005a1e51ff8, 0x106800df1e71ff8, 0x285000979e79ff8, 0x7800de1e79ff8]
theorem fs_ok : ∀ F ∈ FS, finX (leafX 66 XS) F = true := by decide +kernel
end MarkovOrbit
