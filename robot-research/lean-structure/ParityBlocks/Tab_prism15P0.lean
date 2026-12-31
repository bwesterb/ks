import ListedSigns.Tables

/-! Made by search/tables.py: 4 graphs with 15 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 100000

namespace ParityBlocks

open PathSigns ListedSigns

def prism15P0 : List ℕ := [
0x125089021140861202841540550,
0x125089021110a214022412a06a0,
0x1250890211208612030412a06a0,
0x125089021110921802241540550]

theorem prism15P0_no : Part 15 18 prism15P0 :=
  part_parity (by decide) (by decide)
    (cs := [
0x16d4a96d495ca4b5ca495c83b5483b5c83ad483adcc3396c339cc3156c315a92b5492b40e,
0x18d5250d5258d50d0d50d2e3a52e3a0693b8693a1883b9883a5cb2318b231cb20d8b20c0e,
0x12e5b12e591ac5b9ac591c62b5262b5c62b1262b1cb2318b231aa1a52a1a5aa1912a1900e,
0x14e62cce62d4e610ce6116d2ad6d2988b2b48b299462b5462ada91a9491a9a9191491900e])
    (by decide +kernel) (by decide +kernel)

end ParityBlocks
