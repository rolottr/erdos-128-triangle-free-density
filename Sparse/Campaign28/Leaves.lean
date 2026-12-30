import Sparse.Campaign28.Dual

/-! Generated from the 31-leaf integer dual in research/packets/128_c28_threshold. -/
namespace SparseHalf.Dual
open Rule
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem leaf0 : valid [50,69] [101,82,114] (d 5 :: [d 6,d 6,d 6,u 5 0,u 6 1,u 6 4,u 6 5,b 50 6,b 69 5]) := by decide

private theorem leaf1 : valid [50,69,114] [101,82,116] (d 4 :: [d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 4 2,u 5 2,u 6 2,u 6 5,b 50 6,b 69 5,b 114 2]) := by decide

private theorem leaf2 : valid [50,69,114,116] [101,82] (d 2 :: [d 4,d 5,d 5,d 5,d 6,d 6,u 5 0,u 6 1,u 5 2,u 5 3,b 50 6,b 69 5,b 114 2,a 116]) := by decide

private theorem leaf3 : valid [50,69,82] [101,105,73] (d 6 :: [d 6,u 6 0,u 6 3,u 6 4]) := by decide

private theorem leaf4 : valid [50,69,82,73] [101,105] (d 5 :: [d 5,d 5,d 6,u 5 0,u 5 2,u 5 3,u 6 5,b 69 5,b 73 5]) := by decide

private theorem leaf5 : valid [50,69,82,105] [101,114,116,84] (d 6 :: [d 6,u 6 2,u 6 3,u 6 4]) := by decide

private theorem leaf6 : valid [50,69,82,105,84] [101,114,116] (d 4 :: [d 5,d 5,d 5,d 5,d 5,d 5,d 6,d 6,d 6,d 6,d 6,u 5 0,u 6 0,u 5 1,u 6 1,u 4 2,u 5 2,u 5 2,u 6 2,u 5 4,u 5 4,u 6 5,u 6 5,u 6 5,b 69 5,b 82 2,b 82 5,b 84 5,b 84 5]) := by decide

private theorem leaf7 : valid [50,69,82,105,116] [101,114,106] (d 3 :: [d 4,d 5,d 6,u 3 1,u 4 1,u 5 1,u 6 1,b 105 1,b 116 1]) := by decide

private theorem leaf8 : valid [50,69,82,105,116,106] [101,114,73,74] (d 3 :: [d 3,d 5,d 5,d 5,d 5,d 6,d 6,u 3 0,u 5 0,u 6 0,u 3 1,u 5 1,u 6 1,u 5 2,u 5 4,b 69 5,b 82 5,b 105 1,b 106 0]) := by decide

private theorem leaf9 : valid [50,69,82,105,116,106,74] [101,114,73] (d 1 :: [d 3,d 3,d 5,d 5,d 5,d 6,u 3 0,u 5 1,u 5 4,b 69 3,b 82 5,b 105 1,a 106,b 74 5]) := by decide

private theorem leaf10 : valid [50,69,82,105,116,106,73] [101,114,41] (d 0 :: [d 3,d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 6 2,u 6 4,b 50 6,a 105,b 106 0,b 73 5]) := by decide

private theorem leaf11 : valid [50,69,82,105,116,106,73,41] [101,114] (d 0 :: [d 2,d 3,d 5,d 5,d 6,d 6,u 2 0,u 5 2,u 6 2,b 105 2,a 105,b 106 0,b 73 5,b 41 6]) := by decide

private theorem leaf12 : valid [50,69,82,105,114] [101,116] (d 2 :: [d 4,d 5,d 6,u 2 0,u 4 2,u 5 2,u 6 2,b 105 2,b 114 2]) := by decide

private theorem leaf13 : valid [50,69,82,105,114,116] [101,106] (d 2 :: [d 3,d 4,d 5,d 5,d 6,d 6,u 3 1,u 5 3,u 6 3,b 50 6,b 82 5,b 114 2,b 114 3,a 116]) := by decide

private theorem leaf14 : valid [50,69,82,105,114,116,106] [101] (d 0 :: [d 1,d 3,d 3,d 4,d 5,d 5,d 5,d 6,d 6,u 5 0,u 3 1,b 50 6,b 69 5,b 82 5,a 105,b 114 3,a 114,b 116 1,b 106 0]) := by decide

private theorem leaf15 : valid [50,69,101] [73,105] (d 3 :: [d 5,d 5,d 6,u 3 0,u 5 2,u 5 3,u 6 3,b 69 5,b 101 3]) := by decide

private theorem leaf16 : valid [50,69,101,105] [73,37] (d 3 :: [d 3,d 5,d 5,d 5,d 6,d 6,d 6,u 3 0,u 5 0,u 3 1,u 5 1,u 6 1,u 5 2,u 6 3,u 6 4,b 50 6,b 69 5,b 101 3,b 105 1]) := by decide

private theorem leaf17 : valid [50,69,101,105,37] [73,114,106] (d 3 :: [d 3,d 5,d 6,d 6,d 6,u 3 0,u 3 1,u 5 1,u 6 1,u 6 3,u 6 4,b 50 6,b 101 3,b 105 1]) := by decide

private theorem leaf18 : valid [50,69,101,105,37,106] [73,114] (d 0 :: [d 2,d 3,d 5,d 5,d 6,d 6,u 3 0,u 6 1,u 5 2,b 50 6,b 69 5,a 101,b 105 2,b 106 0]) := by decide

private theorem leaf19 : valid [50,69,101,105,37,114] [73,116] (d 0 :: [d 3,d 4,d 5,d 5,d 6,d 6,d 6,d 6,u 6 1,u 4 2,u 5 2,u 6 2,u 6 3,u 6 4,b 50 6,b 69 5,b 101 3,a 105,b 114 2]) := by decide

private theorem leaf20 : valid [50,69,101,105,37,114,116] [73] (d 0 :: [d 0,d 2,d 3,d 4,d 5,d 5,d 6,d 6,d 6,u 6 1,u 4 2,b 50 6,b 69 5,b 101 3,a 101,a 105,b 37 6,b 114 2,b 116 0]) := by decide

private theorem leaf21 : valid [50,69,101,73] [82] (d 5 :: [d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 5 2,u 5 3,u 6 4,u 6 5,b 50 6,b 69 5,b 73 5]) := by decide

private theorem leaf22 : valid [50,69,101,73,82] [116,114] (d 4 :: [d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 4 2,u 5 4,u 6 4,u 6 5,b 50 6,b 69 5,b 101 4]) := by decide

private theorem leaf23 : valid [50,69,101,73,82,114] [116,106,105] (d 3 :: [d 3,d 5,d 6,u 3 0,u 3 1,u 5 3,u 6 3,b 101 3,b 114 3]) := by decide

private theorem leaf24 : valid [50,69,101,73,82,114,105] [116,106,41] (d 0 :: [d 2,d 4,d 5,d 5,d 5,d 5,d 6,d 6,u 5 1,u 6 1,u 4 2,u 5 2,u 6 2,u 5 3,a 101,b 73 5,b 82 5,b 114 2,b 105 2]) := by decide

private theorem leaf25 : valid [50,69,101,73,82,114,105,41] [116,106] (d 0 :: [d 0,d 3,d 3,d 3,d 5,d 5,d 5,d 5,d 5,d 5,d 6,d 6,d 6,u 3 1,u 5 1,u 6 1,u 5 2,u 5 3,u 5 4,b 69 5,b 101 3,b 101 3,b 73 5,b 82 5,b 114 0,b 105 1,a 105,a 105,b 41 6]) := by decide

private theorem leaf26 : valid [50,69,101,73,82,114,106] [116] (d 1 :: [d 1,d 4,d 4,d 4,d 5,d 5,d 5,d 5,d 5,d 5,d 6,d 6,d 6,u 5 0,u 4 2,u 5 2,u 5 3,u 5 4,u 6 4,b 50 6,b 69 5,b 101 1,b 101 4,b 73 5,b 82 5,a 114,a 114,b 106 4,b 106 4]) := by decide

private theorem leaf27 : valid [50,69,101,73,82,116] [37] (d 0 :: [d 2,d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 6 3,u 6 4,b 50 6,b 69 5,a 101,b 116 0]) := by decide

private theorem leaf28 : valid [50,69,101,73,82,116,37] [105] (d 0 :: [d 2,d 3,d 5,d 5,d 6,d 6,u 3 0,u 5 3,u 6 3,b 69 5,b 101 3,a 101,b 116 0,b 37 6]) := by decide

private theorem leaf29 : valid [50,69,101,73,82,116,37,105] [41] (d 0 :: [d 2,d 4,d 5,d 5,d 5,d 5,d 6,d 6,u 5 1,u 4 2,u 5 3,u 5 4,u 6 4,b 101 4,a 101,b 73 5,b 82 5,b 37 6,b 105 2]) := by decide

private theorem leaf30 : valid [50,69,101,73,82,116,37,105,41] [] (d 0 :: [d 0,d 2,d 2,d 3,d 4,d 5,d 5,d 5,d 5,d 6,d 6,d 6,d 6,u 3 1,u 5 1,u 6 1,u 4 2,u 5 4,u 6 4,b 69 5,b 101 4,a 101,a 101,b 73 5,b 37 6,b 105 1,b 105 2,b 105 2,b 41 6]) := by decide

theorem impossible {V : Type} [Fintype V] {G : SimpleGraph V} {f : J → V}
    (h : Frame G f) (h50 : Occurs G f 50) (h69 : Occurs G f 69) : False := by
  by_cases h101 : Occurs G f 101
  · by_cases h73 : Occurs G f 73
    · by_cases h82 : Occurs G f 82
      · by_cases h116 : Occurs G f 116
        · by_cases h37 : Occurs G f 37
          · by_cases h105 : Occurs G f 105
            · by_cases h41 : Occurs G f 41
              · apply reject h [50,69,101,73,82,116,37,105,41] [] 0 [d 0,d 2,d 2,d 3,d 4,d 5,d 5,d 5,d 5,d 6,d 6,d 6,d 6,u 3 1,u 5 1,u 6 1,u 4 2,u 5 4,u 6 4,b 69 5,b 101 4,a 101,a 101,b 73 5,b 37 6,b 105 1,b 105 2,b 105 2,b 41 6] leaf30 <;> simp [h50,h69,h101,h73,h82,h116,h37,h105,h41]
              · apply reject h [50,69,101,73,82,116,37,105] [41] 0 [d 2,d 4,d 5,d 5,d 5,d 5,d 6,d 6,u 5 1,u 4 2,u 5 3,u 5 4,u 6 4,b 101 4,a 101,b 73 5,b 82 5,b 37 6,b 105 2] leaf29 <;> simp [h50,h69,h41,h101,h73,h82,h116,h37,h105]
            · apply reject h [50,69,101,73,82,116,37] [105] 0 [d 2,d 3,d 5,d 5,d 6,d 6,u 3 0,u 5 3,u 6 3,b 69 5,b 101 3,a 101,b 116 0,b 37 6] leaf28 <;> simp [h50,h69,h105,h101,h73,h82,h116,h37]
          · apply reject h [50,69,101,73,82,116] [37] 0 [d 2,d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 6 3,u 6 4,b 50 6,b 69 5,a 101,b 116 0] leaf27 <;> simp [h50,h69,h37,h101,h73,h82,h116]
        · by_cases h114 : Occurs G f 114
          · by_cases h106 : Occurs G f 106
            · apply reject h [50,69,101,73,82,114,106] [116] 1 [d 1,d 4,d 4,d 4,d 5,d 5,d 5,d 5,d 5,d 5,d 6,d 6,d 6,u 5 0,u 4 2,u 5 2,u 5 3,u 5 4,u 6 4,b 50 6,b 69 5,b 101 1,b 101 4,b 73 5,b 82 5,a 114,a 114,b 106 4,b 106 4] leaf26 <;> simp [h50,h69,h116,h101,h73,h82,h114,h106]
            · by_cases h105 : Occurs G f 105
              · by_cases h41 : Occurs G f 41
                · apply reject h [50,69,101,73,82,114,105,41] [116,106] 0 [d 0,d 3,d 3,d 3,d 5,d 5,d 5,d 5,d 5,d 5,d 6,d 6,d 6,u 3 1,u 5 1,u 6 1,u 5 2,u 5 3,u 5 4,b 69 5,b 101 3,b 101 3,b 73 5,b 82 5,b 114 0,b 105 1,a 105,a 105,b 41 6] leaf25 <;> simp [h50,h69,h116,h106,h101,h73,h82,h114,h105,h41]
                · apply reject h [50,69,101,73,82,114,105] [116,106,41] 0 [d 2,d 4,d 5,d 5,d 5,d 5,d 6,d 6,u 5 1,u 6 1,u 4 2,u 5 2,u 6 2,u 5 3,a 101,b 73 5,b 82 5,b 114 2,b 105 2] leaf24 <;> simp [h50,h69,h116,h106,h41,h101,h73,h82,h114,h105]
              · apply reject h [50,69,101,73,82,114] [116,106,105] 3 [d 3,d 5,d 6,u 3 0,u 3 1,u 5 3,u 6 3,b 101 3,b 114 3] leaf23 <;> simp [h50,h69,h116,h106,h105,h101,h73,h82,h114]
          · apply reject h [50,69,101,73,82] [116,114] 4 [d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 4 2,u 5 4,u 6 4,u 6 5,b 50 6,b 69 5,b 101 4] leaf22 <;> simp [h50,h69,h116,h114,h101,h73,h82]
      · apply reject h [50,69,101,73] [82] 5 [d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 5 2,u 5 3,u 6 4,u 6 5,b 50 6,b 69 5,b 73 5] leaf21 <;> simp [h50,h69,h82,h101,h73]
    · by_cases h105 : Occurs G f 105
      · by_cases h37 : Occurs G f 37
        · by_cases h114 : Occurs G f 114
          · by_cases h116 : Occurs G f 116
            · apply reject h [50,69,101,105,37,114,116] [73] 0 [d 0,d 2,d 3,d 4,d 5,d 5,d 6,d 6,d 6,u 6 1,u 4 2,b 50 6,b 69 5,b 101 3,a 101,a 105,b 37 6,b 114 2,b 116 0] leaf20 <;> simp [h50,h69,h73,h101,h105,h37,h114,h116]
            · apply reject h [50,69,101,105,37,114] [73,116] 0 [d 3,d 4,d 5,d 5,d 6,d 6,d 6,d 6,u 6 1,u 4 2,u 5 2,u 6 2,u 6 3,u 6 4,b 50 6,b 69 5,b 101 3,a 105,b 114 2] leaf19 <;> simp [h50,h69,h73,h116,h101,h105,h37,h114]
          · by_cases h106 : Occurs G f 106
            · apply reject h [50,69,101,105,37,106] [73,114] 0 [d 2,d 3,d 5,d 5,d 6,d 6,u 3 0,u 6 1,u 5 2,b 50 6,b 69 5,a 101,b 105 2,b 106 0] leaf18 <;> simp [h50,h69,h73,h114,h101,h105,h37,h106]
            · apply reject h [50,69,101,105,37] [73,114,106] 3 [d 3,d 5,d 6,d 6,d 6,u 3 0,u 3 1,u 5 1,u 6 1,u 6 3,u 6 4,b 50 6,b 101 3,b 105 1] leaf17 <;> simp [h50,h69,h73,h114,h106,h101,h105,h37]
        · apply reject h [50,69,101,105] [73,37] 3 [d 3,d 5,d 5,d 5,d 6,d 6,d 6,u 3 0,u 5 0,u 3 1,u 5 1,u 6 1,u 5 2,u 6 3,u 6 4,b 50 6,b 69 5,b 101 3,b 105 1] leaf16 <;> simp [h50,h69,h73,h37,h101,h105]
      · apply reject h [50,69,101] [73,105] 3 [d 5,d 5,d 6,u 3 0,u 5 2,u 5 3,u 6 3,b 69 5,b 101 3] leaf15 <;> simp [h50,h69,h73,h105,h101]
  · by_cases h82 : Occurs G f 82
    · by_cases h105 : Occurs G f 105
      · by_cases h114 : Occurs G f 114
        · by_cases h116 : Occurs G f 116
          · by_cases h106 : Occurs G f 106
            · apply reject h [50,69,82,105,114,116,106] [101] 0 [d 1,d 3,d 3,d 4,d 5,d 5,d 5,d 6,d 6,u 5 0,u 3 1,b 50 6,b 69 5,b 82 5,a 105,b 114 3,a 114,b 116 1,b 106 0] leaf14 <;> simp [h50,h69,h101,h82,h105,h114,h116,h106]
            · apply reject h [50,69,82,105,114,116] [101,106] 2 [d 3,d 4,d 5,d 5,d 6,d 6,u 3 1,u 5 3,u 6 3,b 50 6,b 82 5,b 114 2,b 114 3,a 116] leaf13 <;> simp [h50,h69,h101,h106,h82,h105,h114,h116]
          · apply reject h [50,69,82,105,114] [101,116] 2 [d 4,d 5,d 6,u 2 0,u 4 2,u 5 2,u 6 2,b 105 2,b 114 2] leaf12 <;> simp [h50,h69,h101,h116,h82,h105,h114]
        · by_cases h116 : Occurs G f 116
          · by_cases h106 : Occurs G f 106
            · by_cases h73 : Occurs G f 73
              · by_cases h41 : Occurs G f 41
                · apply reject h [50,69,82,105,116,106,73,41] [101,114] 0 [d 2,d 3,d 5,d 5,d 6,d 6,u 2 0,u 5 2,u 6 2,b 105 2,a 105,b 106 0,b 73 5,b 41 6] leaf11 <;> simp [h50,h69,h101,h114,h82,h105,h116,h106,h73,h41]
                · apply reject h [50,69,82,105,116,106,73] [101,114,41] 0 [d 3,d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 6 2,u 6 4,b 50 6,a 105,b 106 0,b 73 5] leaf10 <;> simp [h50,h69,h101,h114,h41,h82,h105,h116,h106,h73]
              · by_cases h74 : Occurs G f 74
                · apply reject h [50,69,82,105,116,106,74] [101,114,73] 1 [d 3,d 3,d 5,d 5,d 5,d 6,u 3 0,u 5 1,u 5 4,b 69 3,b 82 5,b 105 1,a 106,b 74 5] leaf9 <;> simp [h50,h69,h101,h114,h73,h82,h105,h116,h106,h74]
                · apply reject h [50,69,82,105,116,106] [101,114,73,74] 3 [d 3,d 5,d 5,d 5,d 5,d 6,d 6,u 3 0,u 5 0,u 6 0,u 3 1,u 5 1,u 6 1,u 5 2,u 5 4,b 69 5,b 82 5,b 105 1,b 106 0] leaf8 <;> simp [h50,h69,h101,h114,h73,h74,h82,h105,h116,h106]
            · apply reject h [50,69,82,105,116] [101,114,106] 3 [d 4,d 5,d 6,u 3 1,u 4 1,u 5 1,u 6 1,b 105 1,b 116 1] leaf7 <;> simp [h50,h69,h101,h114,h106,h82,h105,h116]
          · by_cases h84 : Occurs G f 84
            · apply reject h [50,69,82,105,84] [101,114,116] 4 [d 5,d 5,d 5,d 5,d 5,d 5,d 6,d 6,d 6,d 6,d 6,u 5 0,u 6 0,u 5 1,u 6 1,u 4 2,u 5 2,u 5 2,u 6 2,u 5 4,u 5 4,u 6 5,u 6 5,u 6 5,b 69 5,b 82 2,b 82 5,b 84 5,b 84 5] leaf6 <;> simp [h50,h69,h101,h114,h116,h82,h105,h84]
            · apply reject h [50,69,82,105] [101,114,116,84] 6 [d 6,u 6 2,u 6 3,u 6 4] leaf5 <;> simp [h50,h69,h101,h114,h116,h84,h82,h105]
      · by_cases h73 : Occurs G f 73
        · apply reject h [50,69,82,73] [101,105] 5 [d 5,d 5,d 6,u 5 0,u 5 2,u 5 3,u 6 5,b 69 5,b 73 5] leaf4 <;> simp [h50,h69,h101,h105,h82,h73]
        · apply reject h [50,69,82] [101,105,73] 6 [d 6,u 6 0,u 6 3,u 6 4] leaf3 <;> simp [h50,h69,h101,h105,h73,h82]
    · by_cases h114 : Occurs G f 114
      · by_cases h116 : Occurs G f 116
        · apply reject h [50,69,114,116] [101,82] 2 [d 4,d 5,d 5,d 5,d 6,d 6,u 5 0,u 6 1,u 5 2,u 5 3,b 50 6,b 69 5,b 114 2,a 116] leaf2 <;> simp [h50,h69,h101,h82,h114,h116]
        · apply reject h [50,69,114] [101,82,116] 4 [d 5,d 5,d 6,d 6,d 6,u 5 0,u 6 1,u 4 2,u 5 2,u 6 2,u 6 5,b 50 6,b 69 5,b 114 2] leaf1 <;> simp [h50,h69,h101,h82,h116,h114]
      · apply reject h [50,69] [101,82,114] 5 [d 6,d 6,d 6,u 5 0,u 6 1,u 6 4,u 6 5,b 50 6,b 69 5] leaf0 <;> simp [h50,h69,h101,h82,h114]

end SparseHalf.Dual
