import SmallThreeColours.Join16x1

/-! # 16 vertices: 288 graphs made of triangles, 86912 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order16

set_option maxRecDepth 1000000

theorem bt127_ok : bt127.All (ok 16 B (List.range 16) (keys 16)) := ⟨b128_ok, by decide +kernel, b129_ok⟩
theorem bt128_ok : bt128.All (ok 16 B (List.range 16) (keys 16)) := ⟨b130_ok, by decide +kernel, b131_ok⟩
theorem bt129_ok : bt129.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt127_ok, by decide +kernel, bt128_ok⟩
theorem bt130_ok : bt130.All (ok 16 B (List.range 16) (keys 16)) := ⟨b132_ok, by decide +kernel, b133_ok⟩
theorem bt131_ok : bt131.All (ok 16 B (List.range 16) (keys 16)) := ⟨b134_ok, by decide +kernel, b135_ok⟩
theorem bt132_ok : bt132.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt130_ok, by decide +kernel, bt131_ok⟩
theorem bt133_ok : bt133.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt129_ok, by decide +kernel, bt132_ok⟩
theorem bt134_ok : bt134.All (ok 16 B (List.range 16) (keys 16)) := ⟨b136_ok, by decide +kernel, b137_ok⟩
theorem bt135_ok : bt135.All (ok 16 B (List.range 16) (keys 16)) := ⟨b138_ok, by decide +kernel, b139_ok⟩
theorem bt136_ok : bt136.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt134_ok, by decide +kernel, bt135_ok⟩
theorem bt137_ok : bt137.All (ok 16 B (List.range 16) (keys 16)) := ⟨b140_ok, by decide +kernel, b141_ok⟩
theorem bt138_ok : bt138.All (ok 16 B (List.range 16) (keys 16)) := ⟨b142_ok, by decide +kernel, b143_ok⟩
theorem bt139_ok : bt139.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt137_ok, by decide +kernel, bt138_ok⟩
theorem bt140_ok : bt140.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt136_ok, by decide +kernel, bt139_ok⟩
theorem bt141_ok : bt141.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt133_ok, by decide +kernel, bt140_ok⟩
theorem bt142_ok : bt142.All (ok 16 B (List.range 16) (keys 16)) := ⟨b144_ok, by decide +kernel, b145_ok⟩
theorem bt143_ok : bt143.All (ok 16 B (List.range 16) (keys 16)) := ⟨b146_ok, by decide +kernel, b147_ok⟩
theorem bt144_ok : bt144.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt142_ok, by decide +kernel, bt143_ok⟩
theorem bt145_ok : bt145.All (ok 16 B (List.range 16) (keys 16)) := ⟨b148_ok, by decide +kernel, b149_ok⟩
theorem bt146_ok : bt146.All (ok 16 B (List.range 16) (keys 16)) := ⟨b150_ok, by decide +kernel, b151_ok⟩
theorem bt147_ok : bt147.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt145_ok, by decide +kernel, bt146_ok⟩
theorem bt148_ok : bt148.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt144_ok, by decide +kernel, bt147_ok⟩
theorem bt149_ok : bt149.All (ok 16 B (List.range 16) (keys 16)) := ⟨b152_ok, by decide +kernel, b153_ok⟩
theorem bt150_ok : bt150.All (ok 16 B (List.range 16) (keys 16)) := ⟨b154_ok, by decide +kernel, b155_ok⟩
theorem bt151_ok : bt151.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt149_ok, by decide +kernel, bt150_ok⟩
theorem bt152_ok : bt152.All (ok 16 B (List.range 16) (keys 16)) := ⟨b156_ok, by decide +kernel, b157_ok⟩
theorem bt153_ok : bt153.All (ok 16 B (List.range 16) (keys 16)) := ⟨b158_ok, by decide +kernel, b159_ok⟩
theorem bt154_ok : bt154.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt152_ok, by decide +kernel, bt153_ok⟩
theorem bt155_ok : bt155.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt151_ok, by decide +kernel, bt154_ok⟩
theorem bt156_ok : bt156.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt148_ok, by decide +kernel, bt155_ok⟩
theorem bt157_ok : bt157.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt141_ok, by decide +kernel, bt156_ok⟩
theorem bt158_ok : bt158.All (ok 16 B (List.range 16) (keys 16)) := ⟨b160_ok, by decide +kernel, b161_ok⟩
theorem bt159_ok : bt159.All (ok 16 B (List.range 16) (keys 16)) := ⟨b162_ok, by decide +kernel, b163_ok⟩
theorem bt160_ok : bt160.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt158_ok, by decide +kernel, bt159_ok⟩
theorem bt161_ok : bt161.All (ok 16 B (List.range 16) (keys 16)) := ⟨b164_ok, by decide +kernel, b165_ok⟩
theorem bt162_ok : bt162.All (ok 16 B (List.range 16) (keys 16)) := ⟨b166_ok, by decide +kernel, b167_ok⟩
theorem bt163_ok : bt163.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt161_ok, by decide +kernel, bt162_ok⟩
theorem bt164_ok : bt164.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt160_ok, by decide +kernel, bt163_ok⟩
theorem bt165_ok : bt165.All (ok 16 B (List.range 16) (keys 16)) := ⟨b168_ok, by decide +kernel, b169_ok⟩
theorem bt166_ok : bt166.All (ok 16 B (List.range 16) (keys 16)) := ⟨b170_ok, by decide +kernel, b171_ok⟩
theorem bt167_ok : bt167.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt165_ok, by decide +kernel, bt166_ok⟩
theorem bt168_ok : bt168.All (ok 16 B (List.range 16) (keys 16)) := ⟨b172_ok, by decide +kernel, b173_ok⟩
theorem bt169_ok : bt169.All (ok 16 B (List.range 16) (keys 16)) := ⟨b174_ok, by decide +kernel, b175_ok⟩
theorem bt170_ok : bt170.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt168_ok, by decide +kernel, bt169_ok⟩
theorem bt171_ok : bt171.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt167_ok, by decide +kernel, bt170_ok⟩
theorem bt172_ok : bt172.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt164_ok, by decide +kernel, bt171_ok⟩
theorem bt173_ok : bt173.All (ok 16 B (List.range 16) (keys 16)) := ⟨b176_ok, by decide +kernel, b177_ok⟩
theorem bt174_ok : bt174.All (ok 16 B (List.range 16) (keys 16)) := ⟨b178_ok, by decide +kernel, b179_ok⟩
theorem bt175_ok : bt175.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt173_ok, by decide +kernel, bt174_ok⟩
theorem bt176_ok : bt176.All (ok 16 B (List.range 16) (keys 16)) := ⟨b180_ok, by decide +kernel, b181_ok⟩
theorem bt177_ok : bt177.All (ok 16 B (List.range 16) (keys 16)) := ⟨b182_ok, by decide +kernel, b183_ok⟩
theorem bt178_ok : bt178.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt176_ok, by decide +kernel, bt177_ok⟩
theorem bt179_ok : bt179.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt175_ok, by decide +kernel, bt178_ok⟩
theorem bt180_ok : bt180.All (ok 16 B (List.range 16) (keys 16)) := ⟨b184_ok, by decide +kernel, b185_ok⟩
theorem bt181_ok : bt181.All (ok 16 B (List.range 16) (keys 16)) := ⟨b186_ok, by decide +kernel, b187_ok⟩
theorem bt182_ok : bt182.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt180_ok, by decide +kernel, bt181_ok⟩
theorem bt183_ok : bt183.All (ok 16 B (List.range 16) (keys 16)) := ⟨b188_ok, by decide +kernel, b189_ok⟩
theorem bt184_ok : bt184.All (ok 16 B (List.range 16) (keys 16)) := ⟨b190_ok, by decide +kernel, b191_ok⟩
theorem bt185_ok : bt185.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt183_ok, by decide +kernel, bt184_ok⟩
theorem bt186_ok : bt186.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt182_ok, by decide +kernel, bt185_ok⟩
theorem bt187_ok : bt187.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt179_ok, by decide +kernel, bt186_ok⟩
theorem bt188_ok : bt188.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt172_ok, by decide +kernel, bt187_ok⟩
theorem bt189_ok : bt189.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt157_ok, by decide +kernel, bt188_ok⟩

end SmallThreeColours.Order16
