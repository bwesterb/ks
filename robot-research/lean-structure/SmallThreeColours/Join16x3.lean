import SmallThreeColours.Join16x2

/-! # 16 vertices: 288 graphs made of triangles, 86912 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order16

set_option maxRecDepth 1000000

theorem bt190_ok : bt190.All (ok 16 B (List.range 16) (keys 16)) := ⟨b192_ok, by decide +kernel, b193_ok⟩
theorem bt191_ok : bt191.All (ok 16 B (List.range 16) (keys 16)) := ⟨b194_ok, by decide +kernel, b195_ok⟩
theorem bt192_ok : bt192.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt190_ok, by decide +kernel, bt191_ok⟩
theorem bt193_ok : bt193.All (ok 16 B (List.range 16) (keys 16)) := ⟨b196_ok, by decide +kernel, b197_ok⟩
theorem bt194_ok : bt194.All (ok 16 B (List.range 16) (keys 16)) := ⟨b198_ok, by decide +kernel, b199_ok⟩
theorem bt195_ok : bt195.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt193_ok, by decide +kernel, bt194_ok⟩
theorem bt196_ok : bt196.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt192_ok, by decide +kernel, bt195_ok⟩
theorem bt197_ok : bt197.All (ok 16 B (List.range 16) (keys 16)) := ⟨b200_ok, by decide +kernel, b201_ok⟩
theorem bt198_ok : bt198.All (ok 16 B (List.range 16) (keys 16)) := ⟨b202_ok, by decide +kernel, b203_ok⟩
theorem bt199_ok : bt199.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt197_ok, by decide +kernel, bt198_ok⟩
theorem bt200_ok : bt200.All (ok 16 B (List.range 16) (keys 16)) := ⟨b204_ok, by decide +kernel, b205_ok⟩
theorem bt201_ok : bt201.All (ok 16 B (List.range 16) (keys 16)) := ⟨b206_ok, by decide +kernel, b207_ok⟩
theorem bt202_ok : bt202.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt200_ok, by decide +kernel, bt201_ok⟩
theorem bt203_ok : bt203.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt199_ok, by decide +kernel, bt202_ok⟩
theorem bt204_ok : bt204.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt196_ok, by decide +kernel, bt203_ok⟩
theorem bt205_ok : bt205.All (ok 16 B (List.range 16) (keys 16)) := ⟨b208_ok, by decide +kernel, b209_ok⟩
theorem bt206_ok : bt206.All (ok 16 B (List.range 16) (keys 16)) := ⟨b210_ok, by decide +kernel, b211_ok⟩
theorem bt207_ok : bt207.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt205_ok, by decide +kernel, bt206_ok⟩
theorem bt208_ok : bt208.All (ok 16 B (List.range 16) (keys 16)) := ⟨b212_ok, by decide +kernel, b213_ok⟩
theorem bt209_ok : bt209.All (ok 16 B (List.range 16) (keys 16)) := ⟨b214_ok, by decide +kernel, b215_ok⟩
theorem bt210_ok : bt210.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt208_ok, by decide +kernel, bt209_ok⟩
theorem bt211_ok : bt211.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt207_ok, by decide +kernel, bt210_ok⟩
theorem bt212_ok : bt212.All (ok 16 B (List.range 16) (keys 16)) := ⟨b216_ok, by decide +kernel, b217_ok⟩
theorem bt213_ok : bt213.All (ok 16 B (List.range 16) (keys 16)) := ⟨b218_ok, by decide +kernel, b219_ok⟩
theorem bt214_ok : bt214.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt212_ok, by decide +kernel, bt213_ok⟩
theorem bt215_ok : bt215.All (ok 16 B (List.range 16) (keys 16)) := ⟨b220_ok, by decide +kernel, b221_ok⟩
theorem bt216_ok : bt216.All (ok 16 B (List.range 16) (keys 16)) := ⟨b222_ok, by decide +kernel, b223_ok⟩
theorem bt217_ok : bt217.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt215_ok, by decide +kernel, bt216_ok⟩
theorem bt218_ok : bt218.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt214_ok, by decide +kernel, bt217_ok⟩
theorem bt219_ok : bt219.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt211_ok, by decide +kernel, bt218_ok⟩
theorem bt220_ok : bt220.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt204_ok, by decide +kernel, bt219_ok⟩
theorem bt221_ok : bt221.All (ok 16 B (List.range 16) (keys 16)) := ⟨b224_ok, by decide +kernel, b225_ok⟩
theorem bt222_ok : bt222.All (ok 16 B (List.range 16) (keys 16)) := ⟨b226_ok, by decide +kernel, b227_ok⟩
theorem bt223_ok : bt223.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt221_ok, by decide +kernel, bt222_ok⟩
theorem bt224_ok : bt224.All (ok 16 B (List.range 16) (keys 16)) := ⟨b228_ok, by decide +kernel, b229_ok⟩
theorem bt225_ok : bt225.All (ok 16 B (List.range 16) (keys 16)) := ⟨b230_ok, by decide +kernel, b231_ok⟩
theorem bt226_ok : bt226.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt224_ok, by decide +kernel, bt225_ok⟩
theorem bt227_ok : bt227.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt223_ok, by decide +kernel, bt226_ok⟩
theorem bt228_ok : bt228.All (ok 16 B (List.range 16) (keys 16)) := ⟨b232_ok, by decide +kernel, b233_ok⟩
theorem bt229_ok : bt229.All (ok 16 B (List.range 16) (keys 16)) := ⟨b234_ok, by decide +kernel, b235_ok⟩
theorem bt230_ok : bt230.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt228_ok, by decide +kernel, bt229_ok⟩
theorem bt231_ok : bt231.All (ok 16 B (List.range 16) (keys 16)) := ⟨b236_ok, by decide +kernel, b237_ok⟩
theorem bt232_ok : bt232.All (ok 16 B (List.range 16) (keys 16)) := ⟨b238_ok, by decide +kernel, b239_ok⟩
theorem bt233_ok : bt233.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt231_ok, by decide +kernel, bt232_ok⟩
theorem bt234_ok : bt234.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt230_ok, by decide +kernel, bt233_ok⟩
theorem bt235_ok : bt235.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt227_ok, by decide +kernel, bt234_ok⟩
theorem bt236_ok : bt236.All (ok 16 B (List.range 16) (keys 16)) := ⟨b240_ok, by decide +kernel, b241_ok⟩
theorem bt237_ok : bt237.All (ok 16 B (List.range 16) (keys 16)) := ⟨b242_ok, by decide +kernel, b243_ok⟩
theorem bt238_ok : bt238.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt236_ok, by decide +kernel, bt237_ok⟩
theorem bt239_ok : bt239.All (ok 16 B (List.range 16) (keys 16)) := ⟨b244_ok, by decide +kernel, b245_ok⟩
theorem bt240_ok : bt240.All (ok 16 B (List.range 16) (keys 16)) := ⟨b246_ok, by decide +kernel, b247_ok⟩
theorem bt241_ok : bt241.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt239_ok, by decide +kernel, bt240_ok⟩
theorem bt242_ok : bt242.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt238_ok, by decide +kernel, bt241_ok⟩
theorem bt243_ok : bt243.All (ok 16 B (List.range 16) (keys 16)) := ⟨b248_ok, by decide +kernel, b249_ok⟩
theorem bt244_ok : bt244.All (ok 16 B (List.range 16) (keys 16)) := ⟨b250_ok, by decide +kernel, b251_ok⟩
theorem bt245_ok : bt245.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt243_ok, by decide +kernel, bt244_ok⟩
theorem bt246_ok : bt246.All (ok 16 B (List.range 16) (keys 16)) := ⟨b252_ok, by decide +kernel, b253_ok⟩
theorem bt247_ok : bt247.All (ok 16 B (List.range 16) (keys 16)) := ⟨b254_ok, by decide +kernel, b255_ok⟩
theorem bt248_ok : bt248.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt246_ok, by decide +kernel, bt247_ok⟩
theorem bt249_ok : bt249.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt245_ok, by decide +kernel, bt248_ok⟩
theorem bt250_ok : bt250.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt242_ok, by decide +kernel, bt249_ok⟩
theorem bt251_ok : bt251.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt235_ok, by decide +kernel, bt250_ok⟩
theorem bt252_ok : bt252.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt220_ok, by decide +kernel, bt251_ok⟩
theorem bt253_ok : bt253.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt189_ok, by decide +kernel, bt252_ok⟩

end SmallThreeColours.Order16
