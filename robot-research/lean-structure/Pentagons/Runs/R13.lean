import Pentagons.BoxCheck

/-! Written by num/runs.py from num/cert.cpp; nothing here is trusted: the kernel checks every box. -/

namespace Pentagons.Box

/-- 28 boxes. -/
theorem run_43_10 : go 40 0x1327264f2664cf 44032 45056 10240 11264 = some 0 := by decide +kernel

/-- 28 boxes. -/
theorem run_43_11 : go 40 0x1327264f2664cf 44032 45056 11264 12288 = some 0 := by decide +kernel

/-- 28 boxes. -/
theorem run_43_12 : go 40 0x1327264f2664cf 44032 45056 12288 13312 = some 0 := by decide +kernel

/-- 27 boxes. -/
theorem run_41_30 : go 40 0x04c9c993c9994f 41984 43008 30720 31744 = some 0 := by decide +kernel

/-- 26 boxes. -/
theorem run_43_9 : go 40 0x1327264f2664f 44032 45056 9216 10240 = some 0 := by decide +kernel

/-- 25 boxes. -/
theorem run_39_34 : go 40 0x04c9c9972664f 39936 40960 34816 35840 = some 0 := by decide +kernel

/-- 25 boxes. -/
theorem run_42_26 : go 40 0x04c9c993ca64f 43008 44032 26624 27648 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_40_32 : go 40 0x1327265ca64f 40960 41984 32768 33792 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_42_19 : go 40 0x1327264f264f 43008 44032 19456 20480 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_42_20 : go 40 0x1327264f264f 43008 44032 20480 21504 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_43_4 : go 40 0x1327264f264f 44032 45056 4096 5120 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_43_5 : go 40 0x1327264f264f 44032 45056 5120 6144 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_43_6 : go 40 0x1327264f264f 44032 45056 6144 7168 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_43_7 : go 40 0x1327264f264f 44032 45056 7168 8192 = some 0 := by decide +kernel

/-- 24 boxes. -/
theorem run_43_8 : go 40 0x1327264f264f 44032 45056 8192 9216 = some 0 := by decide +kernel

/-- 23 boxes. -/
theorem run_43_3 : go 40 0x04c9c997264f 44032 45056 3072 4096 = some 0 := by decide +kernel

/-- 22 boxes. -/
theorem run_41_29 : go 40 0x1327267264f 41984 43008 29696 30720 = some 0 := by decide +kernel

/-- 22 boxes. -/
theorem run_42_21 : go 40 0x13193c664cf 43008 44032 21504 22528 = some 0 := by decide +kernel

/-- 22 boxes. -/
theorem run_42_25 : go 40 0x1327267264f 43008 44032 25600 26624 = some 0 := by decide +kernel

/-- 21 boxes. -/
theorem run_37_37 : go 40 0x04d39327b94f 37888 38912 37888 38912 = some 0 := by decide +kernel

/-- 20 boxes. -/
theorem run_38_35 : go 40 0x132ca7264f 38912 39936 35840 36864 = some 0 := by decide +kernel

/-- 20 boxes. -/
theorem run_42_17 : go 40 0x133267264f 43008 44032 17408 18432 = some 0 := by decide +kernel

/-- 20 boxes. -/
theorem run_42_18 : go 40 0x133267264f 43008 44032 18432 19456 = some 0 := by decide +kernel

/-- 20 boxes. -/
theorem run_43_0 : go 40 0x133267264f 44032 45056 0 1024 = some 0 := by decide +kernel

/-- 20 boxes. -/
theorem run_43_1 : go 40 0x133267264f 44032 45056 1024 2048 = some 0 := by decide +kernel

/-- 20 boxes. -/
theorem run_43_2 : go 40 0x133267264f 44032 45056 2048 3072 = some 0 := by decide +kernel

/-- 19 boxes. -/
theorem run_42_24 : go 40 0x04cca7264f 43008 44032 24576 25600 = some 0 := by decide +kernel

/-- 18 boxes. -/
theorem run_40_31 : go 40 0x13327264f 40960 41984 31744 32768 = some 0 := by decide +kernel

/-- 18 boxes. -/
theorem run_41_28 : go 40 0x13327264f 41984 43008 28672 29696 = some 0 := by decide +kernel

/-- 18 boxes. -/
theorem run_42_16 : go 40 0x13327264f 43008 44032 16384 17408 = some 0 := by decide +kernel

/-- 17 boxes. -/
theorem run_37_36 : go 40 0x05327264f 37888 38912 36864 37888 = some 0 := by decide +kernel

/-- 17 boxes. -/
theorem run_39_33 : go 40 0x05327264f 39936 40960 33792 34816 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_37_35 : go 40 0x1327264f 37888 38912 35840 36864 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_38_33 : go 40 0x1327264f 38912 39936 33792 34816 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_38_34 : go 40 0x1327264f 38912 39936 34816 35840 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_39_32 : go 40 0x1327264f 39936 40960 32768 33792 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_40_29 : go 40 0x1327264f 40960 41984 29696 30720 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_40_30 : go 40 0x1327264f 40960 41984 30720 31744 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_41_20 : go 40 0x1327264f 41984 43008 20480 21504 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_41_21 : go 40 0x1327264f 41984 43008 21504 22528 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_41_27 : go 40 0x1327264f 41984 43008 27648 28672 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_42_13 : go 40 0x1327264f 43008 44032 13312 14336 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_42_14 : go 40 0x1327264f 43008 44032 14336 15360 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_42_15 : go 40 0x1327264f 43008 44032 15360 16384 = some 0 := by decide +kernel

/-- 16 boxes. -/
theorem run_42_23 : go 40 0x1327264f 43008 44032 23552 24576 = some 0 := by decide +kernel

/-- 15 boxes. -/
theorem run_37_34 : go 40 0x04c9c997 37888 38912 34816 35840 = some 0 := by decide +kernel

/-- 15 boxes. -/
theorem run_39_31 : go 40 0x04c9c997 39936 40960 31744 32768 = some 0 := by decide +kernel

/-- 15 boxes. -/
theorem run_41_26 : go 40 0x04c9c997 41984 43008 26624 27648 = some 0 := by decide +kernel

/-- 15 boxes. -/
theorem run_42_12 : go 40 0x04c9c997 43008 44032 12288 13312 = some 0 := by decide +kernel

/-- 15 boxes. -/
theorem run_42_22 : go 40 0x04c9c997 43008 44032 22528 23552 = some 0 := by decide +kernel

/-- 14 boxes. -/
theorem run_36_35 : go 40 0x1327267 36864 37888 35840 36864 = some 0 := by decide +kernel

/-- 14 boxes. -/
theorem run_41_19 : go 40 0x1327297 41984 43008 19456 20480 = some 0 := by decide +kernel

/-- 14 boxes. -/
theorem run_41_22 : go 40 0x127264f 41984 43008 22528 23552 = some 0 := by decide +kernel

/-- 14 boxes. -/
theorem run_42_10 : go 40 0x1327297 43008 44032 10240 11264 = some 0 := by decide +kernel

/-- 14 boxes. -/
theorem run_42_11 : go 40 0x1327297 43008 44032 11264 12288 = some 0 := by decide +kernel

/-- 13 boxes. -/
theorem run_36_36 : go 40 0x132764f 36864 37888 36864 37888 = some 0 := by decide +kernel

/-- 13 boxes. -/
theorem run_40_28 : go 40 0x04c9ca7 40960 41984 28672 29696 = some 0 := by decide +kernel

/-- 13 boxes. -/
theorem run_41_18 : go 40 0x04c9ca7 41984 43008 18432 19456 = some 0 := by decide +kernel

/-- 13 boxes. -/
theorem run_41_25 : go 40 0x04c9ca7 41984 43008 25600 26624 = some 0 := by decide +kernel

/-- 12 boxes. -/
theorem run_38_32 : go 40 0x132ca7 38912 39936 32768 33792 = some 0 := by decide +kernel

/-- 12 boxes. -/
theorem run_41_17 : go 40 0x132727 41984 43008 17408 18432 = some 0 := by decide +kernel

/-- 12 boxes. -/
theorem run_42_6 : go 40 0x132727 43008 44032 6144 7168 = some 0 := by decide +kernel

/-- 12 boxes. -/
theorem run_42_7 : go 40 0x132727 43008 44032 7168 8192 = some 0 := by decide +kernel

/-- 12 boxes. -/
theorem run_42_8 : go 40 0x132727 43008 44032 8192 9216 = some 0 := by decide +kernel

/-- 12 boxes. -/
theorem run_42_9 : go 40 0x132727 43008 44032 9216 10240 = some 0 := by decide +kernel

/-- 11 boxes. -/
theorem run_39_30 : go 40 0x04cb27 39936 40960 30720 31744 = some 0 := by decide +kernel

/-- 11 boxes. -/
theorem run_40_22 : go 40 0x04cb27 40960 41984 22528 23552 = some 0 := by decide +kernel

/-- 11 boxes. -/
theorem run_41_24 : go 40 0x04cb27 41984 43008 24576 25600 = some 0 := by decide +kernel

/-- 11 boxes. -/
theorem run_45_45 : go 40 0x0749a7f 46080 47104 46080 47104 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_40_23 : go 40 0x12727 40960 41984 23552 24576 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_40_27 : go 40 0x14b27 40960 41984 27648 28672 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_41_15 : go 40 0x14b27 41984 43008 15360 16384 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_41_16 : go 40 0x14b27 41984 43008 16384 17408 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_42_1 : go 40 0x14b27 43008 44032 1024 2048 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_42_2 : go 40 0x14b27 43008 44032 2048 3072 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_42_3 : go 40 0x14b27 43008 44032 3072 4096 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_42_4 : go 40 0x14b27 43008 44032 4096 5120 = some 0 := by decide +kernel

/-- 10 boxes. -/
theorem run_42_5 : go 40 0x14b27 43008 44032 5120 6144 = some 0 := by decide +kernel

/-- 9 boxes. -/
theorem run_36_34 : go 40 0x05327 36864 37888 34816 35840 = some 0 := by decide +kernel

/-- 9 boxes. -/
theorem run_37_33 : go 40 0x05327 37888 38912 33792 34816 = some 0 := by decide +kernel

/-- 9 boxes. -/
theorem run_40_21 : go 40 0x05327 40960 41984 21504 22528 = some 0 := by decide +kernel

/-- 9 boxes. -/
theorem run_41_23 : go 40 0x05327 41984 43008 23552 24576 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_35_34 : go 40 0x1327 35840 36864 34816 35840 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_36_33 : go 40 0x1327 36864 37888 33792 34816 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_37_32 : go 40 0x1327 37888 38912 32768 33792 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_38_24 : go 40 0x1327 38912 39936 24576 25600 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_38_30 : go 40 0x1327 38912 39936 30720 31744 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_38_31 : go 40 0x1327 38912 39936 31744 32768 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_39_20 : go 40 0x1327 39936 40960 20480 21504 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_39_21 : go 40 0x1327 39936 40960 21504 22528 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_39_22 : go 40 0x1327 39936 40960 22528 23552 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_39_23 : go 40 0x1327 39936 40960 23552 24576 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_39_28 : go 40 0x1327 39936 40960 28672 29696 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_39_29 : go 40 0x1327 39936 40960 29696 30720 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_14 : go 40 0x1327 40960 41984 14336 15360 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_15 : go 40 0x1327 40960 41984 15360 16384 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_16 : go 40 0x1327 40960 41984 16384 17408 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_17 : go 40 0x1327 40960 41984 17408 18432 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_18 : go 40 0x1327 40960 41984 18432 19456 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_19 : go 40 0x1327 40960 41984 19456 20480 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_20 : go 40 0x1327 40960 41984 20480 21504 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_25 : go 40 0x1327 40960 41984 25600 26624 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_40_26 : go 40 0x1327 40960 41984 26624 27648 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_3 : go 40 0x1327 41984 43008 3072 4096 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_4 : go 40 0x1327 41984 43008 4096 5120 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_5 : go 40 0x1327 41984 43008 5120 6144 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_6 : go 40 0x1327 41984 43008 6144 7168 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_7 : go 40 0x1327 41984 43008 7168 8192 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_8 : go 40 0x1327 41984 43008 8192 9216 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_9 : go 40 0x1327 41984 43008 9216 10240 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_10 : go 40 0x1327 41984 43008 10240 11264 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_11 : go 40 0x1327 41984 43008 11264 12288 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_12 : go 40 0x1327 41984 43008 12288 13312 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_13 : go 40 0x1327 41984 43008 13312 14336 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_41_14 : go 40 0x1327 41984 43008 14336 15360 = some 0 := by decide +kernel

/-- 8 boxes. -/
theorem run_42_0 : go 40 0x1327 43008 44032 0 1024 = some 0 := by decide +kernel

/-- 7 boxes. -/
theorem run_35_35 : go 40 0x09a7 35840 36864 35840 36864 = some 0 := by decide +kernel

/-- 7 boxes. -/
theorem run_37_31 : go 40 0x04cb 37888 38912 31744 32768 = some 0 := by decide +kernel

/-- 7 boxes. -/
theorem run_38_25 : go 40 0x0327 38912 39936 25600 26624 = some 0 := by decide +kernel

/-- 7 boxes. -/
theorem run_39_24 : go 40 0x0327 39936 40960 24576 25600 = some 0 := by decide +kernel

/-- 7 boxes. -/
theorem run_39_27 : go 40 0x04cb 39936 40960 27648 28672 = some 0 := by decide +kernel

/-- 7 boxes. -/
theorem run_41_2 : go 40 0x04cb 41984 43008 2048 3072 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_36_32 : go 40 0x133 36864 37888 32768 33792 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_37_26 : go 40 0x0cb 37888 38912 26624 27648 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_38_22 : go 40 0x133 38912 39936 22528 23552 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_38_23 : go 40 0x133 38912 39936 23552 24576 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_38_29 : go 40 0x133 38912 39936 29696 30720 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_39_18 : go 40 0x133 39936 40960 18432 19456 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_39_19 : go 40 0x133 39936 40960 19456 20480 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_40_10 : go 40 0x133 40960 41984 10240 11264 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_40_11 : go 40 0x133 40960 41984 11264 12288 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_40_12 : go 40 0x133 40960 41984 12288 13312 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_40_13 : go 40 0x133 40960 41984 13312 14336 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_40_24 : go 40 0x133 40960 41984 24576 25600 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_41_0 : go 40 0x133 41984 43008 0 1024 = some 0 := by decide +kernel

/-- 6 boxes. -/
theorem run_41_1 : go 40 0x133 41984 43008 1024 2048 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_34_34 : go 40 0x053 34816 35840 34816 35840 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_35_33 : go 40 0x053 35840 36864 33792 34816 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_37_25 : go 40 0x053 37888 38912 25600 26624 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_37_30 : go 40 0x053 37888 38912 30720 31744 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_39_17 : go 40 0x053 39936 40960 17408 18432 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_39_26 : go 40 0x053 39936 40960 26624 27648 = some 0 := by decide +kernel

/-- 5 boxes. -/
theorem run_40_9 : go 40 0x053 40960 41984 9216 10240 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_30_30 : go 40 0x13 30720 31744 30720 31744 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_31_29 : go 40 0x13 31744 32768 29696 30720 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_31_30 : go 40 0x13 31744 32768 30720 31744 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_31_31 : go 40 0x13 31744 32768 31744 32768 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_32_28 : go 40 0x13 32768 33792 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_32_29 : go 40 0x13 32768 33792 29696 30720 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_32_30 : go 40 0x13 32768 33792 30720 31744 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_32_31 : go 40 0x13 32768 33792 31744 32768 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_26 : go 40 0x13 33792 34816 26624 27648 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_27 : go 40 0x13 33792 34816 27648 28672 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_28 : go 40 0x13 33792 34816 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_29 : go 40 0x13 33792 34816 29696 30720 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_30 : go 40 0x13 33792 34816 30720 31744 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_32 : go 40 0x13 33792 34816 32768 33792 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_33_33 : go 40 0x13 33792 34816 33792 34816 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_25 : go 40 0x13 34816 35840 25600 26624 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_26 : go 40 0x13 34816 35840 26624 27648 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_27 : go 40 0x13 34816 35840 27648 28672 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_28 : go 40 0x13 34816 35840 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_29 : go 40 0x13 34816 35840 29696 30720 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_31 : go 40 0x13 34816 35840 31744 32768 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_32 : go 40 0x13 34816 35840 32768 33792 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_34_33 : go 40 0x13 34816 35840 33792 34816 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_22 : go 40 0x13 35840 36864 22528 23552 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_23 : go 40 0x13 35840 36864 23552 24576 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_24 : go 40 0x13 35840 36864 24576 25600 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_25 : go 40 0x13 35840 36864 25600 26624 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_26 : go 40 0x13 35840 36864 26624 27648 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_27 : go 40 0x13 35840 36864 27648 28672 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_28 : go 40 0x13 35840 36864 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_30 : go 40 0x13 35840 36864 30720 31744 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_31 : go 40 0x13 35840 36864 31744 32768 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_35_32 : go 40 0x13 35840 36864 32768 33792 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_20 : go 40 0x13 36864 37888 20480 21504 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_21 : go 40 0x13 36864 37888 21504 22528 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_22 : go 40 0x13 36864 37888 22528 23552 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_23 : go 40 0x13 36864 37888 23552 24576 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_24 : go 40 0x13 36864 37888 24576 25600 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_25 : go 40 0x13 36864 37888 25600 26624 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_26 : go 40 0x13 36864 37888 26624 27648 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_27 : go 40 0x13 36864 37888 27648 28672 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_28 : go 40 0x13 36864 37888 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_29 : go 40 0x13 36864 37888 29696 30720 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_30 : go 40 0x13 36864 37888 30720 31744 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_36_31 : go 40 0x13 36864 37888 31744 32768 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_17 : go 40 0x13 37888 38912 17408 18432 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_18 : go 40 0x13 37888 38912 18432 19456 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_19 : go 40 0x13 37888 38912 19456 20480 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_20 : go 40 0x13 37888 38912 20480 21504 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_21 : go 40 0x13 37888 38912 21504 22528 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_22 : go 40 0x13 37888 38912 22528 23552 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_23 : go 40 0x13 37888 38912 23552 24576 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_24 : go 40 0x13 37888 38912 24576 25600 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_27 : go 40 0x13 37888 38912 27648 28672 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_28 : go 40 0x13 37888 38912 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_37_29 : go 40 0x13 37888 38912 29696 30720 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_12 : go 40 0x13 38912 39936 12288 13312 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_13 : go 40 0x13 38912 39936 13312 14336 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_14 : go 40 0x13 38912 39936 14336 15360 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_15 : go 40 0x13 38912 39936 15360 16384 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_16 : go 40 0x13 38912 39936 16384 17408 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_17 : go 40 0x13 38912 39936 17408 18432 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_18 : go 40 0x13 38912 39936 18432 19456 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_19 : go 40 0x13 38912 39936 19456 20480 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_20 : go 40 0x13 38912 39936 20480 21504 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_21 : go 40 0x13 38912 39936 21504 22528 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_26 : go 40 0x13 38912 39936 26624 27648 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_27 : go 40 0x13 38912 39936 27648 28672 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_38_28 : go 40 0x13 38912 39936 28672 29696 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_5 : go 40 0x13 39936 40960 5120 6144 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_6 : go 40 0x13 39936 40960 6144 7168 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_7 : go 40 0x13 39936 40960 7168 8192 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_8 : go 40 0x13 39936 40960 8192 9216 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_9 : go 40 0x13 39936 40960 9216 10240 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_10 : go 40 0x13 39936 40960 10240 11264 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_11 : go 40 0x13 39936 40960 11264 12288 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_12 : go 40 0x13 39936 40960 12288 13312 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_13 : go 40 0x13 39936 40960 13312 14336 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_14 : go 40 0x13 39936 40960 14336 15360 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_15 : go 40 0x13 39936 40960 15360 16384 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_16 : go 40 0x13 39936 40960 16384 17408 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_39_25 : go 40 0x13 39936 40960 25600 26624 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_0 : go 40 0x13 40960 41984 0 1024 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_1 : go 40 0x13 40960 41984 1024 2048 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_2 : go 40 0x13 40960 41984 2048 3072 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_3 : go 40 0x13 40960 41984 3072 4096 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_4 : go 40 0x13 40960 41984 4096 5120 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_5 : go 40 0x13 40960 41984 5120 6144 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_6 : go 40 0x13 40960 41984 6144 7168 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_7 : go 40 0x13 40960 41984 7168 8192 = some 0 := by decide +kernel

/-- 4 boxes. -/
theorem run_40_8 : go 40 0x13 40960 41984 8192 9216 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_30_29 : go 40 0x05 30720 31744 29696 30720 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_31_28 : go 40 0x05 31744 32768 28672 29696 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_32_27 : go 40 0x05 32768 33792 27648 28672 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_33_25 : go 40 0x05 33792 34816 25600 26624 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_34_24 : go 40 0x05 34816 35840 24576 25600 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_34_30 : go 40 0x05 34816 35840 30720 31744 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_35_21 : go 40 0x05 35840 36864 21504 22528 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_35_29 : go 40 0x05 35840 36864 29696 30720 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_36_18 : go 40 0x05 36864 37888 18432 19456 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_36_19 : go 40 0x05 36864 37888 19456 20480 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_37_15 : go 40 0x05 37888 38912 15360 16384 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_37_16 : go 40 0x05 37888 38912 16384 17408 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_38_9 : go 40 0x05 38912 39936 9216 10240 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_38_10 : go 40 0x05 38912 39936 10240 11264 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_38_11 : go 40 0x05 38912 39936 11264 12288 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_39_0 : go 40 0x05 39936 40960 0 1024 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_39_1 : go 40 0x05 39936 40960 1024 2048 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_39_2 : go 40 0x05 39936 40960 2048 3072 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_39_3 : go 40 0x05 39936 40960 3072 4096 = some 0 := by decide +kernel

/-- 3 boxes. -/
theorem run_39_4 : go 40 0x05 39936 40960 4096 5120 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_27_27 : go 40 0x1 27648 28672 27648 28672 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_28_26 : go 40 0x1 28672 29696 26624 27648 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_28_27 : go 40 0x1 28672 29696 27648 28672 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_28_28 : go 40 0x1 28672 29696 28672 29696 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_29_25 : go 40 0x1 29696 30720 25600 26624 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_29_26 : go 40 0x1 29696 30720 26624 27648 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_29_27 : go 40 0x1 29696 30720 27648 28672 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_29_28 : go 40 0x1 29696 30720 28672 29696 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_29_29 : go 40 0x1 29696 30720 29696 30720 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_30_23 : go 40 0x1 30720 31744 23552 24576 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_30_24 : go 40 0x1 30720 31744 24576 25600 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_30_25 : go 40 0x1 30720 31744 25600 26624 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_30_26 : go 40 0x1 30720 31744 26624 27648 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_30_27 : go 40 0x1 30720 31744 27648 28672 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_30_28 : go 40 0x1 30720 31744 28672 29696 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_21 : go 40 0x1 31744 32768 21504 22528 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_22 : go 40 0x1 31744 32768 22528 23552 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_23 : go 40 0x1 31744 32768 23552 24576 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_24 : go 40 0x1 31744 32768 24576 25600 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_25 : go 40 0x1 31744 32768 25600 26624 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_26 : go 40 0x1 31744 32768 26624 27648 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_31_27 : go 40 0x1 31744 32768 27648 28672 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_19 : go 40 0x1 32768 33792 19456 20480 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_20 : go 40 0x1 32768 33792 20480 21504 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_21 : go 40 0x1 32768 33792 21504 22528 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_22 : go 40 0x1 32768 33792 22528 23552 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_23 : go 40 0x1 32768 33792 23552 24576 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_24 : go 40 0x1 32768 33792 24576 25600 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_25 : go 40 0x1 32768 33792 25600 26624 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_26 : go 40 0x1 32768 33792 26624 27648 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_32_32 : go 40 0x1 32768 33792 32768 33792 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_17 : go 40 0x1 33792 34816 17408 18432 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_18 : go 40 0x1 33792 34816 18432 19456 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_19 : go 40 0x1 33792 34816 19456 20480 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_20 : go 40 0x1 33792 34816 20480 21504 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_21 : go 40 0x1 33792 34816 21504 22528 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_22 : go 40 0x1 33792 34816 22528 23552 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_23 : go 40 0x1 33792 34816 23552 24576 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_24 : go 40 0x1 33792 34816 24576 25600 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_33_31 : go 40 0x1 33792 34816 31744 32768 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_13 : go 40 0x1 34816 35840 13312 14336 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_14 : go 40 0x1 34816 35840 14336 15360 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_15 : go 40 0x1 34816 35840 15360 16384 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_16 : go 40 0x1 34816 35840 16384 17408 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_17 : go 40 0x1 34816 35840 17408 18432 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_18 : go 40 0x1 34816 35840 18432 19456 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_19 : go 40 0x1 34816 35840 19456 20480 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_20 : go 40 0x1 34816 35840 20480 21504 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_21 : go 40 0x1 34816 35840 21504 22528 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_22 : go 40 0x1 34816 35840 22528 23552 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_34_23 : go 40 0x1 34816 35840 23552 24576 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_8 : go 40 0x1 35840 36864 8192 9216 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_9 : go 40 0x1 35840 36864 9216 10240 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_10 : go 40 0x1 35840 36864 10240 11264 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_11 : go 40 0x1 35840 36864 11264 12288 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_12 : go 40 0x1 35840 36864 12288 13312 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_13 : go 40 0x1 35840 36864 13312 14336 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_14 : go 40 0x1 35840 36864 14336 15360 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_15 : go 40 0x1 35840 36864 15360 16384 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_16 : go 40 0x1 35840 36864 16384 17408 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_17 : go 40 0x1 35840 36864 17408 18432 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_18 : go 40 0x1 35840 36864 18432 19456 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_19 : go 40 0x1 35840 36864 19456 20480 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_35_20 : go 40 0x1 35840 36864 20480 21504 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_0 : go 40 0x1 36864 37888 0 1024 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_1 : go 40 0x1 36864 37888 1024 2048 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_2 : go 40 0x1 36864 37888 2048 3072 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_3 : go 40 0x1 36864 37888 3072 4096 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_4 : go 40 0x1 36864 37888 4096 5120 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_5 : go 40 0x1 36864 37888 5120 6144 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_6 : go 40 0x1 36864 37888 6144 7168 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_7 : go 40 0x1 36864 37888 7168 8192 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_8 : go 40 0x1 36864 37888 8192 9216 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_9 : go 40 0x1 36864 37888 9216 10240 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_10 : go 40 0x1 36864 37888 10240 11264 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_11 : go 40 0x1 36864 37888 11264 12288 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_12 : go 40 0x1 36864 37888 12288 13312 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_13 : go 40 0x1 36864 37888 13312 14336 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_14 : go 40 0x1 36864 37888 14336 15360 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_15 : go 40 0x1 36864 37888 15360 16384 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_16 : go 40 0x1 36864 37888 16384 17408 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_36_17 : go 40 0x1 36864 37888 17408 18432 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_0 : go 40 0x1 37888 38912 0 1024 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_1 : go 40 0x1 37888 38912 1024 2048 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_2 : go 40 0x1 37888 38912 2048 3072 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_3 : go 40 0x1 37888 38912 3072 4096 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_4 : go 40 0x1 37888 38912 4096 5120 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_5 : go 40 0x1 37888 38912 5120 6144 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_6 : go 40 0x1 37888 38912 6144 7168 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_7 : go 40 0x1 37888 38912 7168 8192 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_8 : go 40 0x1 37888 38912 8192 9216 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_9 : go 40 0x1 37888 38912 9216 10240 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_10 : go 40 0x1 37888 38912 10240 11264 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_11 : go 40 0x1 37888 38912 11264 12288 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_12 : go 40 0x1 37888 38912 12288 13312 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_13 : go 40 0x1 37888 38912 13312 14336 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_37_14 : go 40 0x1 37888 38912 14336 15360 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_0 : go 40 0x1 38912 39936 0 1024 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_1 : go 40 0x1 38912 39936 1024 2048 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_2 : go 40 0x1 38912 39936 2048 3072 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_3 : go 40 0x1 38912 39936 3072 4096 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_4 : go 40 0x1 38912 39936 4096 5120 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_5 : go 40 0x1 38912 39936 5120 6144 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_6 : go 40 0x1 38912 39936 6144 7168 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_7 : go 40 0x1 38912 39936 7168 8192 = some 0 := by decide +kernel

/-- 2 boxes. -/
theorem run_38_8 : go 40 0x1 38912 39936 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_0_0 : go 40 0x0 0 1024 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_1_0 : go 40 0x0 1024 2048 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_1_1 : go 40 0x0 1024 2048 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_2_0 : go 40 0x0 2048 3072 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_2_1 : go 40 0x0 2048 3072 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_2_2 : go 40 0x0 2048 3072 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_3_0 : go 40 0x0 3072 4096 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_3_1 : go 40 0x0 3072 4096 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_3_2 : go 40 0x0 3072 4096 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_3_3 : go 40 0x0 3072 4096 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_4_0 : go 40 0x0 4096 5120 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_4_1 : go 40 0x0 4096 5120 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_4_2 : go 40 0x0 4096 5120 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_4_3 : go 40 0x0 4096 5120 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_4_4 : go 40 0x0 4096 5120 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_5_0 : go 40 0x0 5120 6144 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_5_1 : go 40 0x0 5120 6144 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_5_2 : go 40 0x0 5120 6144 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_5_3 : go 40 0x0 5120 6144 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_5_4 : go 40 0x0 5120 6144 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_5_5 : go 40 0x0 5120 6144 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_0 : go 40 0x0 6144 7168 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_1 : go 40 0x0 6144 7168 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_2 : go 40 0x0 6144 7168 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_3 : go 40 0x0 6144 7168 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_4 : go 40 0x0 6144 7168 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_5 : go 40 0x0 6144 7168 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_6_6 : go 40 0x0 6144 7168 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_0 : go 40 0x0 7168 8192 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_1 : go 40 0x0 7168 8192 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_2 : go 40 0x0 7168 8192 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_3 : go 40 0x0 7168 8192 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_4 : go 40 0x0 7168 8192 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_5 : go 40 0x0 7168 8192 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_6 : go 40 0x0 7168 8192 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_7_7 : go 40 0x0 7168 8192 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_0 : go 40 0x0 8192 9216 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_1 : go 40 0x0 8192 9216 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_2 : go 40 0x0 8192 9216 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_3 : go 40 0x0 8192 9216 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_4 : go 40 0x0 8192 9216 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_5 : go 40 0x0 8192 9216 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_6 : go 40 0x0 8192 9216 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_7 : go 40 0x0 8192 9216 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_8_8 : go 40 0x0 8192 9216 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_0 : go 40 0x0 9216 10240 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_1 : go 40 0x0 9216 10240 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_2 : go 40 0x0 9216 10240 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_3 : go 40 0x0 9216 10240 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_4 : go 40 0x0 9216 10240 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_5 : go 40 0x0 9216 10240 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_6 : go 40 0x0 9216 10240 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_7 : go 40 0x0 9216 10240 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_8 : go 40 0x0 9216 10240 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_9_9 : go 40 0x0 9216 10240 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_0 : go 40 0x0 10240 11264 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_1 : go 40 0x0 10240 11264 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_2 : go 40 0x0 10240 11264 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_3 : go 40 0x0 10240 11264 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_4 : go 40 0x0 10240 11264 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_5 : go 40 0x0 10240 11264 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_6 : go 40 0x0 10240 11264 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_7 : go 40 0x0 10240 11264 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_8 : go 40 0x0 10240 11264 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_9 : go 40 0x0 10240 11264 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_10_10 : go 40 0x0 10240 11264 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_0 : go 40 0x0 11264 12288 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_1 : go 40 0x0 11264 12288 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_2 : go 40 0x0 11264 12288 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_3 : go 40 0x0 11264 12288 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_4 : go 40 0x0 11264 12288 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_5 : go 40 0x0 11264 12288 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_6 : go 40 0x0 11264 12288 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_7 : go 40 0x0 11264 12288 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_8 : go 40 0x0 11264 12288 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_9 : go 40 0x0 11264 12288 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_10 : go 40 0x0 11264 12288 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_11_11 : go 40 0x0 11264 12288 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_0 : go 40 0x0 12288 13312 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_1 : go 40 0x0 12288 13312 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_2 : go 40 0x0 12288 13312 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_3 : go 40 0x0 12288 13312 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_4 : go 40 0x0 12288 13312 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_5 : go 40 0x0 12288 13312 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_6 : go 40 0x0 12288 13312 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_7 : go 40 0x0 12288 13312 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_8 : go 40 0x0 12288 13312 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_9 : go 40 0x0 12288 13312 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_10 : go 40 0x0 12288 13312 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_11 : go 40 0x0 12288 13312 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_12_12 : go 40 0x0 12288 13312 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_0 : go 40 0x0 13312 14336 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_1 : go 40 0x0 13312 14336 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_2 : go 40 0x0 13312 14336 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_3 : go 40 0x0 13312 14336 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_4 : go 40 0x0 13312 14336 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_5 : go 40 0x0 13312 14336 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_6 : go 40 0x0 13312 14336 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_7 : go 40 0x0 13312 14336 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_8 : go 40 0x0 13312 14336 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_9 : go 40 0x0 13312 14336 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_10 : go 40 0x0 13312 14336 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_11 : go 40 0x0 13312 14336 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_12 : go 40 0x0 13312 14336 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_13_13 : go 40 0x0 13312 14336 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_0 : go 40 0x0 14336 15360 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_1 : go 40 0x0 14336 15360 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_2 : go 40 0x0 14336 15360 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_3 : go 40 0x0 14336 15360 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_4 : go 40 0x0 14336 15360 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_5 : go 40 0x0 14336 15360 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_6 : go 40 0x0 14336 15360 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_7 : go 40 0x0 14336 15360 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_8 : go 40 0x0 14336 15360 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_9 : go 40 0x0 14336 15360 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_10 : go 40 0x0 14336 15360 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_11 : go 40 0x0 14336 15360 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_12 : go 40 0x0 14336 15360 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_13 : go 40 0x0 14336 15360 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_14_14 : go 40 0x0 14336 15360 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_0 : go 40 0x0 15360 16384 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_1 : go 40 0x0 15360 16384 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_2 : go 40 0x0 15360 16384 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_3 : go 40 0x0 15360 16384 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_4 : go 40 0x0 15360 16384 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_5 : go 40 0x0 15360 16384 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_6 : go 40 0x0 15360 16384 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_7 : go 40 0x0 15360 16384 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_8 : go 40 0x0 15360 16384 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_9 : go 40 0x0 15360 16384 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_10 : go 40 0x0 15360 16384 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_11 : go 40 0x0 15360 16384 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_12 : go 40 0x0 15360 16384 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_13 : go 40 0x0 15360 16384 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_14 : go 40 0x0 15360 16384 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_15_15 : go 40 0x0 15360 16384 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_0 : go 40 0x0 16384 17408 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_1 : go 40 0x0 16384 17408 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_2 : go 40 0x0 16384 17408 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_3 : go 40 0x0 16384 17408 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_4 : go 40 0x0 16384 17408 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_5 : go 40 0x0 16384 17408 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_6 : go 40 0x0 16384 17408 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_7 : go 40 0x0 16384 17408 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_8 : go 40 0x0 16384 17408 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_9 : go 40 0x0 16384 17408 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_10 : go 40 0x0 16384 17408 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_11 : go 40 0x0 16384 17408 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_12 : go 40 0x0 16384 17408 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_13 : go 40 0x0 16384 17408 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_14 : go 40 0x0 16384 17408 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_15 : go 40 0x0 16384 17408 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_16_16 : go 40 0x0 16384 17408 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_0 : go 40 0x0 17408 18432 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_1 : go 40 0x0 17408 18432 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_2 : go 40 0x0 17408 18432 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_3 : go 40 0x0 17408 18432 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_4 : go 40 0x0 17408 18432 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_5 : go 40 0x0 17408 18432 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_6 : go 40 0x0 17408 18432 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_7 : go 40 0x0 17408 18432 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_8 : go 40 0x0 17408 18432 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_9 : go 40 0x0 17408 18432 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_10 : go 40 0x0 17408 18432 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_11 : go 40 0x0 17408 18432 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_12 : go 40 0x0 17408 18432 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_13 : go 40 0x0 17408 18432 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_14 : go 40 0x0 17408 18432 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_15 : go 40 0x0 17408 18432 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_16 : go 40 0x0 17408 18432 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_17_17 : go 40 0x0 17408 18432 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_0 : go 40 0x0 18432 19456 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_1 : go 40 0x0 18432 19456 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_2 : go 40 0x0 18432 19456 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_3 : go 40 0x0 18432 19456 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_4 : go 40 0x0 18432 19456 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_5 : go 40 0x0 18432 19456 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_6 : go 40 0x0 18432 19456 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_7 : go 40 0x0 18432 19456 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_8 : go 40 0x0 18432 19456 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_9 : go 40 0x0 18432 19456 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_10 : go 40 0x0 18432 19456 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_11 : go 40 0x0 18432 19456 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_12 : go 40 0x0 18432 19456 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_13 : go 40 0x0 18432 19456 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_14 : go 40 0x0 18432 19456 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_15 : go 40 0x0 18432 19456 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_16 : go 40 0x0 18432 19456 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_17 : go 40 0x0 18432 19456 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_18_18 : go 40 0x0 18432 19456 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_0 : go 40 0x0 19456 20480 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_1 : go 40 0x0 19456 20480 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_2 : go 40 0x0 19456 20480 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_3 : go 40 0x0 19456 20480 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_4 : go 40 0x0 19456 20480 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_5 : go 40 0x0 19456 20480 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_6 : go 40 0x0 19456 20480 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_7 : go 40 0x0 19456 20480 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_8 : go 40 0x0 19456 20480 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_9 : go 40 0x0 19456 20480 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_10 : go 40 0x0 19456 20480 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_11 : go 40 0x0 19456 20480 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_12 : go 40 0x0 19456 20480 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_13 : go 40 0x0 19456 20480 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_14 : go 40 0x0 19456 20480 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_15 : go 40 0x0 19456 20480 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_16 : go 40 0x0 19456 20480 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_17 : go 40 0x0 19456 20480 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_18 : go 40 0x0 19456 20480 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_19_19 : go 40 0x0 19456 20480 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_0 : go 40 0x0 20480 21504 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_1 : go 40 0x0 20480 21504 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_2 : go 40 0x0 20480 21504 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_3 : go 40 0x0 20480 21504 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_4 : go 40 0x0 20480 21504 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_5 : go 40 0x0 20480 21504 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_6 : go 40 0x0 20480 21504 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_7 : go 40 0x0 20480 21504 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_8 : go 40 0x0 20480 21504 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_9 : go 40 0x0 20480 21504 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_10 : go 40 0x0 20480 21504 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_11 : go 40 0x0 20480 21504 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_12 : go 40 0x0 20480 21504 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_13 : go 40 0x0 20480 21504 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_14 : go 40 0x0 20480 21504 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_15 : go 40 0x0 20480 21504 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_16 : go 40 0x0 20480 21504 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_17 : go 40 0x0 20480 21504 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_18 : go 40 0x0 20480 21504 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_19 : go 40 0x0 20480 21504 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_20_20 : go 40 0x0 20480 21504 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_0 : go 40 0x0 21504 22528 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_1 : go 40 0x0 21504 22528 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_2 : go 40 0x0 21504 22528 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_3 : go 40 0x0 21504 22528 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_4 : go 40 0x0 21504 22528 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_5 : go 40 0x0 21504 22528 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_6 : go 40 0x0 21504 22528 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_7 : go 40 0x0 21504 22528 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_8 : go 40 0x0 21504 22528 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_9 : go 40 0x0 21504 22528 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_10 : go 40 0x0 21504 22528 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_11 : go 40 0x0 21504 22528 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_12 : go 40 0x0 21504 22528 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_13 : go 40 0x0 21504 22528 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_14 : go 40 0x0 21504 22528 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_15 : go 40 0x0 21504 22528 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_16 : go 40 0x0 21504 22528 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_17 : go 40 0x0 21504 22528 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_18 : go 40 0x0 21504 22528 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_19 : go 40 0x0 21504 22528 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_20 : go 40 0x0 21504 22528 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_21_21 : go 40 0x0 21504 22528 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_0 : go 40 0x0 22528 23552 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_1 : go 40 0x0 22528 23552 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_2 : go 40 0x0 22528 23552 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_3 : go 40 0x0 22528 23552 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_4 : go 40 0x0 22528 23552 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_5 : go 40 0x0 22528 23552 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_6 : go 40 0x0 22528 23552 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_7 : go 40 0x0 22528 23552 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_8 : go 40 0x0 22528 23552 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_9 : go 40 0x0 22528 23552 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_10 : go 40 0x0 22528 23552 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_11 : go 40 0x0 22528 23552 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_12 : go 40 0x0 22528 23552 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_13 : go 40 0x0 22528 23552 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_14 : go 40 0x0 22528 23552 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_15 : go 40 0x0 22528 23552 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_16 : go 40 0x0 22528 23552 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_17 : go 40 0x0 22528 23552 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_18 : go 40 0x0 22528 23552 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_19 : go 40 0x0 22528 23552 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_20 : go 40 0x0 22528 23552 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_21 : go 40 0x0 22528 23552 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_22_22 : go 40 0x0 22528 23552 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_0 : go 40 0x0 23552 24576 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_1 : go 40 0x0 23552 24576 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_2 : go 40 0x0 23552 24576 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_3 : go 40 0x0 23552 24576 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_4 : go 40 0x0 23552 24576 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_5 : go 40 0x0 23552 24576 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_6 : go 40 0x0 23552 24576 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_7 : go 40 0x0 23552 24576 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_8 : go 40 0x0 23552 24576 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_9 : go 40 0x0 23552 24576 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_10 : go 40 0x0 23552 24576 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_11 : go 40 0x0 23552 24576 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_12 : go 40 0x0 23552 24576 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_13 : go 40 0x0 23552 24576 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_14 : go 40 0x0 23552 24576 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_15 : go 40 0x0 23552 24576 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_16 : go 40 0x0 23552 24576 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_17 : go 40 0x0 23552 24576 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_18 : go 40 0x0 23552 24576 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_19 : go 40 0x0 23552 24576 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_20 : go 40 0x0 23552 24576 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_21 : go 40 0x0 23552 24576 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_22 : go 40 0x0 23552 24576 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_23_23 : go 40 0x0 23552 24576 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_0 : go 40 0x0 24576 25600 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_1 : go 40 0x0 24576 25600 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_2 : go 40 0x0 24576 25600 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_3 : go 40 0x0 24576 25600 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_4 : go 40 0x0 24576 25600 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_5 : go 40 0x0 24576 25600 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_6 : go 40 0x0 24576 25600 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_7 : go 40 0x0 24576 25600 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_8 : go 40 0x0 24576 25600 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_9 : go 40 0x0 24576 25600 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_10 : go 40 0x0 24576 25600 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_11 : go 40 0x0 24576 25600 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_12 : go 40 0x0 24576 25600 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_13 : go 40 0x0 24576 25600 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_14 : go 40 0x0 24576 25600 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_15 : go 40 0x0 24576 25600 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_16 : go 40 0x0 24576 25600 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_17 : go 40 0x0 24576 25600 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_18 : go 40 0x0 24576 25600 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_19 : go 40 0x0 24576 25600 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_20 : go 40 0x0 24576 25600 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_21 : go 40 0x0 24576 25600 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_22 : go 40 0x0 24576 25600 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_23 : go 40 0x0 24576 25600 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_24_24 : go 40 0x0 24576 25600 24576 25600 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_0 : go 40 0x0 25600 26624 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_1 : go 40 0x0 25600 26624 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_2 : go 40 0x0 25600 26624 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_3 : go 40 0x0 25600 26624 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_4 : go 40 0x0 25600 26624 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_5 : go 40 0x0 25600 26624 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_6 : go 40 0x0 25600 26624 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_7 : go 40 0x0 25600 26624 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_8 : go 40 0x0 25600 26624 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_9 : go 40 0x0 25600 26624 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_10 : go 40 0x0 25600 26624 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_11 : go 40 0x0 25600 26624 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_12 : go 40 0x0 25600 26624 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_13 : go 40 0x0 25600 26624 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_14 : go 40 0x0 25600 26624 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_15 : go 40 0x0 25600 26624 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_16 : go 40 0x0 25600 26624 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_17 : go 40 0x0 25600 26624 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_18 : go 40 0x0 25600 26624 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_19 : go 40 0x0 25600 26624 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_20 : go 40 0x0 25600 26624 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_21 : go 40 0x0 25600 26624 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_22 : go 40 0x0 25600 26624 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_23 : go 40 0x0 25600 26624 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_24 : go 40 0x0 25600 26624 24576 25600 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_25_25 : go 40 0x0 25600 26624 25600 26624 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_0 : go 40 0x0 26624 27648 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_1 : go 40 0x0 26624 27648 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_2 : go 40 0x0 26624 27648 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_3 : go 40 0x0 26624 27648 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_4 : go 40 0x0 26624 27648 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_5 : go 40 0x0 26624 27648 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_6 : go 40 0x0 26624 27648 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_7 : go 40 0x0 26624 27648 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_8 : go 40 0x0 26624 27648 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_9 : go 40 0x0 26624 27648 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_10 : go 40 0x0 26624 27648 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_11 : go 40 0x0 26624 27648 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_12 : go 40 0x0 26624 27648 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_13 : go 40 0x0 26624 27648 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_14 : go 40 0x0 26624 27648 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_15 : go 40 0x0 26624 27648 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_16 : go 40 0x0 26624 27648 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_17 : go 40 0x0 26624 27648 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_18 : go 40 0x0 26624 27648 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_19 : go 40 0x0 26624 27648 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_20 : go 40 0x0 26624 27648 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_21 : go 40 0x0 26624 27648 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_22 : go 40 0x0 26624 27648 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_23 : go 40 0x0 26624 27648 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_24 : go 40 0x0 26624 27648 24576 25600 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_25 : go 40 0x0 26624 27648 25600 26624 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_26_26 : go 40 0x0 26624 27648 26624 27648 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_0 : go 40 0x0 27648 28672 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_1 : go 40 0x0 27648 28672 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_2 : go 40 0x0 27648 28672 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_3 : go 40 0x0 27648 28672 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_4 : go 40 0x0 27648 28672 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_5 : go 40 0x0 27648 28672 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_6 : go 40 0x0 27648 28672 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_7 : go 40 0x0 27648 28672 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_8 : go 40 0x0 27648 28672 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_9 : go 40 0x0 27648 28672 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_10 : go 40 0x0 27648 28672 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_11 : go 40 0x0 27648 28672 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_12 : go 40 0x0 27648 28672 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_13 : go 40 0x0 27648 28672 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_14 : go 40 0x0 27648 28672 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_15 : go 40 0x0 27648 28672 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_16 : go 40 0x0 27648 28672 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_17 : go 40 0x0 27648 28672 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_18 : go 40 0x0 27648 28672 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_19 : go 40 0x0 27648 28672 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_20 : go 40 0x0 27648 28672 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_21 : go 40 0x0 27648 28672 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_22 : go 40 0x0 27648 28672 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_23 : go 40 0x0 27648 28672 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_24 : go 40 0x0 27648 28672 24576 25600 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_25 : go 40 0x0 27648 28672 25600 26624 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_27_26 : go 40 0x0 27648 28672 26624 27648 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_0 : go 40 0x0 28672 29696 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_1 : go 40 0x0 28672 29696 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_2 : go 40 0x0 28672 29696 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_3 : go 40 0x0 28672 29696 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_4 : go 40 0x0 28672 29696 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_5 : go 40 0x0 28672 29696 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_6 : go 40 0x0 28672 29696 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_7 : go 40 0x0 28672 29696 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_8 : go 40 0x0 28672 29696 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_9 : go 40 0x0 28672 29696 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_10 : go 40 0x0 28672 29696 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_11 : go 40 0x0 28672 29696 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_12 : go 40 0x0 28672 29696 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_13 : go 40 0x0 28672 29696 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_14 : go 40 0x0 28672 29696 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_15 : go 40 0x0 28672 29696 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_16 : go 40 0x0 28672 29696 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_17 : go 40 0x0 28672 29696 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_18 : go 40 0x0 28672 29696 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_19 : go 40 0x0 28672 29696 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_20 : go 40 0x0 28672 29696 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_21 : go 40 0x0 28672 29696 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_22 : go 40 0x0 28672 29696 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_23 : go 40 0x0 28672 29696 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_24 : go 40 0x0 28672 29696 24576 25600 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_28_25 : go 40 0x0 28672 29696 25600 26624 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_0 : go 40 0x0 29696 30720 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_1 : go 40 0x0 29696 30720 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_2 : go 40 0x0 29696 30720 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_3 : go 40 0x0 29696 30720 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_4 : go 40 0x0 29696 30720 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_5 : go 40 0x0 29696 30720 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_6 : go 40 0x0 29696 30720 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_7 : go 40 0x0 29696 30720 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_8 : go 40 0x0 29696 30720 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_9 : go 40 0x0 29696 30720 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_10 : go 40 0x0 29696 30720 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_11 : go 40 0x0 29696 30720 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_12 : go 40 0x0 29696 30720 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_13 : go 40 0x0 29696 30720 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_14 : go 40 0x0 29696 30720 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_15 : go 40 0x0 29696 30720 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_16 : go 40 0x0 29696 30720 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_17 : go 40 0x0 29696 30720 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_18 : go 40 0x0 29696 30720 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_19 : go 40 0x0 29696 30720 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_20 : go 40 0x0 29696 30720 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_21 : go 40 0x0 29696 30720 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_22 : go 40 0x0 29696 30720 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_23 : go 40 0x0 29696 30720 23552 24576 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_29_24 : go 40 0x0 29696 30720 24576 25600 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_0 : go 40 0x0 30720 31744 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_1 : go 40 0x0 30720 31744 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_2 : go 40 0x0 30720 31744 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_3 : go 40 0x0 30720 31744 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_4 : go 40 0x0 30720 31744 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_5 : go 40 0x0 30720 31744 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_6 : go 40 0x0 30720 31744 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_7 : go 40 0x0 30720 31744 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_8 : go 40 0x0 30720 31744 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_9 : go 40 0x0 30720 31744 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_10 : go 40 0x0 30720 31744 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_11 : go 40 0x0 30720 31744 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_12 : go 40 0x0 30720 31744 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_13 : go 40 0x0 30720 31744 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_14 : go 40 0x0 30720 31744 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_15 : go 40 0x0 30720 31744 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_16 : go 40 0x0 30720 31744 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_17 : go 40 0x0 30720 31744 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_18 : go 40 0x0 30720 31744 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_19 : go 40 0x0 30720 31744 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_20 : go 40 0x0 30720 31744 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_21 : go 40 0x0 30720 31744 21504 22528 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_30_22 : go 40 0x0 30720 31744 22528 23552 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_0 : go 40 0x0 31744 32768 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_1 : go 40 0x0 31744 32768 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_2 : go 40 0x0 31744 32768 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_3 : go 40 0x0 31744 32768 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_4 : go 40 0x0 31744 32768 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_5 : go 40 0x0 31744 32768 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_6 : go 40 0x0 31744 32768 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_7 : go 40 0x0 31744 32768 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_8 : go 40 0x0 31744 32768 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_9 : go 40 0x0 31744 32768 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_10 : go 40 0x0 31744 32768 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_11 : go 40 0x0 31744 32768 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_12 : go 40 0x0 31744 32768 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_13 : go 40 0x0 31744 32768 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_14 : go 40 0x0 31744 32768 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_15 : go 40 0x0 31744 32768 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_16 : go 40 0x0 31744 32768 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_17 : go 40 0x0 31744 32768 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_18 : go 40 0x0 31744 32768 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_19 : go 40 0x0 31744 32768 19456 20480 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_31_20 : go 40 0x0 31744 32768 20480 21504 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_0 : go 40 0x0 32768 33792 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_1 : go 40 0x0 32768 33792 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_2 : go 40 0x0 32768 33792 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_3 : go 40 0x0 32768 33792 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_4 : go 40 0x0 32768 33792 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_5 : go 40 0x0 32768 33792 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_6 : go 40 0x0 32768 33792 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_7 : go 40 0x0 32768 33792 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_8 : go 40 0x0 32768 33792 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_9 : go 40 0x0 32768 33792 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_10 : go 40 0x0 32768 33792 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_11 : go 40 0x0 32768 33792 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_12 : go 40 0x0 32768 33792 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_13 : go 40 0x0 32768 33792 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_14 : go 40 0x0 32768 33792 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_15 : go 40 0x0 32768 33792 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_16 : go 40 0x0 32768 33792 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_17 : go 40 0x0 32768 33792 17408 18432 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_32_18 : go 40 0x0 32768 33792 18432 19456 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_0 : go 40 0x0 33792 34816 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_1 : go 40 0x0 33792 34816 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_2 : go 40 0x0 33792 34816 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_3 : go 40 0x0 33792 34816 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_4 : go 40 0x0 33792 34816 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_5 : go 40 0x0 33792 34816 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_6 : go 40 0x0 33792 34816 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_7 : go 40 0x0 33792 34816 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_8 : go 40 0x0 33792 34816 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_9 : go 40 0x0 33792 34816 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_10 : go 40 0x0 33792 34816 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_11 : go 40 0x0 33792 34816 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_12 : go 40 0x0 33792 34816 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_13 : go 40 0x0 33792 34816 13312 14336 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_14 : go 40 0x0 33792 34816 14336 15360 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_15 : go 40 0x0 33792 34816 15360 16384 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_33_16 : go 40 0x0 33792 34816 16384 17408 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_0 : go 40 0x0 34816 35840 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_1 : go 40 0x0 34816 35840 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_2 : go 40 0x0 34816 35840 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_3 : go 40 0x0 34816 35840 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_4 : go 40 0x0 34816 35840 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_5 : go 40 0x0 34816 35840 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_6 : go 40 0x0 34816 35840 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_7 : go 40 0x0 34816 35840 7168 8192 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_8 : go 40 0x0 34816 35840 8192 9216 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_9 : go 40 0x0 34816 35840 9216 10240 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_10 : go 40 0x0 34816 35840 10240 11264 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_11 : go 40 0x0 34816 35840 11264 12288 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_34_12 : go 40 0x0 34816 35840 12288 13312 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_0 : go 40 0x0 35840 36864 0 1024 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_1 : go 40 0x0 35840 36864 1024 2048 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_2 : go 40 0x0 35840 36864 2048 3072 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_3 : go 40 0x0 35840 36864 3072 4096 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_4 : go 40 0x0 35840 36864 4096 5120 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_5 : go 40 0x0 35840 36864 5120 6144 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_6 : go 40 0x0 35840 36864 6144 7168 = some 0 := by decide +kernel

/-- 1 boxes. -/
theorem run_35_7 : go 40 0x0 35840 36864 7168 8192 = some 0 := by decide +kernel

end Pentagons.Box
