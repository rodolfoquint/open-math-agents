import CurioSAIExceptional257

/-! # The next prime divisors when 607 divides the number

Uses CurioSAI Lab's forced257 and finite-forest proof rules at
https://github.com/parton69/open-math-agents/blob/86bee282fa3c169571575977f26d82a06a22b0fc/research/erdos1052/curiosai/Exceptional257.lean
Load this pinned source as CurioSAIExceptional257.

For the registered H2 in PR #42597, @RGerhardt-Pressmind had already obtained
these alternatives. Their dyadic-exponent bound of 360 follows from the residue
and factor-five assumptions of H2. Its multiple-of-32 hypothesis makes the
exponent at 257 even. The source-profile and four-family theorems then apply.
The proof here applies directly at dyadic exponent 24 with sole repeated 257.
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/ef6e2f8043d995be417efa156347e1829e8c22d2/research/Erdos1052/ExponentGap257.lean#L2128
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/1666eaf2a4755992932bf0059301f58806c972b6/research/Erdos1052/SupplierBranches257.lean#L5554
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/fb7a0cddd07f08b146562f3b32df718c61e572a8/research/Erdos1052/SupplierFrontier257.lean#L987
-/
namespace ExceptionalPairCertificate.under607
open OMA.UnitaryForest
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => (decide (p≤5) || decide (p%3=1)) && (p != 3967) && (p != 4111))
private theorem s0 : I [155383, 131071, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 263167 := Impossible.stop 3 (by decide +kernel)
private theorem s1 : I [155383, 131071, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 263167 (by decide +kernel) s0
private theorem s2 : I [131071, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 263167 := Impossible.stop 3 (by decide +kernel)
private theorem s3 : I [131071, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 263167 (by decide +kernel) s2
private theorem s4 : I [131071, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155383 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [131071, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131072 := Impossible.skip 155383 (by decide +kernel) s4
private theorem s6 : I [155383, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 263167 := Impossible.stop 2 (by decide +kernel)
private theorem s7 : I [155383, 63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 263167 (by decide +kernel) s6
private theorem s8 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 263167 := Impossible.stop 2 (by decide +kernel)
private theorem s9 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 263167 (by decide +kernel) s8
private theorem s10 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155383 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131072 := Impossible.skip 155383 (by decide +kernel) s10
private theorem s12 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131071 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.skip 131071 (by decide +kernel) s12
private theorem s14 : I [63487, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s13
private theorem s15 : I [155383, 131071, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 253951 := Impossible.stop 2 (by decide +kernel)
private theorem s16 : I [155383, 131071, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 253951 (by decide +kernel) s15
private theorem s17 : I [131071, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 253951 := Impossible.stop 2 (by decide +kernel)
private theorem s18 : I [131071, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 253951 (by decide +kernel) s17
private theorem s19 : I [131071, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155383 := Impossible.cases (by decide +kernel) s16 s18
private theorem s20 : I [131071, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131072 := Impossible.skip 155383 (by decide +kernel) s19
private theorem s21 : I [155383, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 253951 := Impossible.stop 2 (by decide +kernel)
private theorem s22 : I [155383, 19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 253951 (by decide +kernel) s21
private theorem s23 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 253951 := Impossible.stop 2 (by decide +kernel)
private theorem s24 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155384 := Impossible.skip 253951 (by decide +kernel) s23
private theorem s25 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 155383 := Impossible.cases (by decide +kernel) s22 s24
private theorem s26 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131072 := Impossible.skip 155383 (by decide +kernel) s25
private theorem s27 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131071 := Impossible.cases (by decide +kernel) s20 s26
private theorem s28 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.skip 131071 (by decide +kernel) s27
private theorem s29 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s28
private theorem s30 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s14 s29
private theorem s31 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 38847 := Impossible.skip 63487 (by decide +kernel) s30
private theorem s32 : I [19423, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 38847 (by decide +kernel) s31
private theorem s33 : I [37633, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131071 := Impossible.stop 3 (by decide +kernel)
private theorem s34 : I [37633, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 75267 := Impossible.skip 131071 (by decide +kernel) s33
private theorem s35 : I [37633, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 75267 (by decide +kernel) s34
private theorem s36 : I [63487, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 3 (by decide +kernel)
private theorem s37 : I [63487, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s36
private theorem s38 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s39 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s38
private theorem s40 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s37 s39
private theorem s41 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 63487 (by decide +kernel) s40
private theorem s42 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 37633 := Impossible.cases (by decide +kernel) s35 s41
private theorem s43 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 37633 (by decide +kernel) s42
private theorem s44 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 19423 := Impossible.cases (by decide +kernel) s32 s43
private theorem s45 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 16448 := Impossible.skip 19423 (by decide +kernel) s44
private theorem s46 : I [63487, 19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s47 : I [63487, 19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s46
private theorem s48 : I [19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s49 : I [19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s48
private theorem s50 : I [19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s47 s49
private theorem s51 : I [19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 38847 := Impossible.skip 63487 (by decide +kernel) s50
private theorem s52 : I [19423, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 38847 (by decide +kernel) s51
private theorem s53 : I [37633, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s54 : I [37633, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 75267 := Impossible.skip 131071 (by decide +kernel) s53
private theorem s55 : I [37633, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 75267 (by decide +kernel) s54
private theorem s56 : I [63487, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s57 : I [63487, 16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s56
private theorem s58 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s59 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s58
private theorem s60 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s57 s59
private theorem s61 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 63487 (by decide +kernel) s60
private theorem s62 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 37633 := Impossible.cases (by decide +kernel) s55 s61
private theorem s63 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 37633 (by decide +kernel) s62
private theorem s64 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 19423 := Impossible.cases (by decide +kernel) s52 s63
private theorem s65 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 16448 := Impossible.skip 19423 (by decide +kernel) s64
private theorem s66 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 16447 := Impossible.cases (by decide +kernel) s45 s65
private theorem s67 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 607] 16382 := Impossible.skip 16447 (by decide +kernel) s66
private theorem s68 : I [63487, 19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 3 (by decide +kernel)
private theorem s69 : I [63487, 19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s68
private theorem s70 : I [19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s71 : I [19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s70
private theorem s72 : I [19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s69 s71
private theorem s73 : I [19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 38847 := Impossible.skip 63487 (by decide +kernel) s72
private theorem s74 : I [19423, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 38847 (by decide +kernel) s73
private theorem s75 : I [37633, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s76 : I [37633, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 75267 := Impossible.skip 131071 (by decide +kernel) s75
private theorem s77 : I [37633, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 75267 (by decide +kernel) s76
private theorem s78 : I [63487, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s79 : I [63487, 16447, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s78
private theorem s80 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s81 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s80
private theorem s82 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s79 s81
private theorem s83 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 63487 (by decide +kernel) s82
private theorem s84 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 37633 := Impossible.cases (by decide +kernel) s77 s83
private theorem s85 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 37633 (by decide +kernel) s84
private theorem s86 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 19423 := Impossible.cases (by decide +kernel) s74 s85
private theorem s87 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 607] 16448 := Impossible.skip 19423 (by decide +kernel) s86
private theorem s88 : I [63487, 19423, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s89 : I [63487, 19423, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s88
private theorem s90 : I [19423, 8191, 3, 5, 7, 19, 31, 223, 607] 126975 := Impossible.stop 2 (by decide +kernel)
private theorem s91 : I [19423, 8191, 3, 5, 7, 19, 31, 223, 607] 63488 := Impossible.skip 126975 (by decide +kernel) s90
private theorem s92 : I [19423, 8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.cases (by decide +kernel) s89 s91
private theorem s93 : I [19423, 8191, 3, 5, 7, 19, 31, 223, 607] 38847 := Impossible.skip 63487 (by decide +kernel) s92
private theorem s94 : I [19423, 8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 38847 (by decide +kernel) s93
private theorem s95 : I [37633, 8191, 3, 5, 7, 19, 31, 223, 607] 75267 := Impossible.stop 2 (by decide +kernel)
private theorem s96 : I [37633, 8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 75267 (by decide +kernel) s95
private theorem s97 : I [8191, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.stop 2 (by decide +kernel)
private theorem s98 : I [8191, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 63487 (by decide +kernel) s97
private theorem s99 : I [8191, 3, 5, 7, 19, 31, 223, 607] 37633 := Impossible.cases (by decide +kernel) s96 s98
private theorem s100 : I [8191, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 37633 (by decide +kernel) s99
private theorem s101 : I [8191, 3, 5, 7, 19, 31, 223, 607] 19423 := Impossible.cases (by decide +kernel) s94 s100
private theorem s102 : I [8191, 3, 5, 7, 19, 31, 223, 607] 16448 := Impossible.skip 19423 (by decide +kernel) s101
private theorem s103 : I [8191, 3, 5, 7, 19, 31, 223, 607] 16447 := Impossible.cases (by decide +kernel) s87 s102
private theorem s104 : I [8191, 3, 5, 7, 19, 31, 223, 607] 16382 := Impossible.skip 16447 (by decide +kernel) s103
private theorem s105 : I [8191, 3, 5, 7, 19, 31, 223, 607] 16381 := Impossible.cases (by decide +kernel) s67 s104
private theorem s106 : I [8191, 3, 5, 7, 19, 31, 223, 607] 8192 := Impossible.skip 16381 (by decide +kernel) s105
private theorem s107 : I [19423, 16447, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.stop 2 (by decide +kernel)
private theorem s108 : I [19423, 16447, 3, 5, 7, 19, 31, 223, 607] 38847 := Impossible.skip 63487 (by decide +kernel) s107
private theorem s109 : I [19423, 16447, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 38847 (by decide +kernel) s108
private theorem s110 : I [37633, 16447, 3, 5, 7, 19, 31, 223, 607] 75267 := Impossible.stop 2 (by decide +kernel)
private theorem s111 : I [37633, 16447, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 75267 (by decide +kernel) s110
private theorem s112 : I [16447, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.stop 2 (by decide +kernel)
private theorem s113 : I [16447, 3, 5, 7, 19, 31, 223, 607] 37634 := Impossible.skip 63487 (by decide +kernel) s112
private theorem s114 : I [16447, 3, 5, 7, 19, 31, 223, 607] 37633 := Impossible.cases (by decide +kernel) s111 s113
private theorem s115 : I [16447, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 37633 (by decide +kernel) s114
private theorem s116 : I [16447, 3, 5, 7, 19, 31, 223, 607] 19423 := Impossible.cases (by decide +kernel) s109 s115
private theorem s117 : I [16447, 3, 5, 7, 19, 31, 223, 607] 16448 := Impossible.skip 19423 (by decide +kernel) s116
private theorem s118 : I [19423, 3, 5, 7, 19, 31, 223, 607] 63487 := Impossible.stop 2 (by decide +kernel)
private theorem s119 : I [19423, 3, 5, 7, 19, 31, 223, 607] 38847 := Impossible.skip 63487 (by decide +kernel) s118
private theorem s120 : I [19423, 3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 38847 (by decide +kernel) s119
private theorem s121 : I [3, 5, 7, 19, 31, 223, 607] 37633 := Impossible.stop 2 (by decide +kernel)
private theorem s122 : I [3, 5, 7, 19, 31, 223, 607] 19424 := Impossible.skip 37633 (by decide +kernel) s121
private theorem s123 : I [3, 5, 7, 19, 31, 223, 607] 19423 := Impossible.cases (by decide +kernel) s120 s122
private theorem s124 : I [3, 5, 7, 19, 31, 223, 607] 16448 := Impossible.skip 19423 (by decide +kernel) s123
private theorem s125 : I [3, 5, 7, 19, 31, 223, 607] 16447 := Impossible.cases (by decide +kernel) s117 s124
private theorem s126 : I [3, 5, 7, 19, 31, 223, 607] 16383 := Impossible.skip 16447 (by decide +kernel) s125
private theorem s127 : I [3, 5, 7, 19, 31, 223, 607] 8192 := Impossible.skip 16383 (by decide +kernel) s126
private theorem s128 : I [3, 5, 7, 19, 31, 223, 607] 8191 := Impossible.cases (by decide +kernel) s106 s127
private theorem s129 : I [3, 5, 7, 19, 31, 223, 607] 4445 := Impossible.skip 8191 (by decide +kernel) s128
private theorem s130 : I [3, 5, 7, 19, 31, 223, 607] 2223 := Impossible.skip 4445 (by decide +kernel) s129
private theorem s131 : I [3, 5, 7, 19, 31, 223, 607] 2 := Impossible.move 2223 (by decide +kernel) s130
theorem ruled : I [3, 5, 7, 19, 31, 223, 607] 2 := s131
end ExceptionalPairCertificate.under607

namespace ExceptionalPairCertificate
open OMA.UnitaryForest
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem under607_exclusive {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hm : 24 ≤ padicValNat 2 n) (h607 : 607 ∣ n) :
    (3967 ∣ n ∧ ¬4111 ∣ n) ∨ (4111 ∣ n ∧ ¬3967 ∣ n) := by
  obtain ⟨_,h3,h5,h7,h19,h31,h223⟩ := forced257 hn hs hm
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) :
      p ∈ P ↔ p ∣ n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h => Nat.dvd_of_mem_primeFactors h.1.2,fun h => ⟨⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,h,hn.2.ne'⟩⟩,hpz⟩⟩
  have p3 := (memP (by decide : Nat.Prime 3) (by decide) (by decide)).2 h3
  have p5 := (memP (by decide : Nat.Prime 5) (by decide) (by decide)).2 h5
  have p7 := (memP (by decide : Nat.Prime 7) (by decide) (by decide)).2 h7
  have p19 := (memP (by decide : Nat.Prime 19) (by decide) (by decide)).2 h19
  have p31 := (memP (by decide : Nat.Prime 31) (by decide) (by decide)).2 h31
  have p223 := (memP (by decide : Nat.Prime 223) (by decide) (by decide)).2 h223

  have p607 := (memP (by decide +kernel : Nat.Prime 607) (by decide) (by decide)).2 h607
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  let X : List ℕ := [3,5,7,19,31,223,607]
  have base : St P X 2 := by
    refine ⟨?_,by decide,?_⟩
    · simpa only [X,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
        (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P ∧ 223∈P ∧ 607∈P from ⟨p3,p5,p7,p19,p31,p223,p607⟩)
    · intro p hp hlt
      exact (not_lt_of_ge (C.primes p hp).1.two_le hlt).elim
  by_cases h3967 : 3967 ∣ n
  · left
    refine ⟨h3967,?_⟩
    let Y := 3967 :: X
    have st : St P Y 2 := by
      refine ⟨?_,by decide,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact (memP (by decide +kernel) (by decide) (by decide)).2 h3967
        · exact base.subset p h
      · intro p hp hlt
        exact (not_lt_of_ge (C.primes p hp).1.two_le hlt).elim
    have gap : St P Y 4200 := jump C hi st (by decide +kernel)
    intro hd
    exact (by decide : 4111 ∉ Y) (gap.complete 4111 ((memP (by decide +kernel) (by decide) (by decide)).2 hd) (by decide))
  · right
    refine ⟨?_,h3967⟩
    by_contra h4111
    apply under607.ruled P C (by norm_num) lo hi _ base
    intro p hp
    have hgood := allowed C p5 p hp
    have h₁ : p ≠ 3967 := by
      rintro rfl
      exact h3967 ((memP (by decide +kernel) (by decide) (by decide)).1 hp)
    have h₂ : p ≠ 4111 := by
      rintro rfl
      exact h4111 ((memP (by decide +kernel) (by decide) (by decide)).1 hp)
    simp [hgood,h₁,h₂]

end ExceptionalPairCertificate
