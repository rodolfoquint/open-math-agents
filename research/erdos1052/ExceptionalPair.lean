import CurioSAIExceptional257

/-! # Prime divisors 607 and 991 for the exceptional prime 257

This certificate uses the finite successor-forest proof rules and the six forced
primes in @parton69's earlier `OMA.UnitaryForest.forced257` (CurioSAI Lab).
Load the pinned source below as module CurioSAIExceptional257. Its SHA-256 is
468493f766d15f3890a218b79236f72254177a96bd81305973d0f5bf42aa7c87.
https://github.com/parton69/open-math-agents/blob/86bee282fa3c169571575977f26d82a06a22b0fc/research/erdos1052/curiosai/Exceptional257.lean

The 312 certificate terms below exclude simultaneous absence of 607 and 991.

For the registered H2 in PR #42597, @RGerhardt-Pressmind had already obtained
these alternatives. Their dyadic-exponent bound of 360 follows from the residue
and factor-five assumptions of H2. Its multiple-of-32 hypothesis makes the
exponent at 257 even. The source-profile and four-family theorems then apply.
The proof here applies directly at dyadic exponent 24 with sole repeated 257.
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/ef6e2f8043d995be417efa156347e1829e8c22d2/research/Erdos1052/ExponentGap257.lean#L2128
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/1666eaf2a4755992932bf0059301f58806c972b6/research/Erdos1052/SupplierBranches257.lean#L5554
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/fb7a0cddd07f08b146562f3b32df718c61e572a8/research/Erdos1052/SupplierFrontier257.lean#L987
-/
namespace ExceptionalPairCertificate.neither
open OMA.UnitaryForest
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => (decide (p≤5) || decide (p%3=1)) && (p != 607) && (p != 991))
private theorem s0 : I [19531, 16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 63463 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [19531, 16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.skip 63463 (by decide +kernel) s0
private theorem s2 : I [19531, 16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s1
private theorem s3 : I [16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 63463 := Impossible.stop 2 (by decide +kernel)
private theorem s4 : I [16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.skip 63463 (by decide +kernel) s3
private theorem s5 : I [16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s4
private theorem s6 : I [16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s2 s5
private theorem s7 : I [16447, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s6
private theorem s8 : I [19531, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s9 : I [19531, 16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s8
private theorem s10 : I [16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s11 : I [16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s10
private theorem s12 : I [16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s9 s11
private theorem s13 : I [16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s12
private theorem s14 : I [16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s7 s13
private theorem s15 : I [16381, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s14
private theorem s16 : I [19531, 16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 63463 := Impossible.stop 2 (by decide +kernel)
private theorem s17 : I [19531, 16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.skip 63463 (by decide +kernel) s16
private theorem s18 : I [19531, 16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s17
private theorem s19 : I [16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s20 : I [16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s19
private theorem s21 : I [16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s18 s20
private theorem s22 : I [16447, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s21
private theorem s23 : I [19531, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s24 : I [19531, 8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s23
private theorem s25 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s26 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s25
private theorem s27 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s24 s26
private theorem s28 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s27
private theorem s29 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s22 s28
private theorem s30 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s29
private theorem s31 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.cases (by decide +kernel) s15 s30
private theorem s32 : I [8221, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s31
private theorem s33 : I [32887, 19531, 16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 63463 := Impossible.stop 2 (by decide +kernel)
private theorem s34 : I [32887, 19531, 16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32888 := Impossible.skip 63463 (by decide +kernel) s33
private theorem s35 : I [19531, 16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 63463 := Impossible.stop 2 (by decide +kernel)
private theorem s36 : I [19531, 16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32888 := Impossible.skip 63463 (by decide +kernel) s35
private theorem s37 : I [19531, 16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.cases (by decide +kernel) s34 s36
private theorem s38 : I [19531, 16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s37
private theorem s39 : I [16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s40 : I [16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s39
private theorem s41 : I [16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s38 s40
private theorem s42 : I [16447, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s41
private theorem s43 : I [19531, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s44 : I [19531, 16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s43
private theorem s45 : I [16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s46 : I [16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s45
private theorem s47 : I [16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s44 s46
private theorem s48 : I [16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s47
private theorem s49 : I [16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s42 s48
private theorem s50 : I [16381, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s49
private theorem s51 : I [19531, 16447, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s52 : I [19531, 16447, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s51
private theorem s53 : I [16447, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s54 : I [16447, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s53
private theorem s55 : I [16447, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s52 s54
private theorem s56 : I [16447, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s55
private theorem s57 : I [19531, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s58 : I [19531, 8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s57
private theorem s59 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s60 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s59
private theorem s61 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s58 s60
private theorem s62 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s61
private theorem s63 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s56 s62
private theorem s64 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s63
private theorem s65 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.cases (by decide +kernel) s50 s64
private theorem s66 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s65
private theorem s67 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s32 s66
private theorem s68 : I [8191, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s67
private theorem s69 : I [19531, 16447, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s70 : I [19531, 16447, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s69
private theorem s71 : I [16447, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s72 : I [16447, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s71
private theorem s73 : I [16447, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s70 s72
private theorem s74 : I [16447, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s73
private theorem s75 : I [19531, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s76 : I [19531, 8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s75
private theorem s77 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s78 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s77
private theorem s79 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s76 s78
private theorem s80 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s79
private theorem s81 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s74 s80
private theorem s82 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16443 := Impossible.skip 16447 (by decide +kernel) s81
private theorem s83 : I [8221, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s82
private theorem s84 : I [19531, 16447, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s85 : I [19531, 16447, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s84
private theorem s86 : I [16447, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s87 : I [16447, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s86
private theorem s88 : I [16447, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s85 s87
private theorem s89 : I [16447, 7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s88
private theorem s90 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s91 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s90
private theorem s92 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s89 s91
private theorem s93 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16443 := Impossible.skip 16447 (by decide +kernel) s92
private theorem s94 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s93
private theorem s95 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s83 s94
private theorem s96 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s95
private theorem s97 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s68 s96
private theorem s98 : I [7933, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 7934 := Impossible.skip 8191 (by decide +kernel) s97
private theorem s99 : I [19531, 16447, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s100 : I [19531, 16447, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s99
private theorem s101 : I [16447, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s102 : I [16447, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s101
private theorem s103 : I [16447, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s100 s102
private theorem s104 : I [16447, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s103
private theorem s105 : I [19531, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s106 : I [19531, 16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s105
private theorem s107 : I [16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s108 : I [16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s107
private theorem s109 : I [16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s106 s108
private theorem s110 : I [16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s109
private theorem s111 : I [16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s104 s110
private theorem s112 : I [16381, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s111
private theorem s113 : I [19531, 16447, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s114 : I [19531, 16447, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s113
private theorem s115 : I [16447, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s116 : I [16447, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s115
private theorem s117 : I [16447, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s114 s116
private theorem s118 : I [16447, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s117
private theorem s119 : I [19531, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s120 : I [19531, 8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s119
private theorem s121 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s122 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s121
private theorem s123 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s120 s122
private theorem s124 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s123
private theorem s125 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s118 s124
private theorem s126 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s125
private theorem s127 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.cases (by decide +kernel) s112 s126
private theorem s128 : I [8221, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s127
private theorem s129 : I [19531, 16447, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s130 : I [19531, 16447, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s129
private theorem s131 : I [16447, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s132 : I [16447, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s131
private theorem s133 : I [16447, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s130 s132
private theorem s134 : I [16447, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s133
private theorem s135 : I [19531, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s136 : I [19531, 16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s135
private theorem s137 : I [16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s138 : I [16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s137
private theorem s139 : I [16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s136 s138
private theorem s140 : I [16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s139
private theorem s141 : I [16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s134 s140
private theorem s142 : I [16381, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s141
private theorem s143 : I [19531, 16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s144 : I [19531, 16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s143
private theorem s145 : I [16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s146 : I [16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s145
private theorem s147 : I [16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s144 s146
private theorem s148 : I [16447, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s147
private theorem s149 : I [19531, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s150 : I [19531, 8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s149
private theorem s151 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s152 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 32887 (by decide +kernel) s151
private theorem s153 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s150 s152
private theorem s154 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s153
private theorem s155 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s148 s154
private theorem s156 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s155
private theorem s157 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.cases (by decide +kernel) s142 s156
private theorem s158 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s157
private theorem s159 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s128 s158
private theorem s160 : I [8191, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s159
private theorem s161 : I [19531, 16447, 8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s162 : I [19531, 16447, 8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s161
private theorem s163 : I [16447, 8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s164 : I [16447, 8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s163
private theorem s165 : I [16447, 8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s162 s164
private theorem s166 : I [16447, 8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s165
private theorem s167 : I [8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s168 : I [8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s167
private theorem s169 : I [8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s166 s168
private theorem s170 : I [8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16443 := Impossible.skip 16447 (by decide +kernel) s169
private theorem s171 : I [8221, 4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s170
private theorem s172 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s173 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s172
private theorem s174 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s171 s173
private theorem s175 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s174
private theorem s176 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s160 s175
private theorem s177 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 7934 := Impossible.skip 8191 (by decide +kernel) s176
private theorem s178 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 7933 := Impossible.cases (by decide +kernel) s98 s177
private theorem s179 : I [4111, 3967, 1783, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 7933 (by decide +kernel) s178
private theorem s180 : I [19531, 16447, 16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s181 : I [19531, 16447, 16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s180
private theorem s182 : I [16447, 16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s183 : I [16447, 16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s182
private theorem s184 : I [16447, 16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s181 s183
private theorem s185 : I [16447, 16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s184
private theorem s186 : I [16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s187 : I [16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s186
private theorem s188 : I [16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s185 s187
private theorem s189 : I [16381, 8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s188
private theorem s190 : I [8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.stop 2 (by decide +kernel)
private theorem s191 : I [8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s190
private theorem s192 : I [8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.cases (by decide +kernel) s189 s191
private theorem s193 : I [8191, 7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 16381 (by decide +kernel) s192
private theorem s194 : I [7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s195 : I [7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 16383 (by decide +kernel) s194
private theorem s196 : I [7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s193 s195
private theorem s197 : I [7933, 3967, 1783, 3, 5, 7, 19, 31, 223] 7934 := Impossible.skip 8191 (by decide +kernel) s196
private theorem s198 : I [8191, 3967, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s199 : I [8191, 3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 16381 (by decide +kernel) s198
private theorem s200 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s201 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 16383 (by decide +kernel) s200
private theorem s202 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s199 s201
private theorem s203 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 7934 := Impossible.skip 8191 (by decide +kernel) s202
private theorem s204 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 7933 := Impossible.cases (by decide +kernel) s197 s203
private theorem s205 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 7933 (by decide +kernel) s204
private theorem s206 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 4111 := Impossible.cases (by decide +kernel) s179 s205
private theorem s207 : I [3967, 1783, 3, 5, 7, 19, 31, 223] 3968 := Impossible.skip 4111 (by decide +kernel) s206
private theorem s208 : I [19531, 16447, 16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s209 : I [19531, 16447, 16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s208
private theorem s210 : I [16447, 16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s211 : I [16447, 16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s210
private theorem s212 : I [16447, 16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s209 s211
private theorem s213 : I [16447, 16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s212
private theorem s214 : I [16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s215 : I [16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s214
private theorem s216 : I [16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s213 s215
private theorem s217 : I [16381, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s216
private theorem s218 : I [19531, 16447, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s219 : I [19531, 16447, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s218
private theorem s220 : I [16447, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s221 : I [16447, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19532 := Impossible.skip 39063 (by decide +kernel) s220
private theorem s222 : I [16447, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.cases (by decide +kernel) s219 s221
private theorem s223 : I [16447, 8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s222
private theorem s224 : I [8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s225 : I [8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16448 := Impossible.skip 19531 (by decide +kernel) s224
private theorem s226 : I [8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16447 := Impossible.cases (by decide +kernel) s223 s225
private theorem s227 : I [8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16382 := Impossible.skip 16447 (by decide +kernel) s226
private theorem s228 : I [8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.cases (by decide +kernel) s217 s227
private theorem s229 : I [8221, 8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s228
private theorem s230 : I [8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s231 : I [8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s230
private theorem s232 : I [8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s229 s231
private theorem s233 : I [8191, 4111, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s232
private theorem s234 : I [8221, 4111, 1783, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s235 : I [8221, 4111, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s234
private theorem s236 : I [4111, 1783, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s237 : I [4111, 1783, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s236
private theorem s238 : I [4111, 1783, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s235 s237
private theorem s239 : I [4111, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s238
private theorem s240 : I [4111, 1783, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s233 s239
private theorem s241 : I [4111, 1783, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 8191 (by decide +kernel) s240
private theorem s242 : I [8191, 1783, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s243 : I [8191, 1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 16381 (by decide +kernel) s242
private theorem s244 : I [1783, 3, 5, 7, 19, 31, 223] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s245 : I [1783, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 16383 (by decide +kernel) s244
private theorem s246 : I [1783, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s243 s245
private theorem s247 : I [1783, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 8191 (by decide +kernel) s246
private theorem s248 : I [1783, 3, 5, 7, 19, 31, 223] 4111 := Impossible.cases (by decide +kernel) s241 s247
private theorem s249 : I [1783, 3, 5, 7, 19, 31, 223] 3968 := Impossible.skip 4111 (by decide +kernel) s248
private theorem s250 : I [1783, 3, 5, 7, 19, 31, 223] 3967 := Impossible.cases (by decide +kernel) s207 s249
private theorem s251 : I [1783, 3, 5, 7, 19, 31, 223] 3567 := Impossible.skip 3967 (by decide +kernel) s250
private theorem s252 : I [1783, 3, 5, 7, 19, 31, 223] 1784 := Impossible.skip 3567 (by decide +kernel) s251
private theorem s253 : I [8221, 8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s254 : I [8221, 8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s253
private theorem s255 : I [8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s256 : I [8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s255
private theorem s257 : I [8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s254 s256
private theorem s258 : I [8191, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s257
private theorem s259 : I [8221, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s260 : I [8221, 7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s259
private theorem s261 : I [7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s262 : I [7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s261
private theorem s263 : I [7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s260 s262
private theorem s264 : I [7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s263
private theorem s265 : I [7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s258 s264
private theorem s266 : I [7933, 4111, 3967, 3, 5, 7, 19, 31, 223] 7934 := Impossible.skip 8191 (by decide +kernel) s265
private theorem s267 : I [8221, 8191, 4111, 3967, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s268 : I [8221, 8191, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s267
private theorem s269 : I [8191, 4111, 3967, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s270 : I [8191, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s269
private theorem s271 : I [8191, 4111, 3967, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s268 s270
private theorem s272 : I [8191, 4111, 3967, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s271
private theorem s273 : I [8221, 4111, 3967, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s274 : I [8221, 4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s273
private theorem s275 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s276 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s275
private theorem s277 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s274 s276
private theorem s278 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s277
private theorem s279 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s272 s278
private theorem s280 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 7934 := Impossible.skip 8191 (by decide +kernel) s279
private theorem s281 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 7933 := Impossible.cases (by decide +kernel) s266 s280
private theorem s282 : I [4111, 3967, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 7933 (by decide +kernel) s281
private theorem s283 : I [3967, 3, 5, 7, 19, 31, 223] 7933 := Impossible.stop 2 (by decide +kernel)
private theorem s284 : I [3967, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 7933 (by decide +kernel) s283
private theorem s285 : I [3967, 3, 5, 7, 19, 31, 223] 4111 := Impossible.cases (by decide +kernel) s282 s284
private theorem s286 : I [3967, 3, 5, 7, 19, 31, 223] 3968 := Impossible.skip 4111 (by decide +kernel) s285
private theorem s287 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s288 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s287
private theorem s289 : I [8191, 4111, 3, 5, 7, 19, 31, 223] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s290 : I [8191, 4111, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16381 (by decide +kernel) s289
private theorem s291 : I [8191, 4111, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s288 s290
private theorem s292 : I [8191, 4111, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s291
private theorem s293 : I [8221, 4111, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s294 : I [8221, 4111, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s293
private theorem s295 : I [4111, 3, 5, 7, 19, 31, 223] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s296 : I [4111, 3, 5, 7, 19, 31, 223] 8222 := Impossible.skip 16443 (by decide +kernel) s295
private theorem s297 : I [4111, 3, 5, 7, 19, 31, 223] 8221 := Impossible.cases (by decide +kernel) s294 s296
private theorem s298 : I [4111, 3, 5, 7, 19, 31, 223] 8192 := Impossible.skip 8221 (by decide +kernel) s297
private theorem s299 : I [4111, 3, 5, 7, 19, 31, 223] 8191 := Impossible.cases (by decide +kernel) s292 s298
private theorem s300 : I [4111, 3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 8191 (by decide +kernel) s299
private theorem s301 : I [3, 5, 7, 19, 31, 223] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s302 : I [3, 5, 7, 19, 31, 223] 4112 := Impossible.skip 8191 (by decide +kernel) s301
private theorem s303 : I [3, 5, 7, 19, 31, 223] 4111 := Impossible.cases (by decide +kernel) s300 s302
private theorem s304 : I [3, 5, 7, 19, 31, 223] 3968 := Impossible.skip 4111 (by decide +kernel) s303
private theorem s305 : I [3, 5, 7, 19, 31, 223] 3967 := Impossible.cases (by decide +kernel) s286 s304
private theorem s306 : I [3, 5, 7, 19, 31, 223] 3567 := Impossible.skip 3967 (by decide +kernel) s305
private theorem s307 : I [3, 5, 7, 19, 31, 223] 1784 := Impossible.skip 3567 (by decide +kernel) s306
private theorem s308 : I [3, 5, 7, 19, 31, 223] 1783 := Impossible.cases (by decide +kernel) s252 s307
private theorem s309 : I [3, 5, 7, 19, 31, 223] 953 := Impossible.skip 1783 (by decide +kernel) s308
private theorem s310 : I [3, 5, 7, 19, 31, 223] 477 := Impossible.skip 953 (by decide +kernel) s309
private theorem s311 : I [3, 5, 7, 19, 31, 223] 2 := Impossible.move 477 (by decide +kernel) s310
theorem ruled : I [3, 5, 7, 19, 31, 223] 2 := s311
end ExceptionalPairCertificate.neither

namespace ExceptionalPairCertificate
set_option maxRecDepth 16384
open OMA.UnitaryForest

/-- If 257 is the sole repeated odd prime and the valuation at 2 is at least 24,
one of the two simple primes 607 and 991 must divide the unitary-perfect number. -/
theorem has_607_or_991 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hm : 24 ≤ padicValNat 2 n) : 607 ∣ n ∨ 991 ∣ n := by
  by_contra! habs
  obtain ⟨h607,h991⟩ := habs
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
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  apply neither.ruled P C (by norm_num) lo hi
  · intro p hp
    have hgood := allowed C p5 p hp
    have h₁ : p ≠ 607 := by
      rintro rfl
      exact h607 ((memP (by decide) (by decide) (by decide)).1 hp)
    have h₂ : p ≠ 991 := by
      rintro rfl
      exact h991 ((memP (by decide) (by decide) (by decide)).1 hp)
    simp [hgood,h₁,h₂]
  · refine ⟨?_,by decide,?_⟩
    · simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
        (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P ∧ 223∈P from ⟨p3,p5,p7,p19,p31,p223⟩)
    · intro p hp hlt
      have := (C.primes p hp).1.two_le
      omega

end ExceptionalPairCertificate
