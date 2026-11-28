import CurioSAIExceptional257

/-!
# Two additional forced primes in the 991 branch for repeated257

The proof rules, actual unitary-perfect context and forced core are from
@parton69 (CurioSAI Lab), pinned companion86bee282fa3c169571575977f26d82a06a22b0fc,
research/erdos1052/curiosai/Exceptional257.lean. The imported file is unchanged
apart from module naming/import paths recorded in the parent's provenance.
The new exact successor-forest certificates below exclude absence of1783 and
absence of4111 when991 is present, at the original scalar65537/65536.
All finite certificates use ordinary kernel evaluation. These are conditional
support statements, not a full bound for the remaining exceptional257 branch.

@RGerhardt-Pressmind's earlier source_profile covers the 991 implication for
the registered H2 of #42597. The proof here needs only sole repeated 257 and
dyadic exponent at least 24, together with 991 dividing n.
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/1666eaf2a4755992932bf0059301f58806c972b6/research/Erdos1052/SupplierBranches257.lean#L5554
-/

namespace ExceptionalPairCertificate.has991_no1783
open OMA.UnitaryForest
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => (decide (p≤5) || decide (p%3=1)) && (p != 1783))
private theorem s0 : I [19531, 16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [19531, 16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s0
private theorem s2 : I [19531, 16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s1
private theorem s3 : I [19531, 16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s2
private theorem s4 : I [16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s5 : I [16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s4
private theorem s6 : I [16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s5
private theorem s7 : I [16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s3 s6
private theorem s8 : I [16447, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s7
private theorem s9 : I [19531, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s10 : I [19531, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s9
private theorem s11 : I [19531, 16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s10
private theorem s12 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s13 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s12
private theorem s14 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s13
private theorem s15 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s11 s14
private theorem s16 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s15
private theorem s17 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s8 s16
private theorem s18 : I [16381, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s17
private theorem s19 : I [19531, 16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s20 : I [19531, 16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s19
private theorem s21 : I [19531, 16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s20
private theorem s22 : I [16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s23 : I [16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s22
private theorem s24 : I [16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s23
private theorem s25 : I [16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s21 s24
private theorem s26 : I [16447, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s25
private theorem s27 : I [19531, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s28 : I [19531, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s27
private theorem s29 : I [19531, 8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s28
private theorem s30 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s31 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s30
private theorem s32 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s31
private theorem s33 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s29 s32
private theorem s34 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s33
private theorem s35 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s26 s34
private theorem s36 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s35
private theorem s37 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s18 s36
private theorem s38 : I [8221, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16381 (by decide +kernel) s37
private theorem s39 : I [32887, 19531, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s40 : I [32887, 19531, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s39
private theorem s41 : I [19531, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s42 : I [19531, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s41
private theorem s43 : I [19531, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s40 s42
private theorem s44 : I [19531, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s43
private theorem s45 : I [32887, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s46 : I [32887, 16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s45
private theorem s47 : I [16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s48 : I [16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s47
private theorem s49 : I [16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s46 s48
private theorem s50 : I [16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s49
private theorem s51 : I [16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s44 s50
private theorem s52 : I [16447, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s51
private theorem s53 : I [32887, 19531, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s54 : I [32887, 19531, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s53
private theorem s55 : I [19531, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s56 : I [19531, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s55
private theorem s57 : I [19531, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s54 s56
private theorem s58 : I [19531, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s57
private theorem s59 : I [32887, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s60 : I [32887, 16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s59
private theorem s61 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s62 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s61
private theorem s63 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s60 s62
private theorem s64 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s63
private theorem s65 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s58 s64
private theorem s66 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s65
private theorem s67 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s52 s66
private theorem s68 : I [16381, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s67
private theorem s69 : I [32887, 19531, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s70 : I [32887, 19531, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s69
private theorem s71 : I [19531, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s72 : I [19531, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s71
private theorem s73 : I [19531, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s70 s72
private theorem s74 : I [19531, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s73
private theorem s75 : I [32887, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s76 : I [32887, 16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s75
private theorem s77 : I [16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s78 : I [16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s77
private theorem s79 : I [16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s76 s78
private theorem s80 : I [16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s79
private theorem s81 : I [16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s74 s80
private theorem s82 : I [16447, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s81
private theorem s83 : I [32887, 19531, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s84 : I [32887, 19531, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s83
private theorem s85 : I [19531, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s86 : I [19531, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s85
private theorem s87 : I [19531, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s84 s86
private theorem s88 : I [19531, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s87
private theorem s89 : I [32887, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s90 : I [32887, 8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s89
private theorem s91 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s92 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s91
private theorem s93 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s90 s92
private theorem s94 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s93
private theorem s95 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s88 s94
private theorem s96 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s95
private theorem s97 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s82 s96
private theorem s98 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s97
private theorem s99 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s68 s98
private theorem s100 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16381 (by decide +kernel) s99
private theorem s101 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8221 := Impossible.cases (by decide +kernel) s38 s100
private theorem s102 : I [8191, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 8221 (by decide +kernel) s101
private theorem s103 : I [19531, 16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s104 : I [19531, 16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s103
private theorem s105 : I [19531, 16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s104
private theorem s106 : I [16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s107 : I [16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s106
private theorem s108 : I [16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s105 s107
private theorem s109 : I [16447, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s108
private theorem s110 : I [19531, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s111 : I [19531, 8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s110
private theorem s112 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s113 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s112
private theorem s114 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s111 s113
private theorem s115 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s114
private theorem s116 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s109 s115
private theorem s117 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16443 := Impossible.skip 16447 (by decide +kernel) s116
private theorem s118 : I [8221, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16443 (by decide +kernel) s117
private theorem s119 : I [32887, 19531, 16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s120 : I [32887, 19531, 16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s119
private theorem s121 : I [19531, 16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s122 : I [19531, 16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s121
private theorem s123 : I [19531, 16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s120 s122
private theorem s124 : I [19531, 16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s123
private theorem s125 : I [16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s126 : I [16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s125
private theorem s127 : I [16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s124 s126
private theorem s128 : I [16447, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s127
private theorem s129 : I [19531, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s130 : I [19531, 7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s129
private theorem s131 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s132 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s131
private theorem s133 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s130 s132
private theorem s134 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s133
private theorem s135 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s128 s134
private theorem s136 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 16443 := Impossible.skip 16447 (by decide +kernel) s135
private theorem s137 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16443 (by decide +kernel) s136
private theorem s138 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8221 := Impossible.cases (by decide +kernel) s118 s137
private theorem s139 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 8221 (by decide +kernel) s138
private theorem s140 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s102 s139
private theorem s141 : I [7927, 4111, 3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s140
private theorem s142 : I [19531, 16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s143 : I [19531, 16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s142
private theorem s144 : I [19531, 16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s143
private theorem s145 : I [37657, 16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s146 : I [37657, 16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s145
private theorem s147 : I [16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s148 : I [16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s147
private theorem s149 : I [16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s146 s148
private theorem s150 : I [16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s149
private theorem s151 : I [16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s144 s150
private theorem s152 : I [16447, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s151
private theorem s153 : I [19531, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s154 : I [19531, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s153
private theorem s155 : I [19531, 16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s154
private theorem s156 : I [16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s157 : I [16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s156
private theorem s158 : I [16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s155 s157
private theorem s159 : I [16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s158
private theorem s160 : I [16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s152 s159
private theorem s161 : I [16381, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s160
private theorem s162 : I [19531, 16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s163 : I [19531, 16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s162
private theorem s164 : I [19531, 16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s163
private theorem s165 : I [37657, 16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s166 : I [37657, 16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s165
private theorem s167 : I [16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s168 : I [16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s167
private theorem s169 : I [16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s166 s168
private theorem s170 : I [16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s169
private theorem s171 : I [16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s164 s170
private theorem s172 : I [16447, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s171
private theorem s173 : I [19531, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s174 : I [19531, 8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s173
private theorem s175 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s176 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s175
private theorem s177 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s174 s176
private theorem s178 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s177
private theorem s179 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s172 s178
private theorem s180 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s179
private theorem s181 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s161 s180
private theorem s182 : I [8221, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16381 (by decide +kernel) s181
private theorem s183 : I [32887, 19531, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s184 : I [32887, 19531, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s183
private theorem s185 : I [19531, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s186 : I [19531, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s185
private theorem s187 : I [19531, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s184 s186
private theorem s188 : I [19531, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s187
private theorem s189 : I [37657, 32887, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.stop 2 (by decide +kernel)
private theorem s190 : I [32887, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s191 : I [32887, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s190
private theorem s192 : I [32887, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s189 s191
private theorem s193 : I [32887, 16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 37657 (by decide +kernel) s192
private theorem s194 : I [16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s195 : I [16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 37657 (by decide +kernel) s194
private theorem s196 : I [16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s193 s195
private theorem s197 : I [16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s196
private theorem s198 : I [16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s188 s197
private theorem s199 : I [16447, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s198
private theorem s200 : I [19531, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s201 : I [19531, 16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s200
private theorem s202 : I [16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s203 : I [16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s202
private theorem s204 : I [16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s201 s203
private theorem s205 : I [16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s204
private theorem s206 : I [16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s199 s205
private theorem s207 : I [16381, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s206
private theorem s208 : I [32887, 19531, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s209 : I [32887, 19531, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s208
private theorem s210 : I [19531, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s211 : I [19531, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 65775 (by decide +kernel) s210
private theorem s212 : I [19531, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s209 s211
private theorem s213 : I [19531, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s212
private theorem s214 : I [32887, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s215 : I [32887, 16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 37657 (by decide +kernel) s214
private theorem s216 : I [16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s217 : I [16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32888 := Impossible.skip 37657 (by decide +kernel) s216
private theorem s218 : I [16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.cases (by decide +kernel) s215 s217
private theorem s219 : I [16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s218
private theorem s220 : I [16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s213 s219
private theorem s221 : I [16447, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s220
private theorem s222 : I [19531, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s223 : I [19531, 8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s222
private theorem s224 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s225 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s224
private theorem s226 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s223 s225
private theorem s227 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s226
private theorem s228 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s221 s227
private theorem s229 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s228
private theorem s230 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s207 s229
private theorem s231 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16381 (by decide +kernel) s230
private theorem s232 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 8221 := Impossible.cases (by decide +kernel) s182 s231
private theorem s233 : I [8191, 4111, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 8221 (by decide +kernel) s232
private theorem s234 : I [19531, 16447, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s235 : I [19531, 16447, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s234
private theorem s236 : I [16447, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s237 : I [16447, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s236
private theorem s238 : I [16447, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s235 s237
private theorem s239 : I [16447, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s238
private theorem s240 : I [19531, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s241 : I [19531, 8221, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s240
private theorem s242 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s243 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s242
private theorem s244 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s241 s243
private theorem s245 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s244
private theorem s246 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s239 s245
private theorem s247 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 16443 := Impossible.skip 16447 (by decide +kernel) s246
private theorem s248 : I [8221, 4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16443 (by decide +kernel) s247
private theorem s249 : I [19531, 16447, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s250 : I [19531, 16447, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s249
private theorem s251 : I [16447, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s252 : I [16447, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s251
private theorem s253 : I [16447, 4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s250 s252
private theorem s254 : I [16447, 4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s253
private theorem s255 : I [19531, 4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s256 : I [19531, 4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s255
private theorem s257 : I [4111, 3, 5, 7, 19, 31, 223, 991] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s258 : I [4111, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 32887 (by decide +kernel) s257
private theorem s259 : I [4111, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s256 s258
private theorem s260 : I [4111, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s259
private theorem s261 : I [4111, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s254 s260
private theorem s262 : I [4111, 3, 5, 7, 19, 31, 223, 991] 16443 := Impossible.skip 16447 (by decide +kernel) s261
private theorem s263 : I [4111, 3, 5, 7, 19, 31, 223, 991] 8222 := Impossible.skip 16443 (by decide +kernel) s262
private theorem s264 : I [4111, 3, 5, 7, 19, 31, 223, 991] 8221 := Impossible.cases (by decide +kernel) s248 s263
private theorem s265 : I [4111, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 8221 (by decide +kernel) s264
private theorem s266 : I [4111, 3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s233 s265
private theorem s267 : I [4111, 3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s266
private theorem s268 : I [4111, 3, 5, 7, 19, 31, 223, 991] 7927 := Impossible.cases (by decide +kernel) s141 s267
private theorem s269 : I [4111, 3, 5, 7, 19, 31, 223, 991] 4112 := Impossible.skip 7927 (by decide +kernel) s268
private theorem s270 : I [19531, 16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s271 : I [19531, 16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s270
private theorem s272 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s273 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s272
private theorem s274 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s271 s273
private theorem s275 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s274
private theorem s276 : I [19531, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s277 : I [19531, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s276
private theorem s278 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s279 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s278
private theorem s280 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s277 s279
private theorem s281 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s280
private theorem s282 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s275 s281
private theorem s283 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s282
private theorem s284 : I [19531, 16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s285 : I [19531, 16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s284
private theorem s286 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s287 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s286
private theorem s288 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s285 s287
private theorem s289 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s288
private theorem s290 : I [19531, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s291 : I [19531, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s290
private theorem s292 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s293 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s292
private theorem s294 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s291 s293
private theorem s295 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s294
private theorem s296 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s289 s295
private theorem s297 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s296
private theorem s298 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s283 s297
private theorem s299 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16381 (by decide +kernel) s298
private theorem s300 : I [7927, 3, 5, 7, 19, 31, 223, 991] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s301 : I [7927, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16383 (by decide +kernel) s300
private theorem s302 : I [7927, 3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s299 s301
private theorem s303 : I [7927, 3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s302
private theorem s304 : I [19531, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s305 : I [19531, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s304
private theorem s306 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s307 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s306
private theorem s308 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s305 s307
private theorem s309 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s308
private theorem s310 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s311 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s310
private theorem s312 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s309 s311
private theorem s313 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s312
private theorem s314 : I [19531, 16447, 8191, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s315 : I [19531, 16447, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s314
private theorem s316 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s317 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s316
private theorem s318 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s315 s317
private theorem s319 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s318
private theorem s320 : I [8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s321 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s320
private theorem s322 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s319 s321
private theorem s323 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s322
private theorem s324 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s313 s323
private theorem s325 : I [8191, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16381 (by decide +kernel) s324
private theorem s326 : I [3, 5, 7, 19, 31, 223, 991] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s327 : I [3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16383 (by decide +kernel) s326
private theorem s328 : I [3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s325 s327
private theorem s329 : I [3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s328
private theorem s330 : I [3, 5, 7, 19, 31, 223, 991] 7927 := Impossible.cases (by decide +kernel) s303 s329
private theorem s331 : I [3, 5, 7, 19, 31, 223, 991] 4112 := Impossible.skip 7927 (by decide +kernel) s330
private theorem s332 : I [3, 5, 7, 19, 31, 223, 991] 4111 := Impossible.cases (by decide +kernel) s269 s331
private theorem s333 : I [3, 5, 7, 19, 31, 223, 991] 3677 := Impossible.skip 4111 (by decide +kernel) s332
private theorem s334 : I [3, 5, 7, 19, 31, 223, 991] 1839 := Impossible.skip 3677 (by decide +kernel) s333
private theorem s335 : I [3, 5, 7, 19, 31, 223, 991] 920 := Impossible.skip 1839 (by decide +kernel) s334
private theorem s336 : I [3, 5, 7, 19, 31, 223, 991] 2 := Impossible.move 920 (by decide +kernel) s335
theorem ruled : I [3, 5, 7, 19, 31, 223, 991] 2 := s336
end ExceptionalPairCertificate.has991_no1783

namespace ExceptionalPairCertificate.has991_no4111
open OMA.UnitaryForest
set_option maxHeartbeats 0
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => (decide (p≤5) || decide (p%3=1)) && (p != 4111))
private theorem s0 : I [263167, 228223, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 524287 := Impossible.stop 3 (by decide +kernel)
private theorem s1 : I [263167, 228223, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263168 := Impossible.skip 524287 (by decide +kernel) s0
private theorem s2 : I [228223, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 524287 := Impossible.stop 3 (by decide +kernel)
private theorem s3 : I [228223, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263168 := Impossible.skip 524287 (by decide +kernel) s2
private theorem s4 : I [228223, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263167 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [228223, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228224 := Impossible.skip 263167 (by decide +kernel) s4
private theorem s6 : I [263167, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 524287 := Impossible.stop 3 (by decide +kernel)
private theorem s7 : I [263167, 131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263168 := Impossible.skip 524287 (by decide +kernel) s6
private theorem s8 : I [131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 524287 := Impossible.stop 3 (by decide +kernel)
private theorem s9 : I [131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263168 := Impossible.skip 524287 (by decide +kernel) s8
private theorem s10 : I [131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263167 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228224 := Impossible.skip 263167 (by decide +kernel) s10
private theorem s12 : I [131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [131071, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s12
private theorem s14 : I [228223, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263167 := Impossible.stop 3 (by decide +kernel)
private theorem s15 : I [228223, 19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228224 := Impossible.skip 263167 (by decide +kernel) s14
private theorem s16 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 263167 := Impossible.stop 3 (by decide +kernel)
private theorem s17 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228224 := Impossible.skip 263167 (by decide +kernel) s16
private theorem s18 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.cases (by decide +kernel) s15 s17
private theorem s19 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s18
private theorem s20 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.cases (by decide +kernel) s13 s19
private theorem s21 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s20
private theorem s22 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s21
private theorem s23 : I [19531, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s22
private theorem s24 : I [131071, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.stop 2 (by decide +kernel)
private theorem s25 : I [131071, 16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s24
private theorem s26 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.stop 2 (by decide +kernel)
private theorem s27 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s26
private theorem s28 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.cases (by decide +kernel) s25 s27
private theorem s29 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s28
private theorem s30 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s29
private theorem s31 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s30
private theorem s32 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s23 s31
private theorem s33 : I [16447, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s32
private theorem s34 : I [131071, 19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.stop 2 (by decide +kernel)
private theorem s35 : I [131071, 19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s34
private theorem s36 : I [19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.stop 2 (by decide +kernel)
private theorem s37 : I [19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s36
private theorem s38 : I [19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.cases (by decide +kernel) s35 s37
private theorem s39 : I [19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s38
private theorem s40 : I [19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s39
private theorem s41 : I [19531, 16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s40
private theorem s42 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s43 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s42
private theorem s44 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s43
private theorem s45 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s44
private theorem s46 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s41 s45
private theorem s47 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s46
private theorem s48 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s33 s47
private theorem s49 : I [16381, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s48
private theorem s50 : I [131071, 19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.stop 2 (by decide +kernel)
private theorem s51 : I [131071, 19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s50
private theorem s52 : I [19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 228223 := Impossible.stop 2 (by decide +kernel)
private theorem s53 : I [19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131072 := Impossible.skip 228223 (by decide +kernel) s52
private theorem s54 : I [19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.cases (by decide +kernel) s51 s53
private theorem s55 : I [19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s54
private theorem s56 : I [19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s55
private theorem s57 : I [19531, 16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s56
private theorem s58 : I [16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s59 : I [16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s58
private theorem s60 : I [16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s59
private theorem s61 : I [16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s60
private theorem s62 : I [16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s57 s61
private theorem s63 : I [16447, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s62
private theorem s64 : I [19531, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s65 : I [19531, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s64
private theorem s66 : I [19531, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s65
private theorem s67 : I [19531, 8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s66
private theorem s68 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s69 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s68
private theorem s70 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s69
private theorem s71 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s67 s70
private theorem s72 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s71
private theorem s73 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s63 s72
private theorem s74 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s73
private theorem s75 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s49 s74
private theorem s76 : I [8191, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16381 (by decide +kernel) s75
private theorem s77 : I [19531, 16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s78 : I [19531, 16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s77
private theorem s79 : I [19531, 16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s78
private theorem s80 : I [16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s81 : I [16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s80
private theorem s82 : I [16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s81
private theorem s83 : I [16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s79 s82
private theorem s84 : I [16447, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s83
private theorem s85 : I [19531, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s86 : I [19531, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s85
private theorem s87 : I [19531, 7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s86
private theorem s88 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s89 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s88
private theorem s90 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s89
private theorem s91 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s87 s90
private theorem s92 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s91
private theorem s93 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s84 s92
private theorem s94 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 16383 := Impossible.skip 16447 (by decide +kernel) s93
private theorem s95 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16383 (by decide +kernel) s94
private theorem s96 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s76 s95
private theorem s97 : I [7927, 1783, 3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s96
private theorem s98 : I [19531, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s99 : I [19531, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.skip 131071 (by decide +kernel) s98
private theorem s100 : I [19531, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s99
private theorem s101 : I [19531, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s100
private theorem s102 : I [37657, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s103 : I [37657, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.skip 131071 (by decide +kernel) s102
private theorem s104 : I [37657, 16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s103
private theorem s105 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s106 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.skip 131071 (by decide +kernel) s105
private theorem s107 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s106
private theorem s108 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s104 s107
private theorem s109 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s108
private theorem s110 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s101 s109
private theorem s111 : I [16447, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s110
private theorem s112 : I [19531, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s113 : I [19531, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s112
private theorem s114 : I [19531, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s113
private theorem s115 : I [37657, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s116 : I [37657, 16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s115
private theorem s117 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s118 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s117
private theorem s119 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s116 s118
private theorem s120 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s119
private theorem s121 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s114 s120
private theorem s122 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s121
private theorem s123 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s111 s122
private theorem s124 : I [16381, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s123
private theorem s125 : I [19531, 16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s126 : I [19531, 16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s125
private theorem s127 : I [19531, 16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s126
private theorem s128 : I [37657, 16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s129 : I [37657, 16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s128
private theorem s130 : I [16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s131 : I [16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s130
private theorem s132 : I [16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s129 s131
private theorem s133 : I [16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s132
private theorem s134 : I [16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s127 s133
private theorem s135 : I [16447, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s134
private theorem s136 : I [19531, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s137 : I [19531, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s136
private theorem s138 : I [19531, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s137
private theorem s139 : I [37657, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s140 : I [37657, 8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s139
private theorem s141 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s142 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s141
private theorem s143 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s140 s142
private theorem s144 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s143
private theorem s145 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s138 s144
private theorem s146 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s145
private theorem s147 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s135 s146
private theorem s148 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s147
private theorem s149 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s124 s148
private theorem s150 : I [8191, 1783, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16381 (by decide +kernel) s149
private theorem s151 : I [19531, 16447, 1783, 3, 5, 7, 19, 31, 223, 991] 78125 := Impossible.stop 2 (by decide +kernel)
private theorem s152 : I [19531, 16447, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.skip 78125 (by decide +kernel) s151
private theorem s153 : I [19531, 16447, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s152
private theorem s154 : I [37657, 16447, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.stop 2 (by decide +kernel)
private theorem s155 : I [16447, 1783, 3, 5, 7, 19, 31, 223, 991] 75315 := Impossible.stop 2 (by decide +kernel)
private theorem s156 : I [16447, 1783, 3, 5, 7, 19, 31, 223, 991] 37658 := Impossible.skip 75315 (by decide +kernel) s155
private theorem s157 : I [16447, 1783, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.cases (by decide +kernel) s154 s156
private theorem s158 : I [16447, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s157
private theorem s159 : I [16447, 1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s153 s158
private theorem s160 : I [16447, 1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s159
private theorem s161 : I [19531, 1783, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s162 : I [19531, 1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s161
private theorem s163 : I [1783, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s164 : I [1783, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s163
private theorem s165 : I [1783, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s162 s164
private theorem s166 : I [1783, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s165
private theorem s167 : I [1783, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s160 s166
private theorem s168 : I [1783, 3, 5, 7, 19, 31, 223, 991] 16383 := Impossible.skip 16447 (by decide +kernel) s167
private theorem s169 : I [1783, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16383 (by decide +kernel) s168
private theorem s170 : I [1783, 3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s150 s169
private theorem s171 : I [1783, 3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s170
private theorem s172 : I [1783, 3, 5, 7, 19, 31, 223, 991] 7927 := Impossible.cases (by decide +kernel) s97 s171
private theorem s173 : I [1783, 3, 5, 7, 19, 31, 223, 991] 7593 := Impossible.skip 7927 (by decide +kernel) s172
private theorem s174 : I [1783, 3, 5, 7, 19, 31, 223, 991] 3797 := Impossible.skip 7593 (by decide +kernel) s173
private theorem s175 : I [1783, 3, 5, 7, 19, 31, 223, 991] 1899 := Impossible.skip 3797 (by decide +kernel) s174
private theorem s176 : I [1783, 3, 5, 7, 19, 31, 223, 991] 1784 := Impossible.move 1899 (by decide +kernel) s175
private theorem s177 : I [19531, 16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s178 : I [19531, 16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s177
private theorem s179 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s180 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s179
private theorem s181 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s178 s180
private theorem s182 : I [16447, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s181
private theorem s183 : I [19531, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s184 : I [19531, 16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s183
private theorem s185 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s186 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s185
private theorem s187 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s184 s186
private theorem s188 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s187
private theorem s189 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s182 s188
private theorem s190 : I [16381, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s189
private theorem s191 : I [19531, 16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s192 : I [19531, 16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s191
private theorem s193 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s194 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s193
private theorem s195 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s192 s194
private theorem s196 : I [16447, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s195
private theorem s197 : I [19531, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s198 : I [19531, 8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s197
private theorem s199 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s200 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s199
private theorem s201 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s198 s200
private theorem s202 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s201
private theorem s203 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s196 s202
private theorem s204 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s203
private theorem s205 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s190 s204
private theorem s206 : I [8191, 7927, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16381 (by decide +kernel) s205
private theorem s207 : I [7927, 3, 5, 7, 19, 31, 223, 991] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s208 : I [7927, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16383 (by decide +kernel) s207
private theorem s209 : I [7927, 3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s206 s208
private theorem s210 : I [7927, 3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s209
private theorem s211 : I [19531, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s212 : I [19531, 16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s211
private theorem s213 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s214 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s213
private theorem s215 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s212 s214
private theorem s216 : I [16447, 16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s215
private theorem s217 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s218 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s217
private theorem s219 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s216 s218
private theorem s220 : I [16381, 8191, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s219
private theorem s221 : I [19531, 16447, 8191, 3, 5, 7, 19, 31, 223, 991] 39063 := Impossible.stop 2 (by decide +kernel)
private theorem s222 : I [19531, 16447, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 39063 (by decide +kernel) s221
private theorem s223 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 37657 := Impossible.stop 2 (by decide +kernel)
private theorem s224 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 19532 := Impossible.skip 37657 (by decide +kernel) s223
private theorem s225 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.cases (by decide +kernel) s222 s224
private theorem s226 : I [16447, 8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s225
private theorem s227 : I [8191, 3, 5, 7, 19, 31, 223, 991] 19531 := Impossible.stop 2 (by decide +kernel)
private theorem s228 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16448 := Impossible.skip 19531 (by decide +kernel) s227
private theorem s229 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16447 := Impossible.cases (by decide +kernel) s226 s228
private theorem s230 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16382 := Impossible.skip 16447 (by decide +kernel) s229
private theorem s231 : I [8191, 3, 5, 7, 19, 31, 223, 991] 16381 := Impossible.cases (by decide +kernel) s220 s230
private theorem s232 : I [8191, 3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16381 (by decide +kernel) s231
private theorem s233 : I [3, 5, 7, 19, 31, 223, 991] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s234 : I [3, 5, 7, 19, 31, 223, 991] 8192 := Impossible.skip 16383 (by decide +kernel) s233
private theorem s235 : I [3, 5, 7, 19, 31, 223, 991] 8191 := Impossible.cases (by decide +kernel) s232 s234
private theorem s236 : I [3, 5, 7, 19, 31, 223, 991] 7928 := Impossible.skip 8191 (by decide +kernel) s235
private theorem s237 : I [3, 5, 7, 19, 31, 223, 991] 7927 := Impossible.cases (by decide +kernel) s210 s236
private theorem s238 : I [3, 5, 7, 19, 31, 223, 991] 7133 := Impossible.skip 7927 (by decide +kernel) s237
private theorem s239 : I [3, 5, 7, 19, 31, 223, 991] 3567 := Impossible.skip 7133 (by decide +kernel) s238
private theorem s240 : I [3, 5, 7, 19, 31, 223, 991] 1784 := Impossible.skip 3567 (by decide +kernel) s239
private theorem s241 : I [3, 5, 7, 19, 31, 223, 991] 1783 := Impossible.cases (by decide +kernel) s176 s240
private theorem s242 : I [3, 5, 7, 19, 31, 223, 991] 920 := Impossible.skip 1783 (by decide +kernel) s241
private theorem s243 : I [3, 5, 7, 19, 31, 223, 991] 2 := Impossible.move 920 (by decide +kernel) s242
theorem ruled : I [3, 5, 7, 19, 31, 223, 991] 2 := s243
end ExceptionalPairCertificate.has991_no4111

namespace ExceptionalPairCertificate
open OMA.UnitaryForest

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem has_1783_of_991 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24≤padicValNat 2 n) (h991 : 991∣n) : 1783∣n := by
  by_contra habs
  obtain ⟨_,h3,h5,h7,h19,h31,h223⟩ := forced257 hn hs hm
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hpz : p≠257) :
      p∈P ↔ p∣n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h=>Nat.dvd_of_mem_primeFactors h.1.2,fun h=>⟨⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp,h,hn.2.ne'⟩⟩,hpz⟩⟩
  have p3 := (memP (by decide +kernel : Nat.Prime 3) (by decide +kernel) (by decide +kernel)).2 h3
  have p5 := (memP (by decide +kernel : Nat.Prime 5) (by decide +kernel) (by decide +kernel)).2 h5
  have p7 := (memP (by decide +kernel : Nat.Prime 7) (by decide +kernel) (by decide +kernel)).2 h7
  have p19 := (memP (by decide +kernel : Nat.Prime 19) (by decide +kernel) (by decide +kernel)).2 h19
  have p31 := (memP (by decide +kernel : Nat.Prime 31) (by decide +kernel) (by decide +kernel)).2 h31
  have p223 := (memP (by decide +kernel : Nat.Prime 223) (by decide +kernel) (by decide +kernel)).2 h223
  have p991 := (memP (by decide +kernel : Nat.Prime 991) (by decide +kernel) (by decide +kernel)).2 h991
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  apply has991_no1783.ruled P C (by norm_num) lo hi
  · intro p hp
    have hgood := allowed C p5 p hp
    have hne : p≠1783 := by
      rintro rfl
      exact habs ((memP (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 hp)
    simp [hgood,hne]
  · refine ⟨?_,by decide +kernel,?_⟩
    · simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
        (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P ∧ 223∈P ∧ 991∈P from
          ⟨p3,p5,p7,p19,p31,p223,p991⟩)
    · intro p hp hlt
      exact (not_lt_of_ge (C.primes p hp).1.two_le hlt).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem has_4111_of_991 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24≤padicValNat 2 n) (h991 : 991∣n) : 4111∣n := by
  by_contra habs
  obtain ⟨_,h3,h5,h7,h19,h31,h223⟩ := forced257 hn hs hm
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hpz : p≠257) :
      p∈P ↔ p∣n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h=>Nat.dvd_of_mem_primeFactors h.1.2,fun h=>⟨⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp,h,hn.2.ne'⟩⟩,hpz⟩⟩
  have p3 := (memP (by decide +kernel : Nat.Prime 3) (by decide +kernel) (by decide +kernel)).2 h3
  have p5 := (memP (by decide +kernel : Nat.Prime 5) (by decide +kernel) (by decide +kernel)).2 h5
  have p7 := (memP (by decide +kernel : Nat.Prime 7) (by decide +kernel) (by decide +kernel)).2 h7
  have p19 := (memP (by decide +kernel : Nat.Prime 19) (by decide +kernel) (by decide +kernel)).2 h19
  have p31 := (memP (by decide +kernel : Nat.Prime 31) (by decide +kernel) (by decide +kernel)).2 h31
  have p223 := (memP (by decide +kernel : Nat.Prime 223) (by decide +kernel) (by decide +kernel)).2 h223
  have p991 := (memP (by decide +kernel : Nat.Prime 991) (by decide +kernel) (by decide +kernel)).2 h991
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  apply has991_no4111.ruled P C (by norm_num) lo hi
  · intro p hp
    have hgood := allowed C p5 p hp
    have hne : p≠4111 := by
      rintro rfl
      exact habs ((memP (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 hp)
    simp [hgood,hne]
  · refine ⟨?_,by decide +kernel,?_⟩
    · simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
        (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P ∧ 223∈P ∧ 991∈P from
          ⟨p3,p5,p7,p19,p31,p223,p991⟩)
    · intro p hp hlt
      exact (not_lt_of_ge (C.primes p hp).1.two_le hlt).elim

theorem has_1783_and_4111_of_991 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24≤padicValNat 2 n) (h991 : 991∣n) : 1783∣n ∧ 4111∣n :=
  ⟨has_1783_of_991 hn hs hm h991,has_4111_of_991 hn hs hm h991⟩

end ExceptionalPairCertificate
