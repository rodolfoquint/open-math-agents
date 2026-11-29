import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-!
# Finite candidates for the five-supplier in the stripped exponent-eleven balance

The balance and its closure/unique-source/square-free consequences are due to
@adammcarter and the normalization to @studer/#35627 and @npnelson/#40320.
The independent finite closure calculation below excludes 53 of 86 candidates.
It does not assert that any surviving model exists. The bound p < 2433 is an
explicit input; its separate weighted proof is not assumed or copied here.
-/

namespace Erdos1052SupplierFive

private theorem candidate_chunk_0 : ∀ j : Fin 16, 16 * 0 + j.val < 244 →
    (10 * (16 * 0 + j.val) - 1).Prime →
    10 * (16 * 0 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_1 : ∀ j : Fin 16, 16 * 1 + j.val < 244 →
    (10 * (16 * 1 + j.val) - 1).Prime →
    10 * (16 * 1 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_2 : ∀ j : Fin 16, 16 * 2 + j.val < 244 →
    (10 * (16 * 2 + j.val) - 1).Prime →
    10 * (16 * 2 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_3 : ∀ j : Fin 16, 16 * 3 + j.val < 244 →
    (10 * (16 * 3 + j.val) - 1).Prime →
    10 * (16 * 3 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_4 : ∀ j : Fin 16, 16 * 4 + j.val < 244 →
    (10 * (16 * 4 + j.val) - 1).Prime →
    10 * (16 * 4 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_5 : ∀ j : Fin 16, 16 * 5 + j.val < 244 →
    (10 * (16 * 5 + j.val) - 1).Prime →
    10 * (16 * 5 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_6 : ∀ j : Fin 16, 16 * 6 + j.val < 244 →
    (10 * (16 * 6 + j.val) - 1).Prime →
    10 * (16 * 6 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_7 : ∀ j : Fin 16, 16 * 7 + j.val < 244 →
    (10 * (16 * 7 + j.val) - 1).Prime →
    10 * (16 * 7 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_8 : ∀ j : Fin 16, 16 * 8 + j.val < 244 →
    (10 * (16 * 8 + j.val) - 1).Prime →
    10 * (16 * 8 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_9 : ∀ j : Fin 16, 16 * 9 + j.val < 244 →
    (10 * (16 * 9 + j.val) - 1).Prime →
    10 * (16 * 9 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_10 : ∀ j : Fin 16, 16 * 10 + j.val < 244 →
    (10 * (16 * 10 + j.val) - 1).Prime →
    10 * (16 * 10 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_11 : ∀ j : Fin 16, 16 * 11 + j.val < 244 →
    (10 * (16 * 11 + j.val) - 1).Prime →
    10 * (16 * 11 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_12 : ∀ j : Fin 16, 16 * 12 + j.val < 244 →
    (10 * (16 * 12 + j.val) - 1).Prime →
    10 * (16 * 12 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_13 : ∀ j : Fin 16, 16 * 13 + j.val < 244 →
    (10 * (16 * 13 + j.val) - 1).Prime →
    10 * (16 * 13 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_14 : ∀ j : Fin 16, 16 * 14 + j.val < 244 →
    (10 * (16 * 14 + j.val) - 1).Prime →
    10 * (16 * 14 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem candidate_chunk_15 : ∀ j : Fin 16, 16 * 15 + j.val < 244 →
    (10 * (16 * 15 + j.val) - 1).Prime →
    10 * (16 * 15 + j.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by decide +kernel

private theorem arithmetic_candidates {p : ℕ} (hp : p.Prime) (hlt : p < 2433)
    (hd : 5 ∣ p + 1) : p ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hmod : p % 10 = 9 := by omega
  let j := p / 10 + 1
  have hj : j < 244 := by dsimp [j]; omega
  have heq : p = 10 * j - 1 := by dsimp [j]; omega
  have hall : ∀ k : Fin 16, ∀ i : Fin 16, 16 * k.val + i.val < 244 →
      (10 * (16 * k.val + i.val) - 1).Prime →
      10 * (16 * k.val + i.val) - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by
    intro k
    fin_cases k
    · exact candidate_chunk_0
    · exact candidate_chunk_1
    · exact candidate_chunk_2
    · exact candidate_chunk_3
    · exact candidate_chunk_4
    · exact candidate_chunk_5
    · exact candidate_chunk_6
    · exact candidate_chunk_7
    · exact candidate_chunk_8
    · exact candidate_chunk_9
    · exact candidate_chunk_10
    · exact candidate_chunk_11
    · exact candidate_chunk_12
    · exact candidate_chunk_13
    · exact candidate_chunk_14
    · exact candidate_chunk_15
  have cert (i : Fin 244) : (10 * i.val - 1).Prime →
      10 * i.val - 1 ∈ ({19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269, 349, 359, 379, 389, 409, 419, 439, 449, 479, 499, 509, 569, 599, 619, 659, 709, 719, 739, 769, 809, 829, 839, 859, 919, 929, 1009, 1019, 1039, 1049, 1069, 1109, 1129, 1229, 1249, 1259, 1279, 1289, 1319, 1399, 1409, 1429, 1439, 1459, 1489, 1499, 1549, 1559, 1579, 1609, 1619, 1669, 1699, 1709, 1759, 1789, 1879, 1889, 1949, 1979, 1999, 2029, 2039, 2069, 2089, 2099, 2129, 2179, 2239, 2269, 2309, 2339, 2389, 2399} : Finset ℕ) := by
    have he : 16 * (i.val / 16) + i.val % 16 = i.val := by omega
    have hh := hall ⟨i.val / 16, by omega⟩ ⟨i.val % 16, Nat.mod_lt _ (by decide +kernel)⟩
    simp only [he] at hh
    exact hh i.isLt
  rw [heq] at hp ⊢
  exact cert ⟨j, hj⟩ hp

theorem small_supplier_candidates {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p + 1 → c ∣ r + 1 → p = r)
    (square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ¬ c * c ∣ p + 1)
    {p : ℕ} (hp : p ∈ Q) (hlt : p < 2433) (hd : 5 ∣ p + 1) :
    p ∈ ({19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659, 709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759, 1879, 1979, 2069, 2129} : Finset ℕ) := by
  have h5 : 5 ∈ Q := step 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp hd
  have cases := arithmetic_candidates (hQ p hp).1 hlt hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 139 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 149 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 199 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 349 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 379 hp (by decide +kernel)
    have bad : 379 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 379 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have h13 : 13 ∈ Q := step 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) 389 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 h13 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have h41 : 41 ∈ Q := step 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) 409 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 41 h41 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 419 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (by decide +kernel)
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 449 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 499 hp (by decide +kernel)).elim
  · have bad : 17 ∈ Q := step 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) 509 hp (by decide +kernel)
    exact ((hQ 17 bad).2.2.2.2 rfl).elim
  · have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 569 hp (by decide +kernel)
    have bad : 569 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 569 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 599 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · have h37 : 37 ∈ Q := step 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) 739 hp (by decide +kernel)
    have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 37 h37 (by decide +kernel)
    have bad : 739 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 739 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 769 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (by decide +kernel)
  · have h83 : 83 ∈ Q := step 83 (by decide +kernel) (by decide +kernel) (by decide +kernel) 829 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 83 h83 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 839 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · have h101 : 101 ∈ Q := step 101 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1009 hp (by decide +kernel)
    have bad : 17 ∈ Q := step 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) 101 h101 (by decide +kernel)
    exact ((hQ 17 bad).2.2.2.2 rfl).elim
  · have bad : 17 ∈ Q := step 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1019 hp (by decide +kernel)
    exact ((hQ 17 bad).2.2.2.2 rfl).elim
  · have h13 : 13 ∈ Q := step 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1039 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 h13 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1049 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · have h37 : 37 ∈ Q := step 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1109 hp (by decide +kernel)
    have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 37 h37 (by decide +kernel)
    have bad : 1109 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1109 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have h113 : 113 ∈ Q := step 113 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1129 hp (by decide +kernel)
    have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 113 h113 (by decide +kernel)
    have bad : 1129 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1129 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have h41 : 41 ∈ Q := step 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1229 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 41 h41 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1249 hp (by decide +kernel)).elim
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1259 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1399 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · have h11 : 11 ∈ Q := step 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1429 hp (by decide +kernel)
    have h13 : 13 ∈ Q := step 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1429 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 h13 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (by decide +kernel)
  · have h73 : 73 ∈ Q := step 73 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1459 hp (by decide +kernel)
    have h37 : 37 ∈ Q := step 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) 73 h73 (by decide +kernel)
    have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 37 h37 (by decide +kernel)
    have bad : 1459 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1459 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have h149 : 149 ∈ Q := step 149 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1489 hp (by decide +kernel)
    exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 149 h149 (by decide +kernel)).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1499 hp (by decide +kernel)).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1549 hp (by decide +kernel)).elim
  · have h13 : 13 ∈ Q := step 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1559 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 h13 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have h79 : 79 ∈ Q := step 79 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1579 hp (by decide +kernel)
    have bad : 1579 = 79 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1579 hp 79 h79 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1609 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (by decide +kernel)
  · have h167 : 167 ∈ Q := step 167 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1669 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 167 h167 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1699 hp (by decide +kernel)).elim
  · have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1709 hp (by decide +kernel)
    have bad : 1709 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1709 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · exact (by decide +kernel)
  · have h179 : 179 ∈ Q := step 179 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1789 hp (by decide +kernel)
    have bad : 1789 = 179 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1789 hp 179 h179 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · exact (by decide +kernel)
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1889 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1949 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 1999 hp (by decide +kernel)).elim
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2029 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have bad : 17 ∈ Q := step 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2039 hp (by decide +kernel)
    exact ((hQ 17 bad).2.2.2.2 rfl).elim
  · exact (by decide +kernel)
  · have h11 : 11 ∈ Q := step 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2089 hp (by decide +kernel)
    have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2089 hp (by decide +kernel)
    have bad : 2089 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2089 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2099 hp (by decide +kernel)).elim
  · exact (by decide +kernel)
  · have h109 : 109 ∈ Q := step 109 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2179 hp (by decide +kernel)
    have h11 : 11 ∈ Q := step 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) 109 h109 (by decide +kernel)
    have bad : 2179 = 109 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2179 hp 109 h109 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2239 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have h227 : 227 ∈ Q := step 227 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2269 hp (by decide +kernel)
    have h19 : 19 ∈ Q := step 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) 227 h227 (by decide +kernel)
    have bad : 2269 = 19 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2269 hp 19 h19 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2309 hp (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have h13 : 13 ∈ Q := step 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2339 hp (by decide +kernel)
    have bad : 7 ∈ Q := step 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 h13 (by decide +kernel)
    exact ((hQ 7 bad).2.2.2.1 rfl).elim
  · have h239 : 239 ∈ Q := step 239 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2389 hp (by decide +kernel)
    have bad : 2389 = 239 := unique 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2389 hp 239 h239 (by decide +kernel) (by decide +kernel)
    norm_num at bad
  · exact (square 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 2399 hp (by decide +kernel)).elim

theorem normalized_supplier_candidates {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p)
    {p : ℕ} (hp : p ∈ Q) (hlt : p < 2433) (hd : 5 ∣ p+1) :
    p ∈ ({19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659, 709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759, 1879, 1979, 2069, 2129} : Finset ℕ) := by
  have hP : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have hh : c ∣ 3 ^ 8 := by norm_num at hd ⊢; exact hd
    have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hh)
    simp [he]
  obtain ⟨step, _, unique, _, _, square, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  exact small_supplier_candidates hQ
    (fun c hc hc2 hc3 => step c hc hc2 (by simpa using hc3))
    (fun c hc hc2 hc3 => unique c hc hc2 (by simpa using hc3))
    (fun c hc hc2 hc3 => square c hc hc2 (by simpa using hc3)) hp hlt hd

theorem normalized_supplier_candidates_1876 {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p)
    {p : ℕ} (hp : p ∈ Q) (hlt : p < 1876) (hd : 5 ∣ p+1) :
    p ∈ ({19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659, 709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759} : Finset ℕ) := by
  have h := normalized_supplier_candidates hQ E hp (by omega) hd
  have hh : p ∈ ({19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659, 709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759, 1879, 1979, 2069, 2129} : Finset ℕ).filter (fun q => q < 1876) := Finset.mem_filter.mpr ⟨h, hlt⟩
  have he : ({19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659, 709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759, 1879, 1979, 2069, 2129} : Finset ℕ).filter (fun q => q < 1876) = ({19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659, 709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759} : Finset ℕ) := by decide +kernel
  rwa [he] at hh

end Erdos1052SupplierFive
