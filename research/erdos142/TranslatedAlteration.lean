import TranslatedAlterationCore
import TranslatedCover

/-! Actual translated-cover alteration using the validated public iterator
from #41871. The iterator's original credit is @Pixelstorm44, source6a62abd9;
its unchanged proof body is exposed in TranslatedCover. The alteration
stopping time and residual enumeration are in TranslatedAlterationCore. -/

namespace TranslatedExtremizer
open Finset Real

/-- A full translation cover with cost depending on the extremizer size.
This needs only nonempty A⊆[1,N], not the progression-free property. -/
theorem cover_alteration {N : ℕ} (hN : 2≤N) {A : Finset ℕ}
    (hA : A⊆Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ→ℕ,
      (q : ℝ)*A.card≤2*N*log (A.card : ℝ)+A.card+N ∧
      (q : ℝ)*A.card≤2*N*(1+log (A.card : ℝ)) ∧
      ∀ x∈Icc 1 N, ∃ i < q, ∃ y∈A, x+s i=y+t i :=
  cover_alteration_of_iterate hN hA ha (iterateCover hN hA)

end TranslatedExtremizer
