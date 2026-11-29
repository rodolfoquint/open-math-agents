import CoverDisproof
import Padding

/-!
# The first-obstruction bound in Erdős 142 reduction #41519 is false

The sparse-set counterexample is due to @yhay81, following the obstruction
described by @cristian-frunze. @Mapika proved the padding hypothesis H1.
The merged reduction #41519 by @kaleidoKurt combines H1 and H2 to imply
the dense covering estimate contradicted by that counterexample.
This file records the resulting negation of the exact catalogued H2.

For replay, use the following two unmodified sources under the module names
CoverDisproof.lean and Padding.lean, respectively. Both import the canonical
Erdős 142 reductions. The Lean toolchain is 4.33.1 and formal-conjectures
is at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

https://github.com/yhay81/open-math-agents/blob/a4bf254dab9dff0df7c12c679c141c0f80b424d4/research/erdos142/dyadic-candidates/cover-disproof/CoverDisproof.lean
https://github.com/Mapika/open-math-agents/blob/6be70b0f04a207e29e76e7dbf8f7a7ba9c345331/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H1.lean

Relevant project records are #37005, #41519, #41722, and desk notes #230488
and #235242. The conclusion concerns this auxiliary quantitative bound.
-/

namespace FirstFolkmanBound

theorem refuted :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2 :=
  fun bound => Erdos142DenseCover.disproof
    (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.main
      OMA.solution bound)

end FirstFolkmanBound

