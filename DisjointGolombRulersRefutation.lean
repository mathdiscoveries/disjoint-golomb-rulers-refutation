/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Defs
public import DisjointGolombRulersRefutation.Core
public import DisjointGolombRulersRefutation.Refute29
public import DisjointGolombRulersRefutation.Refute110

/-!
# Refutation of the Disjoint Golomb Rulers Conjecture (`DisjointGolombRulersRefutation`)

Pure-kernel Lean 4 (`v4.35.0`) formalization refuting Conjecture 1 of
B. Xiu, C. Fan, and M. Liang (*On Disjoint Golomb Rulers*, arXiv:1405.4535, 2014) and
X. Xu, B. Xiu, C. Fan, and M. Liang (*Some constructive results on Disjoint Golomb Rulers*,
arXiv:2409.14409, 2024) at both `(I, J) = (2, 9)` (`dgrA0 = [1, 47] \ {2}`) and
`(I, J) = (1, 10)` (`dgrA1 = [1, 58] \ {3, 56}`), together with pure-kernel certifications
of `H(1, 9) = 45` (unique optimal 9-mark ruler up to reflection), `H(2, 9) = 46`, and
`H(1, 10) = 56`.
-/
