/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DisjointGolombRulersRefutation.Core

@[expose] public section

namespace DisjointGolombRulersRefutation.Certs

open DisjointGolombRulersRefutation.Core

lemma certB_7 : checkBForG1 7 = true := by decide +kernel
lemma certB_8 : checkBForG1 8 = true := by decide +kernel
lemma certB_9 : checkBForG1 9 = true := by decide +kernel
lemma certB_10 : checkBForG1 10 = true := by decide +kernel
lemma certB_11 : checkBForG1 11 = true := by decide +kernel
lemma certB_12 : checkBForG1 12 = true := by decide +kernel
lemma certB_13 : checkBForG1 13 = true := by decide +kernel
lemma certB_14 : checkBForG1 14 = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
