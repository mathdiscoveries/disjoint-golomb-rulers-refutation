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

lemma certA_44_3 : checkAForLg1 44 3 = true := by decide +kernel
lemma certA_44_4 : checkAForLg1 44 4 = true := by decide +kernel
lemma certA_44_5 : checkAForLg1 44 5 = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
