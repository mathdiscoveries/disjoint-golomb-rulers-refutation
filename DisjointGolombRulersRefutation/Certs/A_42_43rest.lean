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

lemma certA_42_1 : checkAForLg1 42 1 = true := by decide +kernel
lemma certA_42_2 : checkAForLg1 42 2 = true := by decide +kernel
lemma certA_43_2 : checkAForLg1 43 2 = true := by decide +kernel
lemma certA_43_3 : checkAForLg1 43 3 = true := by decide +kernel
lemma certA_43_4 : checkAForLg1 43 4 = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
