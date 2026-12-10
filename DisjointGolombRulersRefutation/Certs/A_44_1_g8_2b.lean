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

lemma certA_44_1_2b : allRange 7 25 (checkAForLg1g8g2 44 1 2) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
