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

lemma c10_2_56_1_5_p1 : allRange 3 10 (check10ForLg1g9g2 2 56 1 5) = true := by decide +kernel
lemma c10_2_56_1_5_p2 : allRange 11 17 (check10ForLg1g9g2 2 56 1 5) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
