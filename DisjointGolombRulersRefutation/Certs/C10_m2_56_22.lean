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

lemma c10_2_56_3_2_p2 : allRange 8 20 (check10ForLg1g9g2 2 56 3 2) = true := by decide +kernel
lemma c10_2_56_3_3 : allRange 1 17 (check10ForLg1g9g2 2 56 3 3) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
