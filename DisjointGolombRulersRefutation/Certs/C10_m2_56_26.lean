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

lemma c10_2_56_4_2_p1 : allRange 6 17 (check10ForLg1g9g2 2 56 4 2) = true := by decide +kernel

end DisjointGolombRulersRefutation.Certs
