# Refutation of the Disjoint Golomb Rulers Conjecture at (2, 9) and (1, 10) at (2, 9) and (1, 10)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization refuting **Conjecture 1** of:

- B. Xiu, C. Fan, and M. Liang, *On Disjoint Golomb Rulers*, [arXiv:1405.4535](https://arxiv.org/abs/1405.4535) (2014), Section II.A, Conjecture 1 (stated in terms of $|A| = H(I, J)$; $Y(I, J)$ is defined in Section II.C).
- X. Xu, B. Xiu, C. Fan, and M. Liang, *Some constructive results on Disjoint Golomb Rulers*, [arXiv:2409.14409](https://arxiv.org/abs/2409.14409) (2024), Section 2.1, Conjecture 1 (equivalently $Y(I, J) = H(I, J)$, with $Y(I, J)$ defined in Section 2.3).

> **Upstream Lean specification:** The definitions `IsDGRFamily`, `HasDGRIn`, and `IsLeastDGRScope` and the open conjecture statement negated by `not_disjoint_golomb_rulers` (`C01`) come from the upstream Google DeepMind Formal Conjectures specification ([`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean), commit `599cfdfc8758`, Copyright The Formal Conjectures Authors, Apache-2.0; re-stated self-contained in `Challenge.lean` and `Defs.lean` with zero imports of that repository). The Lean 4 definitions (`dgrA0`, `dgrA1`, `ruler0A`, `ruler0B`) and all pure-kernel proofs in this repository are authored here, providing a separate pure-kernel Lean 4 formalization of the prior $(2, 9)$ counterexample (`dgrA0`, $H(2, 9) = 46$; public on 2026-12-02 in `shubhamphal/disjoint-golomb-rulers` and `google-deepmind/formal-conjectures#9022`) and contributing the $(1, 10)$ counterexample (`dgrA1`, $H(1, 10) = 56$).

## Conjecture and Refutation

For positive integers $I, J$, let $H(I, J)$ denote the least positive integer $N$ such that $\{1, \dots, N\}$ contains $I$ pairwise disjoint $J$-mark Golomb rulers (equivalently, finite Sidon subsets of $\mathbb{N}$), and let $Y(I, J)$ denote the least positive integer $N$ such that *every* $N$-element set $A$ of positive integers contains $I$ pairwise disjoint $J$-mark Golomb rulers. Conjecture 1 asserts that $Y(I, J) = H(I, J)$ for all positive integers $I, J$.

We formally verify two explicit finite counterexamples to Conjecture 1 in pure-kernel Lean 4 (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). **Prior work on $(2, 9)$:** the $(2, 9)$ counterexample below ($H(2, 9) = 46$ and $\{1, \dots, 47\} \setminus \{2\}$) was public on 2026-12-02, a week before this finding was discovered on 2026-12-09, in a Lean 4 disproof at [shubhamphal/disjoint-golomb-rulers](https://github.com/shubhamphal/disjoint-golomb-rulers) (created `2026-12-02T08:47:47Z`, counterexample in root commit `9815a677`) and pull request [google-deepmind/formal-conjectures#9022](https://github.com/google-deepmind/formal-conjectures/pull/9022) (opened `2026-12-02T09:00:07Z`). The $(2, 9)$ part of this package provides a separate pure-kernel Lean 4 formalization of that counterexample; the $(1, 10)$ counterexample $\{1, \dots, 58\} \setminus \{3, 56\}$ ($H(1, 10) = 56 < 57 \le Y(1, 10)$) does not appear in the 2026-12-02 $(2, 9)$-only work or in the prior-work sources listed below (external literature-search records are maintained in the companion archive at `https://mathdiscoveries.org/results/disjoint-golomb-rulers-refutation` rather than shipped in this standalone snapshot):

1. **Separate Lean 4 formalization of the prior $(I, J) = (2, 9)$ counterexample (`counterexample_two_nine`):**
   - $H(2, 9) = 46$ (`isLeastDGRScope_two_nine`), with existence upper bound $H(2, 9) \le 46$ (`hasDGRIn_two_nine_Icc46`, proved using the explicit proof witnesses $\{1, 4, 10, 18, 20, 33, 40, 44, 45\}$ and $\{2, 3, 7, 14, 27, 29, 37, 43, 46\}$ in $\{1, \dots, 46\}$; the compared theorem in `Challenge.lean` states the existential `HasDGRIn` claim) and minimality following from the classification of optimal $9$-mark rulers in $\{1, \dots, 45\}$.
   - The $46$-element positive set $\mathrm{dgrA0} = \{1, \dots, 47\} \setminus \{2\}$ admits no pair of disjoint $9$-mark Golomb rulers (`not_hasDGRIn_two_nine_dgrA0`), establishing $Y(2, 9) \ge 47 > 46 = H(2, 9)$.
   - As an intermediate step, we classify all $9$-mark Golomb rulers in $\{0, \dots, 44\}$ (`classify_sidon9_Icc0_44`), showing that only $\{0, 1, 5, 12, 25, 27, 35, 41, 44\}$ and its reflection $\{0, 3, 9, 17, 19, 32, 39, 43, 44\}$ exist, and certify $H(1, 9) = 45$ (`isLeastDGRScope_one_nine`).

2. **Counterexample at $(I, J) = (1, 10)$ (`counterexample_one_ten`):**
   - $H(1, 10) = 56$ (`isLeastDGRScope_one_ten`), proved using the explicit proof witness $\{1, 2, 7, 11, 24, 27, 35, 42, 54, 56\} \subseteq \{1, \dots, 56\}$ (the compared theorem in `Challenge.lean` states the `IsLeastDGRScope` existence-and-minimality claim) together with a pure-kernel nonexistence proof for all intervals $\{1, \dots, M\}$ with $M < 56$.
   - The $56$-element positive set $\mathrm{dgrA1} = \{1, \dots, 58\} \setminus \{3, 56\}$ contains no $10$-mark Golomb ruler (`not_hasDGRIn_one_ten_dgrA1`), establishing $Y(1, 10) \ge 57 > 56 = H(1, 10)$ even in the $I = 1$ case.

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all definitions (`IsSidon`, `IsDGRFamily`, `HasDGRIn`, `IsLeastDGRScope`, `dgrA0`, `dgrA1`, `ruler0A`, `ruler0B`) and the 10 compared theorems (`comparator.json`).
- `Solution.lean`: re-exports the 10 proved theorems from `DisjointGolombRulersRefutation`.
- `DisjointGolombRulersRefutation/Defs.lean`: shared definitions and monotonicity/translation/reflection lemmas.
- `DisjointGolombRulersRefutation/Core.lean`: pure-kernel GMP bitmask engine, soundness proofs, linear gap-sum lower bounds for $9$-mark and $10$-mark Sidon sets, and a difference-uniqueness checker over the $\binom{k}{2} = O(k^2)$ pairwise differences.
- `DisjointGolombRulersRefutation/Certs/`: parallel chunked pure-kernel `decide` certificates (`All29.lean` and `All110.lean`).
- `DisjointGolombRulersRefutation/Refute29.lean`: $(I, J) = (2, 9)$ refutation, `classify_sidon9_Icc0_44`, `isLeastDGRScope_one_nine`, `isLeastDGRScope_two_nine`, and `not_disjoint_golomb_rulers`.
- `DisjointGolombRulersRefutation/Refute110.lean`: $H(1, 10) = 56$ and $(I, J) = (1, 10)$ refutation.
- `DisjointGolombRulersRefutation/Sanity.lean`: 15 standalone build-checked theorems built alongside (not imported into) `Verify.lean` (7 positive tests, 7 negative tests, and 1 hypothesis-satisfiability witness `classify_sidon9_Icc0_44_nonvacuous`, matching both declaration prefixes and `DisjointGolombRulersRefutation/receipt.json`). Separate from those 15 theorems, the companion verification dossier witness tables track that 1 hypothesis-satisfiability witness (`Sanity.lean`) together with the 2 closed cardinality equalities `dgrA0_card` (`Refute29.lean`) and `dgrA1_card` (`Refute110.lean`) audited directly in `Verify.lean` / `axioms.out`.
- `DisjointGolombRulersRefutation/Verify.lean`: `#print axioms` audit over the public theorems and lemmas explicitly listed in `DisjointGolombRulersRefutation/Verify.lean`.

## Prior Work and Antecedents

- B. Xiu, C. Fan, and M. Liang, *On Disjoint Golomb Rulers*, [arXiv:1405.4535](https://arxiv.org/abs/1405.4535) (2014): Section I defines $H(I, J)$; Section II.A poses Conjecture 1 in terms of $|A| = H(I, J)$; Section II.C defines $Y(I, J)$ (yielding the equivalent statement $Y(I, J) = H(I, J)$ for all positive integers $I, J$).
- X. Xu, B. Xiu, C. Fan, and M. Liang, *Some constructive results on Disjoint Golomb Rulers*, [arXiv:2409.14409](https://arxiv.org/abs/2409.14409) (2024): Section 2.1 restates Conjecture 1 as open; Section 2.3 defines $Y(I, J)$ and rewrites Conjecture 1 as $Y(I, J) = H(I, J)$; Section 3 establishes constructive bounds for $H(I, J)$.
- **Prior Lean 4 refutation at $(2, 9)$ (2026-12-02):** [shubhamphal/disjoint-golomb-rulers](https://github.com/shubhamphal/disjoint-golomb-rulers) (created `2026-12-02T08:47:47Z`, root commit `9815a677`) and [google-deepmind/formal-conjectures#9022](https://github.com/google-deepmind/formal-conjectures/pull/9022) (opened `2026-12-02T09:00:07Z`) disprove Conjecture 1 in Lean 4 at $(2, 9)$ using the same $46$-element witness $\{1, \dots, 47\} \setminus \{2\}$ and $H(2, 9) = 46$. That work precedes our 2026-12-09 discovery by one week and treats $(2, 9)$ only; our $(1, 10)$ counterexample $\{1, \dots, 58\} \setminus \{3, 56\}$ does not appear in that work or in the other prior-work sources listed here (external search logs are held in the companion archive rather than shipped in this snapshot).
- Y. Yu, concurrent Zenodo preprints produced by AI systems (API metadata and abstracts consulted; written proofs, not formalized in Lean, each stating the full conjecture remains open) stating positive partial results for Conjecture 1 at large $I$, excluding the small-$I$ counterexamples at $(2, 9)$ (public on 2026-12-02, credited above) and $(1, 10)$: [doi:10.5281/zenodo.24712274](https://doi.org/10.5281/zenodo.24712274) (2026-12-01; $J \ge 3$ and $I \ge I_0(J)$, plus trivial $J \le 2$), [doi:10.5281/zenodo.24727787](https://doi.org/10.5281/zenodo.24727787) (2026-12-01; $J \ge 3$ and $I \ge 1000 J^2$), [doi:10.5281/zenodo.24750211](https://doi.org/10.5281/zenodo.24750211) (2026-12-02; $J \ge 3$ and $I \ge 10^4 J^2$), and [doi:10.5281/zenodo.24801610](https://doi.org/10.5281/zenodo.24801610) (2026-12-03; $J \le 3$, $(I, J) = (1, 4)$, or $J \ge 4$ with $I \ge 12(J - 1)(J - 2) + 1$, giving $I \ge 673$ at $J = 9$ and $I \ge 865$ at $J = 10$).
- T. Kløve, *Bounds and constructions of disjoint sets of distinct difference sets*, IEEE Trans. Inform. Theory **36** (1990), no. 1, 184–190, [doi:10.1109/18.50389](https://doi.org/10.1109/18.50389), Zbl 0702.94011: interval-scope bounds for disjoint Golomb rulers.
- J. B. Shearer, *Some new optimum Golomb rulers*, IEEE Trans. Inform. Theory **36** (1990), no. 1, 183–184, [doi:10.1109/18.50388](https://doi.org/10.1109/18.50388): classical exhaustive search for optimal single Golomb rulers.
- A. Dollas, W. T. Rankin, and D. McCracken, *A new algorithm for Golomb ruler derivation and proof of the 19 mark ruler*, IEEE Trans. Inform. Theory **44** (1998), no. 1, 379–382, [doi:10.1109/18.651068](https://doi.org/10.1109/18.651068): classical algorithmic derivation and proof of optimal Golomb rulers.
- J. B. Shearer, *Some new disjoint Golomb rulers*, IEEE Trans. Inform. Theory **44** (1998), 3151–3153, [doi:10.1109/18.737546](https://doi.org/10.1109/18.737546), Zbl 0930.05019, and OEIS [A003022](https://oeis.org/A003022) (optimal Golomb ruler lengths), [A036501](https://oeis.org/A036501) (counts of inequivalent optimal Golomb rulers), and [A106683](https://oeis.org/A106683) (lexicographically earliest optimal Golomb rulers).
- J. Komlós, M. Sulyok, and E. Szemerédi, *Linear problems in combinatorial number theory*, Acta Math. Acad. Sci. Hungar. **26** (1975), 113–121, [doi:10.1007/BF01895954](https://doi.org/10.1007/BF01895954), Zbl 0303.10058: proves every $n$-element set of integers contains a Sidon subset of size $c n^{1/2}$ (addressing Erdős's worst-case interval conjecture).
- N. Alon and P. Erdős, *An application of graph theory to additive number theory*, European J. Combin. **6** (1985), no. 3, 201–203, [doi:10.1016/S0195-6698(85)80027-5](https://doi.org/10.1016/S0195-6698(85)80027-5): studied how many Sidon ($B_2$) sets are needed to partition a finite $B_2^*[g]$ set (quoted in O'Bryant 2004, §7, p. 16, ref. [34]).
- H. L. Abbott, *Sidon sets*, Canad. Math. Bull. **33** (1990), no. 3, 335–341, [doi:10.4153/CMB-1990-056-6](https://doi.org/10.4153/CMB-1990-056-6): improves the Sidon-subset constant for arbitrary $n$-element integer sets to $c < 2/25$.
- I. Z. Ruzsa, *Solving a linear equation in a set of integers. II*, Acta Arith. **72** (1995), 385–397, [doi:10.4064/aa-72-4-385-397](https://doi.org/10.4064/aa-72-4-385-397), Zbl 1044.11617: general linear-equation transfer bound quoted in Xu–Xiu–Fan–Liang (2024) as $Y(1, J) \le H(1, 5J)$.
- R. Riblet, *Sidon sets in a union of intervals*, Acta Math. Hungar. **167** (2022), no. 2, 533–547, [doi:10.1007/s10474-022-01246-x](https://doi.org/10.1007/s10474-022-01246-x): asymptotic bounds on the largest Sidon subset of a disjoint union of two intervals.
- J. Ma and Q. Tang, *Largest Sidon subsets in weak Sidon sets*, [arXiv:2602.23282](https://arxiv.org/abs/2602.23282) (2026): determines the exact minimum size $\lceil (n+1)/2 \rceil$ of a largest Sidon subset in an $n$-element weak Sidon set.
- A. Bailleul and R. Riblet, *On the largest Sidon subset in a finite subset of $\mathbb{R}^N$*, [arXiv:2605.03181](https://arxiv.org/abs/2605.03181) (2026); European J. Combin. **139** (2027), 104443, [doi:10.1016/j.ejc.2026.104443](https://doi.org/10.1016/j.ejc.2026.104443): proves every $n$-element subset of $\mathbb{Z}$ (and $\mathbb{R}^N$) contains a Sidon subset of size $\ge (1/(3\sqrt{3}) + o(1))\sqrt{n}$ toward Erdős's asymptotic conjecture.
- S. Sidon, *Ein Satz über trigonometrische Polynome und seine Anwendung in der Theorie der Fourier-Reihen*, Math. Ann. **106** (1932), 536–539, [doi:10.1007/BF01455900](https://doi.org/10.1007/BF01455900), JFM 58.0268.06: originates Sidon sets.
- J. Singer, *A theorem in finite projective geometry and some applications to number theory*, Trans. Amer. Math. Soc. **43** (1938), 377–385, [doi:10.2307/1990067](https://doi.org/10.2307/1990067), Zbl 0019.00502: projective-plane Sidon constructions giving $H(1, J) \le (1 + o(1)) J^2$.
- P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related problems*, J. London Math. Soc. **s1-16** (1941), 212–215, [doi:10.1112/jlms/s1-16.4.212](https://doi.org/10.1112/jlms/s1-16.4.212), Zbl 0061.07301: classical asymptotic upper bound on Sidon sets in $\{1, \dots, N\}$.
- K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron. J. Combin. DS11 (2004), [arXiv:math/0407117](https://arxiv.org/abs/math/0407117), Zbl 1142.11312: survey of Sidon sets and Golomb rulers, including the classical stride-by-stride triangular-sum bound (§4.1, Theorem 5, pp. 10–11) and the complete table of shortest Sidon sequences through $k = 10$ (§4.1, Figure 5, p. 12, citing Martin and O'Bryant, 2004).
- The mathlib Community, *The Lean Mathematical Library*, Proc. CPP 2020, 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824), [arXiv:1910.09336](https://arxiv.org/abs/1910.09336): formalization library used by this package.
- Google DeepMind `formal-conjectures` (`google-deepmind/formal-conjectures@599cfdfc8758`, [FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean), Copyright The Formal Conjectures Authors, Apache-2.0): upstream Lean 4 specification of `IsDGRFamily`, `HasDGRIn`, `IsLeastDGRScope`, and the open conjecture statement (without proof). This package adapts that specification self-contained in `Challenge.lean` and `Defs.lean` (importing no code from `formal-conjectures`), provides a separate pure-kernel Lean 4 formalization of the prior `(2, 9)` counterexample (`dgrA0`, $H(2, 9) = 46$; credited above to `shubhamphal/disjoint-golomb-rulers` and `google-deepmind/formal-conjectures#9022`), and contributes the `(1, 10)` counterexample (`dgrA1`, $H(1, 10) = 56$), optimal-ruler classifications, and all pure-kernel proofs in this repository: `C01` (`not_disjoint_golomb_rulers`, in `Refute29.lean`) directly negates the upstream conjecture statement via the `(2, 9)` counterexample (`C02`), while `Refute110.lean` separately proves the `(1, 10)` counterexample (`C03`, `counterexample_one_ten`).

## Formalization Scope and Verification Status

- **Claims formalized in Lean 4:** 10 of 10 claims (`C01`–`C10`) are proved in pure-kernel Lean 4 (`v4.35.0`) and listed in `comparator.json` alongside their `Challenge.lean` specifications (companion archive: `https://mathdiscoveries.org/results/disjoint-golomb-rulers-refutation`).
- **Axioms:** standard Lean/Mathlib axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry` in `Solution.lean` and all audited library declarations, zero `native_decide`, zero custom axioms.
- **Disclosure:** This formalization and accompanying proof artifacts were generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

## Building and Replaying Checks

From the repository root (which contains `lakefile.toml` and `comparator.json`, pinned to `leanprover/lean4:v4.35.0` and Mathlib `v4.35.0` in `lean-toolchain` and `lake-manifest.json`), fetch the Mathlib cache, compile the proof library together with `Challenge`, `Solution`, and all `15` standalone theorems in `Sanity.lean` (`7` positive tests, `7` negative tests, and the hypothesis-satisfiability witness `classify_sidon9_Icc0_44_nonvacuous`), and run `#print axioms` across the `242` declarations listed in `Verify.lean`:

```bash
lake exe cache get
lake build DisjointGolombRulersRefutation Challenge Solution DisjointGolombRulersRefutation.Sanity
lake env lean DisjointGolombRulersRefutation/Verify.lean
```

### Checking `Challenge` against `Solution` (`comparator.json`)

Compiling `Challenge` and `Solution` separately does not verify that their declarations agree. After `lake build` succeeds, verify all `8` shared definitions (universe parameters, types, and bodies) and all `10` theorem names listed in `comparator.json` (universe parameters, kernel `Expr` types, theorem kind, and transitive axioms restricted to `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`) directly in Lean `v4.35.0` with no extra dependencies:

```bash
lake env lean --stdin <<'EOF'
import Lean.CoreM
import Lean.Data.Json
import Lean.Util.CollectAxioms
open Lean

def checkComparator : IO Unit := do
  let defs := [
    "DisjointGolombRulersRefutation.IsSidon",
    "DisjointGolombRulersRefutation.IsDGRFamily",
    "DisjointGolombRulersRefutation.HasDGRIn",
    "DisjointGolombRulersRefutation.IsLeastDGRScope",
    "DisjointGolombRulersRefutation.dgrA0",
    "DisjointGolombRulersRefutation.dgrA1",
    "DisjointGolombRulersRefutation.ruler0A",
    "DisjointGolombRulersRefutation.ruler0B"
  ]
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let chMod := (← IO.ofExcept (cfg.getObjValAs? String "challenge_module")).toName
  let solMod := (← IO.ofExcept (cfg.getObjValAs? String "solution_module")).toName
  let thms := (← IO.ofExcept (cfg.getObjValAs? (List String) "theorem_names")).map String.toName
  let allowed := (← IO.ofExcept (cfg.getObjValAs? (List String) "permitted_axioms")).map String.toName
  initSearchPath (← findSysroot)
  let chEnv ← importModules #[{ module := chMod }] {}
  let solEnv ← importModules #[{ module := solMod }] {}
  for d in defs.map String.toName do
    let some (.defnInfo ci) := chEnv.find? d | throw <| IO.userError s!"missing def in {chMod}: {d}"
    let some (.defnInfo si) := solEnv.find? d | throw <| IO.userError s!"missing def in {solMod}: {d}"
    if ci.levelParams != si.levelParams || ci.type != si.type || ci.value != si.value then
      throw <| IO.userError s!"def mismatch: {d}"
  for t in thms do
    let some (.thmInfo ci) := chEnv.find? t | throw <| IO.userError s!"missing thm in {chMod}: {t}"
    let some (.thmInfo si) := solEnv.find? t | throw <| IO.userError s!"missing thm in {solMod}: {t}"
    if ci.levelParams != si.levelParams || ci.type != si.type then
      throw <| IO.userError s!"thm type mismatch: {t}"
    let (axs, _) ← Core.CoreM.toIO (collectAxioms t)
      { fileName := "<comparator>", fileMap := default } { env := solEnv }
    for ax in axs do
      if !allowed.contains ax then
        throw <| IO.userError s!"disallowed axiom in {t}: {ax}"
  IO.println s!"OK: {defs.length} definitions and {thms.length} theorem types/axioms match."

#eval checkComparator
EOF
```

Expected output: `OK: 8 definitions and 10 theorem types/axioms match.` (matching the `18` compared objects and `0` mismatches recorded under `kernel_audit` in `DisjointGolombRulersRefutation/receipt.json`). This script checks strict kernel `Expr` equality against the local Lean `v4.35.0` build (verified on a minimal `Challenge`/`Solution` fixture with Lean `v4.35.0`).

### External Palomar Comparator

`lakefile.toml` pins only Mathlib `v4.35.0` and does not declare the external Palomar `comparator` extension as a dependency; this formalization is published in the Palomar Registry (see the companion archive at `https://mathdiscoveries.org/results/disjoint-golomb-rulers-refutation` for the registry record). In an environment where the Palomar `comparator` Lake tool for `leanprover/lean4:v4.35.0` is installed, invoke it on the same `10`-theorem manifest (`enable_nanoda: false`):

```bash
lake comparator --inadvisably-no-sandbox --config comparator.json
```

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
