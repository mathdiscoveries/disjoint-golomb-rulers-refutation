r"""Hermetic exact computation script for the disjoint Golomb rulers refutation.

Independently verifies from scratch (zero reads of manuscript source files):
1. Witness Golomb rulers for H(1, 9) <= 45, H(2, 9) <= 46, and H(1, 10) <= 56.
2. Exact exhaustive enumeration of normalized 9-mark Golomb rulers (span <= 46)
   and normalized 10-mark Golomb rulers (span <= 57) via the outside-in linear
   gap-sum pruned search matching DisjointGolombRulersRefutation.Core.
3. Exact ruler and disjoint-pair counts in {1..45}, {1..46}, dgrA0 = {1..47}\{2},
   {1..56}, {1..58}, and dgrA1 = {1..58}\{3, 56}, including collision marks.
4. Outside-in search-tree node counts for the six measured rows across the five named certificate groups (splitting Mode 2 into 2a and 2b):
   Fact A (9-mark, 42 <= L <= 44), Fact B (9-mark, L = 45, avoiding forbB), and the
   10-mark modes 0 (L <= 54), 1 (L = 55, avoiding {1, 54}), and 2 (L in {56, 57},
   avoiding {2, 55}).
"""

from ouropen_emit import Emitter


def is_golomb_ruler(marks: list[int]) -> bool:
    """Return True iff sorted strictly increasing marks form a Sidon / Golomb ruler."""
    if len(marks) != len(set(marks)):
        return False
    s = sorted(marks)
    diffs = set()
    for i in range(len(s)):
        for j in range(i + 1, len(s)):
            d = s[j] - s[i]
            if d in diffs:
                return False
            diffs.add(d)
    return True


def positive_diffs(marks: list[int]) -> list[int]:
    """Return sorted list of all positive pairwise differences of marks."""
    s = sorted(marks)
    return sorted(s[j] - s[i] for i in range(len(s)) for j in range(i + 1, len(s)))


def _add_mark(x: int, placed: list[int], mask: int) -> int:
    """Try adding mark x to placed with bitmask of used differences; return -1 on clash."""
    u = mask
    for m in placed:
        bit = 1 << abs(x - m)
        if u & bit:
            return -1
        u |= bit
    return u


def search_sidon9(max_L: int, min_L: int = 42, forb: frozenset[int] = frozenset(),
                  sym_break: bool = False) -> tuple[list[tuple[int, ...]], int]:
    """Exhaustive outside-in search for normalized 9-mark Golomb rulers on [0, L].

    By (outer9) and (lin9_2), 6L >= 247 so every 9-mark ruler has span L >= 42.
    Uses only the proved linear gap-sum inequalities from sidon9_linear_bounds:
      a7 - a1 >= 21, a6 - a2 >= 10, a5 - a3 >= 3,
      g1 + g8 >= 3, g1 + g2 + g7 + g8 >= 10,
      120 + (g1 + g8) <= 3 L,
      231 + 3(g1 + g8) + (g2 + g7) <= 6 L,
      351 + 6(g1 + g8) + 3(g2 + g7) + (g3 + g6) <= 10 L.
    Raises ValueError if sym_break=True on a visited span L >= 42 where forb restricted to [0, L]
    is not invariant under reflection x -> L - x.
    Returns (sorted list of normalized rulers, count of interior search states visited).
    """
    found: list[tuple[int, ...]] = []
    nodes = 0
    for L in range(max(min_L, 42), max_L + 1):
        forb_L = frozenset(x for x in forb if 0 <= x <= L)
        if sym_break and any((L - x) not in forb_L for x in forb_L):
            raise ValueError(
                f"sym_break=True requires forb on [0, {L}] to be invariant under x -> {L} - x"
            )
        if 0 in forb or L in forb:
            continue
        b1 = 3 * L - 120
        b2 = 6 * L - 231
        b3 = 10 * L - 351
        if b1 < 3 or b2 < 11 or b3 < 31:
            continue
        u0 = 1 << L
        m0 = [0, L]
        g1_max = (b1 - 1) // 2 if sym_break else b1 - 1
        for g1 in range(1, g1_max + 1):
            a1 = g1
            if a1 in forb:
                continue
            u1 = _add_mark(a1, m0, u0)
            if u1 < 0:
                continue
            g8_lo = g1 + 1 if sym_break else 1
            for g8 in range(g8_lo, b1 - g1 + 1):
                if g8 + a1 >= L:
                    break
                a7 = L - g8
                if a7 in forb or a7 - a1 < 21 or (u1 & (1 << g8)):
                    continue
                u2 = _add_mark(a7, [a1, 0, L], u1)
                if u2 < 0:
                    continue
                s1 = g1 + g8
                if b2 < 3 * s1 + 2:
                    continue
                rb2 = b2 - 3 * s1
                nodes += 1
                m2 = [a7, a1, 0, L]
                for g2 in range(1, rb2):
                    a2 = a1 + g2
                    if a2 >= a7 or a2 in forb or (u2 & (1 << g2)):
                        continue
                    u3 = _add_mark(a2, m2, u2)
                    if u3 < 0:
                        continue
                    m3 = [a2, a7, a1, 0, L]
                    for g7 in range(1, rb2 - g2 + 1):
                        if g7 + a2 >= a7 or (u3 & (1 << g7)):
                            continue
                        a6 = a7 - g7
                        if a6 in forb or a6 - a2 < 10:
                            continue
                        u4 = _add_mark(a6, m3, u3)
                        if u4 < 0:
                            continue
                        s2 = g2 + g7
                        if b3 < 6 * s1 + 3 * s2 + 2:
                            continue
                        rb3 = b3 - 6 * s1 - 3 * s2
                        nodes += 1
                        m4 = [a6, a2, a7, a1, 0, L]
                        for g3 in range(1, rb3):
                            a3 = a2 + g3
                            if a3 >= a6 or a3 in forb or (u4 & (1 << g3)):
                                continue
                            u5 = _add_mark(a3, m4, u4)
                            if u5 < 0:
                                continue
                            m5 = [a3, a6, a2, a7, a1, 0, L]
                            for g6 in range(1, rb3 - g3 + 1):
                                if g6 + a3 >= a6 or (u5 & (1 << g6)):
                                    continue
                                a5 = a6 - g6
                                if a5 in forb or a5 - a3 < 3:
                                    continue
                                u6 = _add_mark(a5, m5, u5)
                                if u6 < 0:
                                    continue
                                nodes += 1
                                m6 = [a5, a3, a6, a2, a7, a1, 0, L]
                                for a4 in range(a3 + 1, a5):
                                    if a4 in forb or (u6 & (1 << (a4 - a3))) or (u6 & (1 << (a5 - a4))):
                                        continue
                                    u7 = _add_mark(a4, m6, u6)
                                    if u7 >= 0:
                                        ruler = (0, a1, a2, a3, a4, a5, a6, a7, L)
                                        found.append(ruler)
                                        if sym_break:
                                            refl = tuple(L - x for x in reversed(ruler))
                                            found.append(refl)
    return sorted(set(found)), nodes


def search_sidon10(max_L: int, min_L: int = 52, forb: frozenset[int] = frozenset(),
                   sym_break: bool = False) -> tuple[list[tuple[int, ...]], int]:
    """Exhaustive outside-in search for normalized 10-mark Golomb rulers on [0, L].

    Uses the 13 proved linear gap-sum inequalities from sidon10_linear_bounds.
    Raises ValueError if sym_break=True on a visited span L >= 52 where forb restricted to [0, L]
    is not invariant under reflection x -> L - x.
    """
    found: list[tuple[int, ...]] = []
    nodes = 0
    for L in range(max(min_L, 52), max_L + 1):
        forb_L = frozenset(x for x in forb if 0 <= x <= L)
        if sym_break and any((L - x) not in forb_L for x in forb_L):
            raise ValueError(
                f"sym_break=True requires forb on [0, {L}] to be invariant under x -> {L} - x"
            )
        if 0 in forb or L in forb:
            continue
        b1 = 3 * L - 153
        b2 = 6 * L - 300
        b3 = 10 * L - 465
        b4 = 15 * L - 630
        if b1 < 3 or b2 < 11:
            continue
        u0 = 1 << L
        m0 = [0, L]
        g1_max = (b1 - 1) // 2 if sym_break else b1 - 1
        for g1 in range(1, g1_max + 1):
            a1 = g1
            if a1 in forb:
                continue
            u1 = _add_mark(a1, m0, u0)
            if u1 < 0:
                continue
            g9_lo = g1 + 1 if sym_break else 1
            for g9 in range(g9_lo, b1 - g1 + 1):
                if g9 + a1 >= L:
                    break
                a8 = L - g9
                if a8 in forb or a8 - a1 < 31 or (u1 & (1 << g9)):
                    continue
                u2 = _add_mark(a8, [a1, 0, L], u1)
                if u2 < 0:
                    continue
                s1 = g1 + g9
                if b2 < 3 * s1 + 2:
                    continue
                rb2 = min(b2 - 3 * s1, 3 * (a8 - a1) - 91)
                if rb2 < 2:
                    continue
                nodes += 1
                m2 = [a8, a1, 0, L]
                for g2 in range(1, rb2):
                    a2 = a1 + g2
                    if a2 >= a8 or a2 in forb or (u2 & (1 << g2)):
                        continue
                    u3 = _add_mark(a2, m2, u2)
                    if u3 < 0:
                        continue
                    m3 = [a2, a8, a1, 0, L]
                    for g8 in range(1, rb2 - g2 + 1):
                        if g8 + a2 >= a8 or (u3 & (1 << g8)):
                            continue
                        a7 = a8 - g8
                        if a7 in forb or a7 - a2 < 15:
                            continue
                        u4 = _add_mark(a7, m3, u3)
                        if u4 < 0:
                            continue
                        s2 = g2 + g8
                        if b3 < 6 * s1 + 3 * s2 + 2:
                            continue
                        if 6 * (a8 - a1) < 171 + 3 * s2 + 2:
                            continue
                        rb3 = min(
                            b3 - 6 * s1 - 3 * s2,
                            3 * (a7 - a2) - 45,
                            6 * (a8 - a1) - 171 - 3 * s2,
                        )
                        if rb3 < 2:
                            continue
                        nodes += 1
                        m4 = [a7, a2, a8, a1, 0, L]
                        for g3 in range(1, rb3):
                            a3 = a2 + g3
                            if a3 >= a7 or a3 in forb or (u4 & (1 << g3)):
                                continue
                            u5 = _add_mark(a3, m4, u4)
                            if u5 < 0:
                                continue
                            m5 = [a3, a7, a2, a8, a1, 0, L]
                            for g7 in range(1, rb3 - g3 + 1):
                                if g7 + a3 >= a7 or (u5 & (1 << g7)):
                                    continue
                                a6 = a7 - g7
                                if a6 in forb or a6 - a3 < 6:
                                    continue
                                u6 = _add_mark(a6, m5, u5)
                                if u6 < 0:
                                    continue
                                s3 = g3 + g7
                                if b4 < 10 * s1 + 6 * s2 + 3 * s3 + 2:
                                    continue
                                if 10 * (a8 - a1) < 253 + 6 * s2 + 3 * s3 + 2:
                                    continue
                                if 6 * (a7 - a2) < 78 + 3 * s3 + 2:
                                    continue
                                rb4 = min(
                                    b4 - 10 * s1 - 6 * s2 - 3 * s3,
                                    10 * (a8 - a1) - 253 - 6 * s2 - 3 * s3,
                                    6 * (a7 - a2) - 78 - 3 * s3,
                                )
                                if rb4 < 2:
                                    continue
                                nodes += 1
                                m6 = [a6, a3, a7, a2, a8, a1, 0, L]
                                for g4 in range(1, rb4):
                                    a4 = a3 + g4
                                    if a4 >= a6 or a4 in forb or (u6 & (1 << g4)):
                                        continue
                                    u7 = _add_mark(a4, m6, u6)
                                    if u7 < 0:
                                        continue
                                    m7 = [a4, a6, a3, a7, a2, a8, a1, 0, L]
                                    for g6 in range(1, rb4 - g4 + 1):
                                        if g6 + a4 >= a6 or (u7 & (1 << g6)):
                                            continue
                                        a5 = a6 - g6
                                        if a5 in forb or (u7 & (1 << (a5 - a4))):
                                            continue
                                        u8 = _add_mark(a5, m7, u7)
                                        if u8 >= 0:
                                            ruler = (0, a1, a2, a3, a4, a5, a6, a7, a8, L)
                                            found.append(ruler)
                                            if sym_break:
                                                refl = tuple(L - x for x in reversed(ruler))
                                                found.append(refl)
    return sorted(set(found)), nodes


def placements_in_set(norm_rulers: list[tuple[int, ...]], ambient: set[int]) -> list[tuple[int, ...]]:
    """Return all translates of normalized rulers completely contained in ambient."""
    lo, hi = min(ambient), max(ambient)
    out = []
    for r in norm_rulers:
        span = r[-1]
        for shift in range(lo, hi - span + 1):
            shifted = tuple(x + shift for x in r)
            if all(x in ambient for x in shifted):
                out.append(shifted)
    return sorted(set(out))


def disjoint_pairs(rulers: list[tuple[int, ...]]) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Return all unordered pairs of pairwise disjoint rulers."""
    sets = [set(r) for r in rulers]
    pairs = []
    for i in range(len(rulers)):
        for j in range(i + 1, len(rulers)):
            if sets[i].isdisjoint(sets[j]):
                pairs.append((rulers[i], rulers[j]))
    return pairs


def main() -> None:
    e = Emitter()

    # 1. Explicit witnesses
    r0A = [0, 1, 5, 12, 25, 27, 35, 41, 44]
    r0B = [0, 3, 9, 17, 19, 32, 39, 43, 44]
    w29_1 = [1, 4, 10, 18, 20, 33, 40, 44, 45]
    w29_2 = [2, 3, 7, 14, 27, 29, 37, 43, 46]
    w110 = [1, 2, 7, 11, 24, 27, 35, 42, 54, 56]

    e.check("r0A_is_golomb", len(r0A) == 9 and is_golomb_ruler(r0A) and r0A[-1] == 44)
    e.check("r0B_is_reflection", r0B == [44 - x for x in reversed(r0A)] and is_golomb_ruler(r0B))
    e.check("w29_pair_valid", (
        is_golomb_ruler(w29_1)
        and is_golomb_ruler(w29_2)
        and set(w29_1).isdisjoint(set(w29_2))
        and w29_1 == [x + 1 for x in r0B]
        and w29_2 == [x + 2 for x in r0A]
        and w29_2 == [47 - x for x in reversed(w29_1)]
        and max(w29_1) <= 46
        and max(w29_2) <= 46
    ))
    e.check("w110_valid", len(w110) == 10 and is_golomb_ruler(w110) and min(w110) == 1 and max(w110) == 56)

    diffs_9 = positive_diffs(r0A)
    diffs_10 = positive_diffs(w110)
    e.check("diffs_9_count", len(diffs_9) == 36 and len(set(diffs_9)) == 36)
    e.check("diffs_10_count", len(diffs_10) == 45 and len(set(diffs_10)) == 45)

    # 2. Exhaustive 9-mark enumerations (42 <= span <= 46; L <= 41 impossible by 6L >= 247)
    norm9_le44, nodes_factA = search_sidon9(max_L=44, min_L=42, sym_break=True)
    norm9_45, _ = search_sidon9(max_L=45, min_L=45, sym_break=True)
    norm9_46, _ = search_sidon9(max_L=46, min_L=46, sym_break=True)
    norm9_all = sorted(set(norm9_le44 + norm9_45 + norm9_46))

    e.check("classify_sidon9_44", norm9_le44 == [tuple(r0A), tuple(r0B)])
    e.check("no_sidon9_le43", all(r[-1] == 44 for r in norm9_le44))

    # Fact B exact checker (L = 45, avoiding forbB = (rA+3 union {2}) shifted by -1, excluding 46)
    forbB = frozenset({1, 2, 3, 7, 14, 27, 29, 37, 43})
    factB_rulers, nodes_factB = search_sidon9(max_L=45, min_L=45, forb=forbB, sym_break=False)
    e.check("factB_empty", len(factB_rulers) == 0)

    # Verify reflection-invariance guard rejects asymmetric forbidden sets with sym_break=True
    def _rejects(fn, *args, **kwargs) -> bool:
        try:
            fn(*args, **kwargs)
        except ValueError:
            return True
        return False

    e.check("sym_break_guard", (
        _rejects(search_sidon9, 44, 44, frozenset({1}), sym_break=True)
        and search_sidon9(44, 44, frozenset({1}))[0] == [tuple(r0B)]
        and search_sidon9(44, 44, frozenset({3}))[0] == [tuple(r0A)]
        and _rejects(search_sidon10, 56, 56, frozenset({2, 55}), sym_break=True)
    ))

    # Interval and punctured-set censuses for 9 marks
    icc45 = set(range(1, 46))
    icc46 = set(range(1, 47))
    dgrA0 = set(range(1, 48)) - {2}
    rulers9_icc45 = placements_in_set(norm9_all, icc45)
    rulers9_icc46 = placements_in_set(norm9_all, icc46)
    rulers9_dgrA0 = placements_in_set(norm9_all, dgrA0)
    pairs9_icc45 = disjoint_pairs(rulers9_icc45)
    pairs9_icc46 = disjoint_pairs(rulers9_icc46)
    pairs9_dgrA0 = disjoint_pairs(rulers9_dgrA0)

    e.check("dgrA0_card_46", len(dgrA0) == 46 and 2 not in dgrA0)
    e.check("pairs9_icc45_zero", len(pairs9_icc45) == 0)
    e.check("pairs9_icc46_unique", len(pairs9_icc46) == 1 and set(pairs9_icc46[0]) == {tuple(w29_1), tuple(w29_2)})
    e.check("pairs9_dgrA0_zero", len(pairs9_dgrA0) == 0)

    # Minimum overlap among all pairs of 9-mark rulers in dgrA0
    min_overlap_dgrA0 = min(
        len(set(rulers9_dgrA0[i]) & set(rulers9_dgrA0[j]))
        for i in range(len(rulers9_dgrA0))
        for j in range(i + 1, len(rulers9_dgrA0))
    )
    e.check("min_overlap_dgrA0_pos", min_overlap_dgrA0 >= 1)

    # 3. Exhaustive 10-mark enumerations (unrestricted L <= 57 + exact Lean modes 0, 1, 2)
    norm10_le54, nodes_m0 = search_sidon10(max_L=54, min_L=1, sym_break=True)
    e.check("no_sidon10_le54", len(norm10_le54) == 0)

    norm10_55, _ = search_sidon10(max_L=55, min_L=55, sym_break=True)
    norm10_56, _ = search_sidon10(max_L=56, min_L=56, sym_break=True)
    norm10_57, _ = search_sidon10(max_L=57, min_L=57, sym_break=True)
    norm10_all = sorted(set(norm10_55 + norm10_56 + norm10_57))

    # Exact Lean-mode searches for dgrA1 = {1..58}\{3, 56}
    m1_55, nodes_m1_55 = search_sidon10(max_L=55, min_L=55, forb=frozenset({1, 54}), sym_break=True)
    m2_56, nodes_m2_56 = search_sidon10(max_L=56, min_L=56, forb=frozenset({2, 55}), sym_break=False)
    m2_57, nodes_m2_57 = search_sidon10(max_L=57, min_L=57, forb=frozenset({2, 55}), sym_break=True)
    e.check("lean_modes_empty", len(m1_55) == 0 and len(m2_56) == 0 and len(m2_57) == 0)

    icc56 = set(range(1, 57))
    icc58 = set(range(1, 59))
    dgrA1 = set(range(1, 59)) - {3, 56}
    rulers10_icc56 = placements_in_set(norm10_all, icc56)
    rulers10_icc58 = placements_in_set(norm10_all, icc58)
    rulers10_dgrA1 = placements_in_set(norm10_all, dgrA1)

    e.check("dgrA1_card_56", len(dgrA1) == 56 and 3 not in dgrA1 and 56 not in dgrA1)
    e.check("rulers10_dgrA1_zero", len(rulers10_dgrA1) == 0)
    e.check("rulers10_icc58_all_hit", all((3 in r or 56 in r) for r in rulers10_icc58))

    # Count how many of the placements in [1, 58] hit 3, 56, or both
    hit_only_3 = sum(1 for r in rulers10_icc58 if 3 in r and 56 not in r)
    hit_only_56 = sum(1 for r in rulers10_icc58 if 56 in r and 3 not in r)
    hit_both = sum(1 for r in rulers10_icc58 if 3 in r and 56 in r)
    e.check("hit_partition", hit_only_3 + hit_only_56 + hit_both == len(rulers10_icc58))

    # Emit exact verified numbers (all derived from computed objects)
    span9_opt = min(r[-1] for r in norm9_le44)
    span10_opt = min(r[-1] for r in norm10_55)
    h29_witness_max = max(max(pairs9_icc46[0][0]), max(pairs9_icc46[0][1]))

    e.emit("diffs9", len(diffs_9), note="Number of pairwise positive differences in a 9-mark ruler, C(9,2)=36")
    e.emit("diffs10", len(diffs_10), note="Number of pairwise positive differences in a 10-mark ruler, C(10,2)=45")
    e.emit("h19", span9_opt + 1, note="Exact interval scope H(1, 9) = 45 (span 44)")
    e.emit("span9_opt", span9_opt, note="Optimal 9-mark Golomb ruler span G(9) = 44")
    e.emit("h29_ub", h29_witness_max, note="Verified upper bound H(2, 9) <= 46 (and exact value 46 via exhaustive check)")
    e.emit("dgrA0_card", len(dgrA0), note="Cardinality of punctured set dgrA0 = {1..47}\\{2}")
    e.emit("dgrA0_max", max(dgrA0), note="Maximum element of dgrA0")
    e.emit("y29_lb", len(dgrA0) + 1, note="Verified lower bound Y(2, 9) >= 47")
    e.emit("h110", span10_opt + 1, note="Exact interval scope H(1, 10) = 56 (span 55)")
    e.emit("span10_opt", span10_opt, note="Optimal 10-mark Golomb ruler span G(10) = 55")
    e.emit("dgrA1_card", len(dgrA1), note="Cardinality of punctured set dgrA1 = {1..58}\\{3, 56}")
    e.emit("dgrA1_max", max(dgrA1), note="Maximum element of dgrA1")
    e.emit("y110_lb", len(dgrA1) + 1, note="Verified lower bound Y(1, 10) >= 57")

    e.emit("norm9_44_count", len(norm9_le44), note="Normalized 9-mark rulers of span <= 44")
    e.emit("norm9_45_count", len(norm9_45), note="Normalized 9-mark rulers of span 45")
    e.emit("norm9_46_count", len(norm9_46), note="Normalized 9-mark rulers of span 46")
    e.emit("rulers9_icc45", len(rulers9_icc45), note="9-mark Golomb rulers inside {1..45}")
    e.emit("rulers9_icc46", len(rulers9_icc46), note="9-mark Golomb rulers inside {1..46}")
    e.emit("pairs9_icc46", len(pairs9_icc46), note="Disjoint pairs of 9-mark rulers inside {1..46}")
    e.emit("rulers9_dgrA0", len(rulers9_dgrA0), note="9-mark Golomb rulers surviving in dgrA0 = {1..47}\\{2}")
    e.emit("pairs9_dgrA0", len(pairs9_dgrA0), note="Disjoint pairs of 9-mark rulers inside dgrA0")
    e.emit("min_overlap_dgrA0", min_overlap_dgrA0, note="Minimum intersection size among any two 9-mark rulers in dgrA0")
    e.emit("forbB_size", len(forbB), note="Number of forbidden translated marks in Fact B")

    e.emit("norm10_55_count", len(norm10_55), note="Normalized 10-mark rulers of span 55")
    e.emit("norm10_56_count", len(norm10_56), note="Normalized 10-mark rulers of span 56")
    e.emit("norm10_57_count", len(norm10_57), note="Normalized 10-mark rulers of span 57")
    e.emit("rulers10_icc56", len(rulers10_icc56), note="10-mark Golomb rulers inside {1..56}")
    e.emit("rulers10_icc58", len(rulers10_icc58), note="10-mark Golomb rulers inside {1..58}")
    e.emit("rulers10_dgrA1", len(rulers10_dgrA1), note="10-mark Golomb rulers surviving in dgrA1")
    e.emit("hit10_only3", hit_only_3, note="10-mark placements in {1..58} hitting 3 only")
    e.emit("hit10_only56", hit_only_56, note="10-mark placements in {1..58} hitting 56 only")
    e.emit("hit10_both", hit_both, note="10-mark placements in {1..58} hitting both 3 and 56")

    e.emit("nodes_factA", nodes_factA, note="Outside-in search nodes for Fact A (9-mark, 42 <= L <= 44, sym-broken)")
    e.emit("nodes_factB", nodes_factB, note="Outside-in search nodes for Fact B (9-mark, L = 45, avoiding forbB)")
    e.emit("nodes_m0", nodes_m0, note="Outside-in search nodes for 10-mark mode 0 (L <= 54, sym-broken)")
    e.emit("nodes_m1_55", nodes_m1_55, note="Outside-in search nodes for 10-mark mode 1 (L = 55, avoiding {1,54})")
    e.emit("nodes_m2_56", nodes_m2_56, note="Outside-in search nodes for 10-mark mode 2 (L = 56, avoiding {2,55})")
    e.emit("nodes_m2_57", nodes_m2_57, note="Outside-in search nodes for 10-mark mode 2 (L = 57, avoiding {2,55})")
    e.emit("nodes_total", nodes_factA + nodes_factB + nodes_m0 + nodes_m1_55 + nodes_m2_56 + nodes_m2_57,
           note="Total interior outside-in search states across six measured rows (five named groups: Fact A, Fact B, Mode 0, Mode 1, and Mode 2 split into 2a and 2b)")

    # Emit exact LaTeX table rows for the 6 placements of 10-mark rulers in {1..58}
    table10_rows = []
    tA = norm10_55[0]
    tB = norm10_55[1]
    labels = [
        ("T_A + 1", tuple(x + 1 for x in tA)),
        ("T_A + 2", tuple(x + 2 for x in tA)),
        ("T_A + 3", tuple(x + 3 for x in tA)),
        ("T_B + 1", tuple(x + 1 for x in tB)),
        ("T_B + 2", tuple(x + 2 for x in tB)),
        ("T_B + 3", tuple(x + 3 for x in tB)),
    ]
    e.check("labels_cover_icc58", sorted(r for _, r in labels) == rulers10_icc58)
    for lbl, r in labels:
        hits = []
        if 3 in r:
            hits.append("3")
        if 56 in r:
            hits.append("56")
        marks_str = ", ".join(str(x) for x in r)
        hit_str = ", ".join(hits)
        table10_rows.append(f"${lbl}$ & $\\{{{marks_str}\\}}$ & $\\{{{hit_str}\\}}$ \\\\")
    e.emit_table("placements10_rows", "\n".join(table10_rows))
    e.emit_table("diffs9_list", ", ".join(str(d) for d in diffs_9))
    e.emit_table("diffs10_list", ", ".join(str(d) for d in diffs_10))

    e.save()


if __name__ == "__main__":
    main()
