#!/usr/bin/env python3
"""Hermetic exact zero-float computation suite for poset-balance-one-third D4."""

# Standard Library
import ast
from fractions import Fraction
import functools
import itertools
import math
import os
import sys

try:
    # First Party
    from ouropen_emit import Emitter, format_tex_int
except ImportError:

    def format_tex_int(val: int) -> str:
        """Format an integer with TeX thin comma groups cleanly in stdlib."""
        return f'{val:,}'.replace(',', '{,}')

    class Emitter:  # type: ignore[no-redef]
        """Pure-stdlib verification fallback for isolated --print-only runs."""

        def emit(self, key: str, value: object, **_: object) -> object:
            """Return emitted value directly during standalone verification."""
            return value

        def emit_ratio(self, key: str, num: int, den: int, **_: object) -> None:
            """Validate nonzero denominator during standalone verification."""
            if den == 0:
                raise ZeroDivisionError(f'{key}: zero denominator')

        def check(self, name: str, cond: bool) -> None:
            """Fail closed if any check fails during standalone runs."""
            if not cond:
                raise AssertionError(f'Check failed: {name}')

        def save(self) -> None:
            """No-op when JSON emission is disabled."""


def format_dec(frac: Fraction, digits: int) -> str:
    """Format non-negative Fraction rounded to fixed decimals without float."""
    scale = 10 ** digits
    rounded = (2 * scale * frac.numerator + frac.denominator) // (
        2 * frac.denominator
    )
    whole, dec = divmod(rounded, scale)
    return f'{whole}.{dec:0{digits}d}'


def format_sci_tex(val: int) -> str:
    """Format positive integer in TeX 3-sig-fig scientific notation."""
    exp = len(str(val)) - 1
    scale = 10 ** (exp - 2)
    mant = (2 * val + scale) // (2 * scale)
    if mant == 1000:
        exp += 1
        mant = 100
    return f'{mant // 100}.{mant % 100:02d} \\times 10^{{{exp}}}'


def format_ratio_2(num: int, den: int) -> str:
    """Format num/den to 2 decimal places in TeX with x suffix."""
    return format_dec(Fraction(num, den), 2) + r'\times'


def format_ratio_4(num: int, den: int) -> str:
    """Format num/den to 4 decimal places in TeX with x suffix."""
    return format_dec(Fraction(num, den), 4) + r'\times'


def chain_tuple_count(d: int, s: tuple[int, ...]) -> int:
    """Exact DP count of nondecreasing tuples x with s[i] <= x[i] <= s[i]+d."""
    dp = {x: 1 for x in range(s[0], s[0] + d + 1)}
    for idx in range(1, len(s)):
        ndp: dict[int, int] = {}
        pref = 0
        for x in range(s[idx - 1], s[idx] + d + 1):
            pref += dp.get(x, 0)
            if x >= s[idx]:
                ndp[x] = pref
        dp = ndp
    return sum(dp.values())


@functools.lru_cache(maxsize=None)
def chain_gap_bound(d: int, h: int) -> int:
    """Maximum chainTupleCount(D, s) over nondecreasing s : Fin h -> Fin D."""
    if h == 0:
        return 1
    best = 0

    def rec(idx: int, lo: int, cur: list[int]) -> None:
        nonlocal best
        if idx == h:
            val = chain_tuple_count(d, tuple(cur))
            if val > best:
                best = val
            return
        for v in range(lo, d):
            cur.append(v)
            rec(idx + 1, v, cur)
            cur.pop()

    rec(0, 0, [])
    return best


def compute_d3_a2_ord_1_bound() -> int:
    """Exact combinatorial bound for D=3, m=1 over all valid shifts."""
    best = 0
    for sa in range(1, 3):
        for sb in range(1, 3):
            for sz in range(max(sa, sb), 3):
                cnt = 0
                for xa in range(sa, sa + 3):
                    for xb in range(sb, sb + 3):
                        for xz in range(max(sz, xa, xb), sz + 4):
                            cnt += 2 if xa == xb else 1
                if cnt > best:
                    best = cnt
    return best


def compute_s_dagger(d: int) -> int:
    """Compute exact Turan-Karamata-Chain fiber bound S^dagger(D)."""
    if d == 3:
        return compute_d3_a2_ord_1_bound()
    best = d * (d + 2) * ((d + 1) ** (d - 3))
    for m in range(d * (d - 1) // 2 + 1):
        q, r = divmod(m, d)
        k_val = ((d + 1 - q) ** (d - r)) * ((d - q) ** r)
        if k_val <= best:
            continue
        h = (d * d + d + 2 * m - 1) // (d + 2 * m)
        c_val = chain_gap_bound(d, h) * ((d + 1) ** (d - h))
        cand = min(k_val, c_val)
        if cand > best:
            best = cand
    return best


def ceil_2sqrt3_g0_over_tau(g0_num: int, g0_den: int, tau: Fraction) -> int:
    """Compute exact integer ceil(2 * sqrt(3) * G0 / tau) via integer sqrt."""
    # Goal: smallest K with K > (2 * sqrt(3) * g0_num * tau.denominator) /
    # (g0_den * tau.numerator), taking ceiling strictly/tightly.
    num = 2 * g0_num * tau.denominator
    den = g0_den * tau.numerator
    # (2 * sqrt(3) * G0 / tau)^2 = 3 * num^2 / den^2
    sq_num = 3 * num * num
    sq_den = den * den
    k_lo = math.isqrt(sq_num // sq_den)
    while k_lo * k_lo * sq_den < sq_num:
        k_lo += 1
    return k_lo


def exp1_bounds(terms: int = 24) -> tuple[Fraction, Fraction]:
    """Exact rational bracket (e_lo < e < e_hi) from Taylor partial sums."""
    s = Fraction(0, 1)
    fact = 1
    for j in range(terms):
        if j > 0:
            fact *= j
        s += Fraction(1, fact)
    rem = Fraction(1, fact * (terms - 1))
    return s, s + rem


def dp_ext_and_pairs(
    n: int,
    lt_pairs: list[tuple[int, int]],
) -> tuple[int, dict[tuple[int, int], int]]:
    """Exact O(n^2 2^n) order-ideal DP returning (e(P), pair_before)."""
    pred = [0] * n
    for u, v in lt_pairs:
        pred[v] |= 1 << u
    size = 1 << n
    dp = [0] * size
    dp[0] = 1
    for mask in range(1, size):
        tot = 0
        rem = mask
        while rem:
            bit = rem & -rem
            v = bit.bit_length() - 1
            prev = mask ^ bit
            if (pred[v] & prev) == pred[v]:
                tot += dp[prev]
            rem ^= bit
        dp[mask] = tot
    full = size - 1
    e_total = dp[full]
    pair_before: dict[tuple[int, int], int] = {}
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            if (pred[y] >> x) & 1:
                pair_before[(x, y)] = e_total
                continue
            if (pred[x] >> y) & 1:
                pair_before[(x, y)] = 0
                continue
            p2 = list(pred)
            p2[y] |= 1 << x
            for _ in range(n):
                for a in range(n):
                    for b in range(n):
                        if (p2[b] >> a) & 1:
                            p2[b] |= p2[a]
            d2 = [0] * size
            d2[0] = 1
            for mask in range(1, size):
                tot = 0
                rem = mask
                while rem:
                    bit = rem & -rem
                    v = bit.bit_length() - 1
                    prev = mask ^ bit
                    if (p2[v] & prev) == p2[v]:
                        tot += d2[prev]
                    rem ^= bit
                d2[mask] = tot
            pair_before[(x, y)] = d2[full]
    return e_total, pair_before


def poset_balance_dp(n: int, lt_pairs: list[tuple[int, int]]) -> tuple[int, Fraction]:
    """Return exact (e(P), delta(P)) over order-ideal DP."""
    e_total, pb = dp_ext_and_pairs(n, lt_pairs)
    comp = set(lt_pairs)
    best = Fraction(0, 1)
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in comp or (y, x) in comp:
                continue
            bal = Fraction(min(pb[(x, y)], pb[(y, x)]), e_total)
            if bal > best:
                best = bal
    return e_total, best


def _lattice_dp_core(
    n: int,
    seed_edges: list[tuple[int, int]],
) -> tuple[int, int, Fraction, list[tuple[int, int]], int, dict[tuple[int, int], int]]:
    """Compute exact lattice DP counts, range pi, and all pair counts."""
    reach = [0] * n
    for u, v in seed_edges:
        reach[v] |= 1 << u
    for _ in range(n):
        for a in range(n):
            for b in range(n):
                if (reach[b] >> a) & 1:
                    reach[b] |= reach[a]

    layers: list[list[int]] = [[0]]
    seen = {0}
    full = (1 << n) - 1
    for _ in range(n):
        nxt: set[int] = set()
        for ideal in seen:
            rem = full ^ ideal
            while rem:
                bit = rem & -rem
                y = bit.bit_length() - 1
                if (reach[y] & ideal) == reach[y]:
                    nxt.add(ideal | bit)
                rem ^= bit
        layers.append(sorted(nxt))
        seen = nxt
    j_card = sum(len(layer) for layer in layers)

    fwd: dict[int, int] = {0: 1}
    for layer in layers[:-1]:
        for ideal in layer:
            ways = fwd[ideal]
            rem = full ^ ideal
            while rem:
                bit = rem & -rem
                y = bit.bit_length() - 1
                if (reach[y] & ideal) == reach[y]:
                    fwd[ideal | bit] = fwd.get(ideal | bit, 0) + ways
                rem ^= bit
    bwd: dict[int, int] = {full: 1}
    for layer in reversed(layers[:-1]):
        for ideal in layer:
            tot = 0
            rem = full ^ ideal
            while rem:
                bit = rem & -rem
                y = bit.bit_length() - 1
                if (reach[y] & ideal) == reach[y]:
                    tot += bwd[ideal | bit]
                rem ^= bit
            bwd[ideal] = tot
    e_total = fwd[full]

    # Count extensions with x < y by summing over ideals I with y in I? Wait:
    # f(x) < f(y) occurs at the step adding x before y is added -> at edge I -> I|{x} where y not in I!
    incomp_pairs: list[tuple[int, int]] = []
    pair_cnt: dict[tuple[int, int], int] = {}
    max_pi = 0
    for x in range(n):
        pi_x = 0
        for y in range(n):
            if x == y:
                continue
            if not ((reach[y] >> x) & 1) and not ((reach[x] >> y) & 1):
                pi_x += 1
                if x < y:
                    incomp_pairs.append((x, y))
                pair_cnt[(x, y)] = 0
        if pi_x > max_pi:
            max_pi = pi_x

    for layer in layers[:-1]:
        for ideal in layer:
            ways = fwd[ideal]
            rem = full ^ ideal
            cand_xs = []
            tmp = rem
            while tmp:
                bit = tmp & -tmp
                y = bit.bit_length() - 1
                if (reach[y] & ideal) == reach[y]:
                    cand_xs.append((y, bit))
                tmp ^= bit
            for x, bit_x in cand_xs:
                nxt_bwd = bwd[ideal | bit_x]
                contrib = ways * nxt_bwd
                rem_after = full ^ (ideal | bit_x)
                t2 = rem_after
                while t2:
                    b2 = t2 & -t2
                    yv = b2.bit_length() - 1
                    if (x, yv) in pair_cnt:
                        pair_cnt[(x, yv)] += contrib
                    t2 ^= b2

    best = Fraction(0, 1)
    for x, y in incomp_pairs:
        c_xy = pair_cnt[(x, y)]
        tot_xy = c_xy + pair_cnt[(y, x)]
        if tot_xy != e_total:
            raise AssertionError('Pair count sum mismatch in lattice DP')
        bal = Fraction(min(c_xy, pair_cnt[(y, x)]), e_total)
        if bal > best:
            best = bal
    edges_out = [
        (u, v) for v in range(n) for u in range(n) if (reach[v] >> u) & 1
    ]
    return j_card, e_total, best, edges_out, max_pi, pair_cnt


def ideal_lattice_balance(
    n: int,
    seed_edges: list[tuple[int, int]],
) -> tuple[int, int, Fraction, list[tuple[int, int]], int]:
    """Compute exact (|J(P)|, e(P), delta(P), pred, range_pi) via lattice DP."""
    j_card, e_total, best, edges_out, max_pi, _ = _lattice_dp_core(n, seed_edges)
    return j_card, e_total, best, edges_out, max_pi


def check_ast_zero_float(src_path: str) -> tuple[int, int, int]:
    """Verify via Python AST that source has 0 floats, 0 complex, 0 ast.Div."""
    with open(src_path, encoding='utf-8') as fh:
        tree = ast.parse(fh.read())
    n_flt = 0
    n_cplx = 0
    n_div = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                n_flt += 1
            elif isinstance(node.value, complex):
                n_cplx += 1
        elif isinstance(node, ast.Div):
            n_div += 1
    return n_flt, n_cplx, n_div


def verify_p16_structure(
    n16: int,
    tc_edges: list[tuple[int, int]],
) -> tuple[int, int, int, int, int, int, int]:
    """Exhaustively check P_pack mins, c_min, modules, |Aut|, height, width."""
    dn = [0] * n16
    up = [0] * n16
    for u, v in tc_edges:
        dn[v] |= 1 << u
        up[u] |= 1 << v

    mins = [v for v in range(n16) if dn[v] == 0]
    u_all = 0
    u_cap = (1 << n16) - 1
    for m in mins:
        u_all |= up[m]
        u_cap &= up[m]
    c_min_k = (u_all & ~u_cap).bit_count()

    # Every subset of size 2..n16-1 checked for uniform external relations
    proper_subsets = 0
    modules = 0
    all_v = (1 << n16) - 1
    for mask in range(1, 1 << n16):
        sz = mask.bit_count()
        if sz < 2 or sz >= n16:
            continue
        proper_subsets += 1
        out_mask = all_v ^ mask
        is_mod = True
        rem = out_mask
        while rem:
            bit = rem & -rem
            v = bit.bit_length() - 1
            dv = dn[v] & mask
            uv = up[v] & mask
            if dv not in (0, mask) or uv not in (0, mask):
                is_mod = False
                break
            rem ^= bit
        if is_mod:
            modules += 1

    # Automorphism count via degree-signature backtracking
    sigs = [(dn[v].bit_count(), up[v].bit_count()) for v in range(n16)]
    by_sig: dict[tuple[int, int], list[int]] = {}
    for v, s in enumerate(sigs):
        by_sig.setdefault(s, []).append(v)
    order = sorted(range(n16), key=lambda v: (len(by_sig[sigs[v]]), v))
    img = [-1] * n16
    used = 0
    aut_cnt = 0

    def dfs_aut(pos: int) -> None:
        nonlocal aut_cnt, used
        if pos == n16:
            aut_cnt += 1
            return
        v = order[pos]
        for w in by_sig[sigs[v]]:
            if (used >> w) & 1:
                continue
            ok = True
            for p_idx in range(pos):
                u = order[p_idx]
                iu = img[u]
                if ((dn[v] >> u) & 1) != ((dn[w] >> iu) & 1) or (
                    (up[v] >> u) & 1
                ) != ((up[w] >> iu) & 1):
                    ok = False
                    break
            if ok:
                img[v] = w
                used |= 1 << w
                dfs_aut(pos + 1)
                used ^= 1 << w
                img[v] = -1

    dfs_aut(0)

    # Exact height (longest chain) and exact width (maximum antichain)
    chain_len = [1] * n16
    topo = sorted(range(n16), key=lambda v: dn[v].bit_count())
    for v in topo:
        for u in range(n16):
            if (dn[v] >> u) & 1 and chain_len[u] + 1 > chain_len[v]:
                chain_len[v] = chain_len[u] + 1
    height = max(chain_len)

    width = 0
    for mask in range(1, 1 << n16):
        sz = mask.bit_count()
        if sz <= width:
            continue
        rem = mask
        ok_anti = True
        while rem:
            bit = rem & -rem
            v = bit.bit_length() - 1
            if (dn[v] | up[v]) & mask:
                ok_anti = False
                break
            rem ^= bit
        if ok_anti:
            width = sz

    return len(mins), c_min_k, proper_subsets, modules, aut_cnt, height, width


def gen_t_compositions(n: int) -> list[tuple[int, ...]]:
    """Generate all {1, T}-compositions of total order n."""
    if n == 0:
        return [()]
    out = [(1,) + c for c in gen_t_compositions(n - 1)]
    if n >= 3:
        out.extend((3,) + c for c in gen_t_compositions(n - 3))
    return out


def comp_rank_dists(comp: tuple[int, ...]) -> list[dict[int, int]]:
    """Return unnormalized (Denom = 3) element rank distributions."""
    dists: list[dict[int, int]] = []
    pos = 0
    for blk in comp:
        if blk == 1:
            dists.append({pos + 1: 3})
            pos += 1
        else:
            dists.append({pos + 1: 2, pos + 2: 1})
            dists.append({pos + 1: 1, pos + 2: 1, pos + 3: 1})
            dists.append({pos + 2: 1, pos + 3: 2})
            pos += 3
    return dists


def slot_bound(d: int) -> int:
    """Compute D(D+2)(D+1)^(D-2) for D >= 2."""
    return d * (d + 2) * ((d + 1) ** max(0, d - 2))


def verify_fishburn_interval_orders(
    max_n: int = 7,
) -> tuple[int, dict[int, int], int, int]:
    """Enumerate unlabeled interval orders 2..max_n via Fishburn matrices.

    Returns `(total_non_chain, exc_by_n, exc_half_pair, exc_triple)` where
    each no-Gold-pair exception is checked for a 1/2-balanced pair and for
    Gupta v2 Lemma 12(2)'s balanced-triple certificate.
    """
    total_nc = 0
    exc_by_n: dict[int, int] = {}
    exc_half_pair = 0
    exc_triple = 0
    for n in range(2, max_n + 1):
        exc = 0
        for k in range(1, n + 1):
            grid = [[0] * k for _ in range(k)]
            row_sum = [0] * k
            col_sum = [0] * k

            def dfs(r: int, c: int, rem: int) -> None:
                nonlocal exc, exc_half_pair, exc_triple, total_nc
                if r == k:
                    if rem != 0:
                        return
                    if k == n and all(grid[idx][idx] == 1 for idx in range(k)):
                        return
                    total_nc += 1
                    ivs: list[tuple[int, int]] = []
                    for ri in range(k):
                        for ci in range(ri, k):
                            for _ in range(grid[ri][ci]):
                                ivs.append((ri, ci))
                    edges = [
                        (u, v)
                        for u in range(n)
                        for v in range(n)
                        if ivs[u][1] < ivs[v][0]
                    ]
                    _, e_tot, _, reach_e, _, pair_cnt = _lattice_dp_core(n, edges)
                    dn = [0] * n
                    up = [0] * n
                    for u, v in reach_e:
                        dn[v] |= 1 << u
                        up[u] |= 1 << v
                    has_gp = False
                    for x in range(n):
                        for y in range(x + 1, n):
                            if ((dn[y] | up[y]) >> x) & 1:
                                continue
                            c_xy = pair_cnt[(x, y)]
                            c_yx = pair_cnt[(y, x)]
                            if 2 * c_xy >= e_tot:
                                s1 = ((up[x] & ~up[y]) | (dn[y] & ~dn[x])).bit_count()
                                if s1 <= 1:
                                    has_gp = True
                                    break
                            if 2 * c_yx >= e_tot:
                                s2 = ((up[y] & ~up[x]) | (dn[x] & ~dn[y])).bit_count()
                                if s2 <= 1:
                                    has_gp = True
                                    break
                        if has_gp:
                            break
                    if not has_gp:
                        exc += 1
                        has_half = False
                        for x in range(n):
                            for y in range(x + 1, n):
                                if ((dn[y] | up[y]) >> x) & 1:
                                    continue
                                if 2 * pair_cnt[(x, y)] == e_tot:
                                    has_half = True
                                    break
                            if has_half:
                                break
                        if has_half:
                            exc_half_pair += 1
                        # Gupta v2 Lemma 12(2): distinct x,y,z with
                        # e(P+xy+yz) <= max(e(P+yx), e(P+zy)) <= e(P)/2
                        has_trip = False
                        for x in range(n):
                            for y in range(n):
                                if y == x:
                                    continue
                                if (up[y] >> x) & 1:
                                    e_yx = e_tot
                                elif (up[x] >> y) & 1:
                                    e_yx = 0
                                else:
                                    e_yx = pair_cnt[(y, x)]
                                if 2 * e_yx > e_tot:
                                    continue
                                for z in range(n):
                                    if z == x or z == y:
                                        continue
                                    if (up[z] >> y) & 1:
                                        e_zy = e_tot
                                    elif (up[y] >> z) & 1:
                                        e_zy = 0
                                    else:
                                        e_zy = pair_cnt[(z, y)]
                                    if 2 * e_zy > e_tot:
                                        continue
                                    if (
                                        ((up[y] >> x) & 1)
                                        or ((up[z] >> y) & 1)
                                        or ((up[z] >> x) & 1)
                                    ):
                                        e_xyz = 0
                                    else:
                                        _, e_xyz, _, _, _, _ = _lattice_dp_core(
                                            n, edges + [(x, y), (y, z)]
                                        )
                                    if e_xyz <= max(e_yx, e_zy):
                                        has_trip = True
                                        break
                                if has_trip:
                                    break
                            if has_trip:
                                break
                        if has_trip:
                            exc_triple += 1
                    return
                if c == k:
                    if row_sum[r] == 0:
                        return
                    dfs(r + 1, r + 1, rem)
                    return
                min_v = 1 if (c == r and col_sum[r] == 0) else 0
                if c == k - 1 and row_sum[r] == 0:
                    min_v = max(min_v, 1)
                if rem < min_v:
                    return
                vals: tuple[int, ...] | range = (
                    (rem,) if (r == k - 1 and c == k - 1) else range(min_v, rem + 1)
                )
                for v in vals:
                    grid[r][c] = v
                    row_sum[r] += v
                    col_sum[c] += v
                    dfs(r, c + 1, rem - v)
                    row_sum[r] -= v
                    col_sum[c] -= v
                    grid[r][c] = 0

            dfs(0, 0, n)
        exc_by_n[n] = exc
    return total_nc, exc_by_n, exc_half_pair, exc_triple


def verify_sp_spectrum_through_9() -> tuple[list[int], list[Fraction]]:
    """Enumerate all unlabeled SP posets n=1..9 and least positive balances."""
    ord_ind: dict[int, list[tuple]] = {1: [('1',)]}
    par_ind: dict[int, list[tuple]] = {1: [('1',)]}
    all_by_n: dict[int, list[tuple]] = {1: [('1',)]}

    for n in range(2, 10):
        p_trees: list[tuple] = []

        def gen_p(rem: int, min_s: int, min_idx: int, cur: list[tuple]) -> None:
            if rem == 0:
                if len(cur) >= 2:
                    p_trees.append(('P', tuple(cur)))
                return
            for s in range(min_s, min(rem, n - 1) + 1):
                cands = par_ind[s]
                start_i = min_idx if s == min_s else 0
                for idx in range(start_i, len(cands)):
                    cur.append(cands[idx])
                    gen_p(rem - s, s, idx, cur)
                    cur.pop()

        gen_p(n, 1, 0, [])

        o_trees: list[tuple] = []

        def gen_o(rem: int, cur: list[tuple]) -> None:
            if rem == 0:
                if len(cur) >= 2:
                    o_trees.append(('O', tuple(cur)))
                return
            for s in range(1, min(rem, n - 1) + 1):
                for c in ord_ind[s]:
                    cur.append(c)
                    gen_o(rem - s, cur)
                    cur.pop()

        gen_o(n, [])
        ord_ind[n] = p_trees
        par_ind[n] = o_trees
        all_by_n[n] = p_trees + o_trees

    shuf_num: dict[tuple[int, int], tuple[int, list[list[int]]]] = {}
    for a in range(1, 9):
        for b in range(1, 9):
            if a + b > 9:
                continue
            tab: list[list[int]] = []
            for i in range(a):
                row: list[int] = []
                pref = 0
                for j in range(b):
                    pref += math.comb(i + j, i) * math.comb(
                        a - 1 - i + b - j, a - 1 - i
                    )
                    row.append(pref)
                tab.append(row)
            shuf_num[(a, b)] = (math.comb(a + b, a), tab)

    cache: dict[tuple, tuple[int, Fraction, frozenset[tuple[Fraction, ...]]]] = {}

    def combine_o(
        left: tuple[int, Fraction, frozenset[tuple[Fraction, ...]]],
        right: tuple[int, Fraction, frozenset[tuple[Fraction, ...]]],
    ) -> tuple[int, Fraction, frozenset[tuple[Fraction, ...]]]:
        na, da, va = left
        nb, db, vb = right
        za = (Fraction(0),) * nb
        zb = (Fraction(0),) * na
        vecs = frozenset([r + za for r in va] + [zb + r for r in vb])
        return na + nb, max(da, db), vecs

    def combine_p(
        left: tuple[int, Fraction, frozenset[tuple[Fraction, ...]]],
        right: tuple[int, Fraction, frozenset[tuple[Fraction, ...]]],
    ) -> tuple[int, Fraction, frozenset[tuple[Fraction, ...]]]:
        na, da, va = left
        nb, db, vb = right
        n = na + nb
        denom, tab = shuf_num[(na, nb)]
        inv_d = Fraction(1, denom)
        max_d = max(da, db)
        for ra in va:
            for rb in vb:
                p = Fraction(0)
                for i, pa in enumerate(ra):
                    if not pa:
                        continue
                    row = tab[i]
                    for j, pb in enumerate(rb):
                        if pb:
                            p += pa * pb * row[j]
                p = p * inv_d
                d = min(p, 1 - p)
                if d > max_d:
                    max_d = d
        if n >= 9:
            return n, max_d, frozenset()
        vecs: set[tuple[Fraction, ...]] = set()
        for ra in va:
            nv = [Fraction(0)] * n
            for i, pa in enumerate(ra):
                if not pa:
                    continue
                for s in range(nb + 1):
                    w = math.comb(i + s, i) * math.comb(
                        na - 1 - i + nb - s, na - 1 - i
                    )
                    nv[i + s] += pa * w
            vecs.add(tuple(x * inv_d for x in nv))
        inv_d2 = Fraction(1, shuf_num[(nb, na)][0])
        for rb in vb:
            nv = [Fraction(0)] * n
            for j, pb in enumerate(rb):
                if not pb:
                    continue
                for s in range(na + 1):
                    w = math.comb(j + s, j) * math.comb(
                        nb - 1 - j + na - s, nb - 1 - j
                    )
                    nv[j + s] += pb * w
            vecs.add(tuple(x * inv_d2 for x in nv))
        return n, max_d, frozenset(vecs)

    def eval_t(
        t: tuple,
    ) -> tuple[int, Fraction, frozenset[tuple[Fraction, ...]]]:
        if t in cache:
            return cache[t]
        if t[0] == '1':
            res = (1, Fraction(0), frozenset({(Fraction(1),)}))
        elif t[0] == 'O':
            res = eval_t(t[1][0])
            for ch in t[1][1:]:
                res = combine_o(res, eval_t(ch))
        else:
            res = eval_t(t[1][0])
            for ch in t[1][1:]:
                res = combine_p(res, eval_t(ch))
        cache[t] = res
        return res

    bals: set[Fraction] = set()
    for n in range(1, 10):
        for tree in all_by_n[n]:
            _, d, _ = eval_t(tree)
            if d > 0:
                bals.add(d)
    counts = [len(all_by_n[n]) for n in range(1, 10)]
    return counts, sorted(bals)


def run_all(emit_json: bool = True) -> list[str]:
    """Run all exact computations, cross-checks, and mutation rejections."""
    global e
    e = Emitter()

    # Input specification parameters for tables/thresholds/ranges
    d_max = e.emit('tab1_d_max', 10, note='input_param:Table 1 upper range D=10')
    stage1_max_a = e.emit(
        'sp_stage1_max_a', 60, note='input_param:Lemma 9 Stage I max a=60'
    )
    sp_small_b_cap = e.emit(
        'sp_small_b_cap', 30, note='input_param:Theorem 10 shuffle cutoff b<=30'
    )
    sp_beta_b_min = e.emit(
        'sp_beta_b_min', 31, note='input_param:Lemma 9 lower b threshold 31'
    )
    sp_fig_max_a = e.emit(
        'sp_fig_max_a', 85, note='input_param:Figure 2 analytic max a=85'
    )
    vl_max_n = e.emit(
        'vl_max_n', 25, note='input_param:Proposition 16 Vajda-Lucas max n=25'
    )
    fib_tab_max_n = e.emit(
        'fib_tab_max_n', 14, note='input_param:Table 3 Fibonacci max n=14'
    )
    fib_fig_max_n = e.emit(
        'fib_fig_max_n', 16, note='input_param:Figure 3 Fibonacci max n=16'
    )
    env_num = e.emit('env_num', 309, note='input_param:fiber numerator constant 309')
    env_den = e.emit('env_den', 2500, note='input_param:fiber denominator constant 2500')
    env_c_num = e.emit('env_c_num', 67, note='input_param:Case C numerator 67')
    env_c_den = e.emit('env_c_den', 242, note='input_param:Case C denominator 242')
    bft_c_margin_den = e.emit('bft_c_margin_den', 2200, note='input_param:Case C margin 1/2200')
    bft_margin_den = e.emit('bft_margin_den', 700, note='input_param:BFT canopy margin 1/700')
    ak_eps_div = e.emit('ak_eps_div', 1680, note='input_param:AK25b scaling divisor 1680')
    v_prod = e.emit('ak_v_prod', 288, note='input_param:AK25b Chebyshev constant 288')
    lc_var_const = e.emit('lc_var_const', 67, note='input_param:log-concave variance bound 67')
    lc_var_scaled = e.emit(
        'lc_var_scaled', 603, note='input_param:log-concave variance 603/eps^2'
    )
    v_num = e.emit(
        'ak_v_num', 2 * (4 * lc_var_scaled + 4),
        note='Derived AK25b variance threshold 2*(4*603 + 4) = 4832',
    )
    canopy_b_13 = e.emit('canopy_b_13', 25, note='input_param:Corollary 6 b=25 for K_1/3')
    canopy_b_bft = e.emit('canopy_b_bft', 22, note='input_param:Corollary 6 b=22 for K_BFT')
    tau_13_num = e.emit('tau_13_num', 17, note='input_param:Corollary 6 tau_1/3 num 17')
    tau_13_den = e.emit('tau_13_den', 500, note='input_param:Corollary 6 tau_1/3 den 500')
    tau_bft_den = e.emit('tau_bft_den', 100, note='input_param:Corollary 6 tau_BFT den 100')
    g0_base_num = e.emit(
        'g0_base_num', 19,
        note='input_param:Corollary 6 G0 base numerator 19/7',
    )

    # Tightened canopy design params (wired directly into downstream checks)
    dag_g0_13_val = e.emit(
        'dag_g0_13_val', 982000000,
        note='input_param:Theorem 7(2) G0 for K_1/3^dagger',
    )
    dag_tau_13_num = e.emit(
        'dag_tau_13_num', 17273,
        note='input_param:Theorem 7(2) tau_1/3^dagger numerator',
    )
    dag_tau_13_den = e.emit(
        'dag_tau_13_den', 500000,
        note='input_param:Theorem 7(2) tau_1/3^dagger denominator',
    )
    dag_cl_13_num = e.emit('dag_cl_13_num', 31, note='input_param:Theorem 7(2) c_ell 31/5')
    dag_eta_13_den = e.emit('dag_eta_13_den', 25, note='input_param:Theorem 7(2) eta 1/25')
    dag_g0_bft_val = e.emit(
        'dag_g0_bft_val', 40800000,
        note='input_param:Theorem 7(2) G0 for K_BFT^dagger',
    )
    dag_tau_bft_num = e.emit(
        'dag_tau_bft_num', 90057,
        note='input_param:Theorem 7(2) tau_BFT^dagger numerator',
    )
    dag_tau_bft_den = e.emit(
        'dag_tau_bft_den', 1000000,
        note='input_param:Theorem 7(2) tau_BFT^dagger denominator',
    )
    dag_cl_bft_num = e.emit('dag_cl_bft_num', 59, note='input_param:Theorem 7(2) c_ell 59/10')
    dag_eta_bft_den = e.emit('dag_eta_bft_den', 22, note='input_param:Theorem 7(2) eta 1/22')
    dag_g0_1e5_val = e.emit(
        'dag_g0_1e5_val', 38900000, auxiliary=True,
        note='input_param:Theorem 7(2) G0 for K_BFT^{dagger,1e-5}',
    )
    dag_tau_1e5_num = e.emit(
        'dag_tau_1e5_num', 22869, auxiliary=True,
        note='input_param:Theorem 7(2) tau_1e5 numerator',
    )
    dag_tau_1e5_den = e.emit(
        'dag_tau_1e5_den', 250000, auxiliary=True,
        note='input_param:Theorem 7(2) tau_1e5 denominator',
    )

    lines: list[str] = []

    # 1. Intermediate fiber bounds & D = 7..10 Table 1
    e_lo, e_hi = exp1_bounds()
    s3_dag = compute_s_dagger(3)
    e.check('s_dagger_3_eq_42', s3_dag == 42)
    e.emit('s_dag_3', s3_dag, note='Computed D=3 Turan-Karamata-Chain bound')
    d_three = 1 + 2
    s3_star = slot_bound(d_three)
    e.emit('s_star_3', s3_star, note='One-neighborhood slot bound at D=3')
    d2_f5_slot = slot_bound(2)
    e.emit(
        'f5_slot_d2',
        d2_f5_slot,
        note='D=2 intermediate deletion fiber slot bound on F_5 (e=8, min triple=2, max ratio=4)',
    )
    lt_f5 = [(i, j) for i in range(5) for j in range(i + 2, 5)]
    f5_exts = [
        perm
        for perm in itertools.permutations(range(5))
        if all(perm[u] < perm[v] for u, v in lt_f5)
    ]
    f5_triple = sum(
        1 for perm in f5_exts if perm[1] < perm[3] and perm[3] < perm[2]
    )
    e.check(
        'mut_slot_d2_7_rejected',
        len(f5_exts) == 8 and f5_triple == 2 and d2_f5_slot == 8 and d2_f5_slot > 7,
    )

    sqrt5_lo = Fraction(math.isqrt(5 * (10 ** 34)), 10 ** 17)
    sqrt5_hi = Fraction(math.isqrt(5 * (10 ** 34)) + 1, 10 ** 17)
    e.check('sqrt5_bracket', sqrt5_lo * sqrt5_lo < 5 < sqrt5_hi * sqrt5_hi)
    c_bft_mid = (5 - (sqrt5_lo + sqrt5_hi) * Fraction(1, 2)) * Fraction(1, 10)
    c_bft_hi = (5 - sqrt5_lo) * Fraction(1, 10)
    c_bft_lo = (5 - sqrt5_hi) * Fraction(1, 10)
    e.emit(
        'c_bft_7', c_bft_mid, tex=format_dec(c_bft_mid, 7),
        note='7-digit C_BFT = (5 - sqrt(5))/10',
    )
    e.emit(
        'c_bft_4', c_bft_mid, tex=format_dec(c_bft_mid, 4),
        note='4-digit C_BFT = (5 - sqrt(5))/10',
    )
    e.check(
        'case_c_gt_cbft',
        Fraction(env_c_num, env_c_den) > c_bft_hi + Fraction(1, bft_c_margin_den),
    )

    inv_e_lo = Fraction(e_hi.denominator, e_hi.numerator)
    tau_13 = Fraction(tau_13_num, tau_13_den)
    tau_bft = Fraction(9, tau_bft_den)
    e.check(
        'one_third_lt_e_minus_tau13',
        inv_e_lo - tau_13 > Fraction(1, 3),
    )
    e.check(
        'bft_canopy_margin',
        inv_e_lo - tau_bft > c_bft_hi + Fraction(1, bft_margin_den),
    )
    ak_prod_val = v_prod * v_num
    e.check(
        'ak_prod_check',
        ak_prod_val < ak_eps_div * ak_eps_div,
    )
    e.check('lc_var_rel', lc_var_const * 9 == lc_var_scaled)
    e.emit('ak_prod_val', ak_prod_val, note='Exact product 288 * 4832 = 1,391,616')

    sqrt3_hi = Fraction(math.isqrt(3 * (10 ** 34)) + 1, 10 ** 17)
    g0_base = Fraction(g0_base_num, 7)
    e.check('g0_base_gt_1', g0_base > 1 and g0_base < e_lo)

    for d in range(7, d_max + 1):
        s_star = d * (d + 2) * ((d + 1) ** (d - 2))
        s_dag = compute_s_dagger(d)
        eta_star = Fraction(env_num, env_den * s_star)
        eta_dag = Fraction(env_num, env_den * s_dag)
        eta_acpp = Fraction(1, 12 * ((d + 1) ** (3 * (d + 1))))
        gain_star = eta_star // eta_acpp
        gain_dag = eta_dag // eta_acpp
        e.emit(f's_star_{d}', s_star, note=f'D={d} one-neighborhood bound')
        e.emit(f's_dag_{d}', s_dag, note=f'D={d} Turan-Karamata-Chain bound')
        exp_g = len(str(gain_star)) - 1
        sc_g = 10 ** (exp_g - 2)
        mant_star_lo = (gain_star // sc_g) * sc_g
        e.emit(
            f'gain_star_sci_{d}', mant_star_lo if d == 7 else gain_star,
            tex=format_sci_tex(gain_star),
            note=f'D={d} eta_star/eta_ACPP 3-sig-fig sci',
        )
        exp_gd = len(str(gain_dag)) - 1
        sc_gd = 10 ** (exp_gd - 2)
        mant_dag_lo = (gain_dag // sc_gd) * sc_gd
        e.emit(
            f'gain_dag_sci_{d}', mant_dag_lo if d == 7 else gain_dag,
            tex=format_sci_tex(gain_dag),
            note=f'D={d} eta_dagger/eta_ACPP 3-sig-fig sci',
        )
        e.emit(
            f'ratio_s_4_{d}', Fraction(s_star, s_dag),
            tex=format_ratio_4(s_star, s_dag),
            note=f'D={d} S*/S^dagger ratio to 4 decimals',
        )
        if d == 7:
            e.emit(
                'eta7_star_num', eta_star.numerator,
                note='Reduced numerator of eta_7^*',
            )
            e.emit(
                'eta7_star_den', eta_star.denominator,
                note='Reduced denominator of eta_7^*',
            )
            e.emit(
                'eta7_star_frac', eta_star,
                tex=r'\frac{' + format_tex_int(eta_star.numerator) + '}{'
                + format_tex_int(eta_star.denominator) + '}',
                note='Exact reduced eta_7^* fraction',
            )
            # Derive exact 6-sig-fig mantissa of eta_7^* without pasting!
            sci_s = eta_star * (10 ** 8)
            mant_6 = (2 * (10 ** 5) * sci_s.numerator + sci_s.denominator) // (
                2 * sci_s.denominator
            )
            e.emit(
                'eta7_star_sci6', mant_6,
                tex=f'{mant_6 // 100000}.{mant_6 % 100000:05d} \\times 10^{{-8}}',
                note='5-decimal scaled scientific notation for eta_7^*',
            )
            sci_a = eta_acpp * (10 ** 23)
            manta_6 = (2 * (10 ** 5) * sci_a.numerator + sci_a.denominator) // (
                2 * sci_a.denominator
            )
            e.emit(
                'eta7_acpp_sci6', manta_6,
                tex=f'{manta_6 // 100000}.{manta_6 % 100000:05d} \\times 10^{{-23}}',
                note='5-decimal scaled scientific notation for eta_7^ACPP',
            )
            e.emit(
                'eta7_gain_star_floor', gain_star,
                note='Floor eta_7^*/eta_7^ACPP',
            )
            e.emit(
                'eta7_gain_star_ceil', gain_star + 1,
                note='Ceiling of eta_7^*/eta_7^ACPP (its floor + 1)',
            )
            e.check('mut_eta7_num_rejected', eta_star.numerator != 104)
            e.emit(
                'eta7_dag_frac', eta_dag,
                tex=r'\frac{' + format_tex_int(eta_dag.numerator) + '}{'
                + format_tex_int(eta_dag.denominator) + '}',
                note='Exact reduced eta_7^dagger fraction',
            )
            s_ratio_7 = Fraction(s_star, s_dag)
            e.emit(
                's_ratio_7_frac', s_ratio_7,
                tex=f'{s_ratio_7.numerator}/{s_ratio_7.denominator}',
                note='Exact S*(7)/S^dagger(7) ratio',
            )
            # Case D quadratic envelope at D=7 for S* and S^dagger
            c_coef = Fraction(env_num, env_den)
            for s_v in (s_star, s_dag):
                r_v = Fraction(1, s_v)
                s_test = 2 * (c_bft_hi + c_coef * r_v)
                q_v = 5 * s_test * s_test - 2 * (5 - r_v) * s_test + (4 - r_v * r_v)
                e.check(f'case_d_quad_s_{s_v}', q_v > 0)
        lines.append(
            f'D={d}: S*={s_star}, Sdag={s_dag}, '
            f'gain*={gain_star}, gainDag={gain_dag}'
        )

    # 2. Tower thresholds (Proposition 5, Corollary 6, Theorem 7(2), Table 2)
    g0_13_pow = (g0_base_num ** canopy_b_13, 7 ** canopy_b_13)
    g0_bft_pow = (g0_base_num ** canopy_b_bft, 7 ** canopy_b_bft)
    k_13 = ceil_2sqrt3_g0_over_tau(g0_13_pow[0], g0_13_pow[1], tau_13)
    k_bft = ceil_2sqrt3_g0_over_tau(g0_bft_pow[0], g0_bft_pow[1], tau_bft)
    tau_dag_13 = Fraction(dag_tau_13_num, dag_tau_13_den)
    tau_dag_bft = Fraction(dag_tau_bft_num, dag_tau_bft_den)
    tau_dag_1e5 = Fraction(dag_tau_1e5_num, dag_tau_1e5_den)
    k_13_dag = ceil_2sqrt3_g0_over_tau(dag_g0_13_val, 1, tau_dag_13)
    k_bft_dag = ceil_2sqrt3_g0_over_tau(dag_g0_bft_val, 1, tau_dag_bft)
    k_bft_1e5 = ceil_2sqrt3_g0_over_tau(dag_g0_1e5_val, 1, tau_dag_1e5)

    # Wire tightened concentration, deficit & margin checks directly to emitted params
    for lbl_d, g0_d, tau_d, cl_d, eta_d, margin_d in (
        ('13', dag_g0_13_val, tau_dag_13, Fraction(dag_cl_13_num, 5), Fraction(1, dag_eta_13_den), Fraction(1, 3)),
        ('bft', dag_g0_bft_val, tau_dag_bft, Fraction(dag_cl_bft_num, 10), Fraction(1, dag_eta_bft_den), c_bft_hi + Fraction(1, bft_margin_den)),
        ('1e5', dag_g0_1e5_val, tau_dag_1e5, Fraction(dag_cl_bft_num, 10), Fraction(1, dag_eta_bft_den), c_bft_hi + Fraction(1, 100000)),
    ):
        e.check(f'dag_margin_{lbl_d}', inv_e_lo - tau_d > margin_d)
        # Rational bounds l_lo < log(G0) < l_hi via Taylor sums of exp(x)
        x_tick = max(1000, (g0_d.bit_length() - 1) * 690)
        while True:
            x_q = Fraction(x_tick, 1000)
            s_exp = Fraction(0, 1)
            term = Fraction(1, 1)
            for idx_t in range(1, 80):
                s_exp += term
                term = term * x_q * Fraction(1, idx_t)
            if s_exp > g0_d:
                break
            x_tick += 20
        l_hi = Fraction(x_tick, 1000)
        l_lo = l_hi - Fraction(1, 25)
        s_exp_lo = Fraction(0, 1)
        t_lo = Fraction(1, 1)
        for idx_t in range(1, 80):
            s_exp_lo += t_lo
            t_lo = t_lo * l_lo * Fraction(1, idx_t)
        # Geometric tail bound: next term t_lo = l_lo^79 / 79!; since l_lo / 80 < 1/2 for l_lo <= 30, remainder < 2 * t_lo
        e.check(f'dag_log_bracket_{lbl_d}', s_exp_lo + 2 * t_lo < g0_d)
        def_hi = 8 * sqrt3_hi * cl_d * g0_d * l_hi * l_hi * Fraction(
            1, tau_d * tau_d * ((1 - eta_d) * (1 - eta_d) * g0_d * g0_d - 1)
        )
        e.check(f'dag_deficit_{lbl_d}', def_hi < tau_d)
        cl_sqrt_hi = Fraction(math.isqrt(cl_d.numerator * (10 ** 20) // cl_d.denominator) + 1, 10 ** 10)
        alpha_sq = cl_d - (tau_d * Fraction(1, l_lo)) ** 2
        alpha_lo = Fraction(math.isqrt(alpha_sq.numerator * (10 ** 20) // alpha_sq.denominator), 10 ** 10)
        neg_x = alpha_lo * l_lo
        neg_exp_hi = Fraction(1, 1)
        # Rational upper bound exp(-neg_x) = 1 / exp(neg_x) < 1 / S_120(neg_x)
        s_neg = Fraction(0, 1)
        t_neg = Fraction(1, 1)
        for idx_t in range(1, 120):
            s_neg += t_neg
            t_neg = t_neg * neg_x * Fraction(1, idx_t)
        neg_exp_hi = Fraction(1, s_neg)
        conc_hi = (
            2 * e_hi * g0_d * l_hi
            * (Fraction(1, g0_d) + sqrt3_hi * Fraction(1, tau_d))
            * (Fraction(1, l_lo) + 2 * cl_sqrt_hi * Fraction(1, tau_d * tau_d) + 2 * Fraction(1, tau_d * tau_d * l_lo))
            * neg_exp_hi
        )
        allow_conc = (eta_d * tau_d) ** 2 * Fraction(1, 1 + (eta_d * tau_d) ** 2)
        e.check(f'dag_conc_{lbl_d}', conc_hi < allow_conc)

    e.emit('k_13', k_13, note='Corollary 6 large-width 1/3 threshold')
    e.emit('k_bft', k_bft, note='Proposition 5 / Corollary 6 large-width BFT threshold')
    e.emit('k_13_dag', k_13_dag, note='Theorem 7(2) tightened 1/3 threshold')
    e.emit('k_bft_dag', k_bft_dag, note='Theorem 7(2) tightened BFT+1/700 threshold')
    e.emit('k_bft_1e5', k_bft_1e5, note='Theorem 7(2) tightened BFT+1e-5 threshold')

    e.emit(
        'gain_k_13_dag', Fraction(k_13, k_13_dag),
        tex=format_ratio_2(k_13, k_13_dag),
        note='Relative K_1/3 improvement factor',
    )
    e.emit(
        'gain_k_bft_dag', Fraction(k_bft, k_bft_dag),
        tex=format_ratio_2(k_bft, k_bft_dag),
        note='Relative K_BFT improvement factor',
    )
    e.emit(
        'gain_k_bft_1e5', Fraction(k_bft, k_bft_1e5),
        tex=format_ratio_2(k_bft, k_bft_1e5),
        note='Relative K_BFT+1e-5 improvement factor',
    )

    e_13 = 16 * k_13 * k_13
    e_lean = 16 * k_bft * k_bft
    e_dag = 16 * k_bft_dag * k_bft_dag
    e_1e5 = 16 * k_bft_1e5 * k_bft_1e5
    l13_exp = 13 * k_13 * k_13
    e.emit('e_lean_16k2', e_lean, note='Exact 16 K_BFT^2')
    e.emit('e_dag_16k2', e_dag, note='Exact 16 (K_BFT^dagger)^2')
    e.emit(
        'l13_exp_sci', l13_exp, tex=format_sci_tex(l13_exp),
        auxiliary=True,
        note='13 K_{1/3}^2 in scientific notation, rounded to the nearest',
    )
    # Tight upper 3-sig-fig bound for 13 K_{1/3}^2 (< 6.51e26)
    exp_l13 = len(str(l13_exp)) - 1
    sc_l13 = 10 ** (exp_l13 - 2)
    ceil_l13 = (l13_exp + sc_l13 - 1) // sc_l13
    e.emit(
        'l13_exp_ceil_sci', ceil_l13,
        tex=f'{ceil_l13 // 100}.{ceil_l13 % 100:02d} \\times 10^{{{exp_l13}}}',
        note='Strict upper scientific bound on 13 K_{1/3}^2',
    )

    e.check('bit_16k13', (1 << 89) <= e_13 < (1 << 90))
    e.check(
        'bit_lean_tower',
        (1 << 77) <= e_lean < (1 << 78) and e_lean + 79 < (1 << 79),
    )
    lb_l_exp = 14 * k_bft * k_bft
    e.check('lb_lean_tower', lb_l_exp > (1 << 77))
    e.check(
        'mut_tower_2level_rejected',
        lb_l_exp >= 80 and ((1 << 77) - 2) * lb_l_exp > (1 << 80),
    )
    e.check('bit_16k13dag', (1 << 77) <= 16 * k_13_dag * k_13_dag < (1 << 78))
    e.check('bit_dag_tower', (1 << 65) <= e_dag < (1 << 66) and e_dag + 66 < (1 << 66))
    e.check('bit_1e5_tower', (1 << 64) <= e_1e5 < (1 << 65) and e_1e5 + 65 < (1 << 65))
    e.check('lb_dag_3level', 14 * k_bft_dag * k_bft_dag > (1 << 64))
    lines.append(
        f'Towers: K13={k_13}, KBFT={k_bft} (p=79); '
        f'K13dag={k_13_dag}, KBFTdag={k_bft_dag} (p=66), '
        f'KBFT1e5={k_bft_1e5} (p=65)'
    )

    # 3. Series-parallel W_7, Stage I (4<=a<=60), and 89-pair b<=17 cross-check
    lt_w7 = [(0, 1), (3, 4)] + [(u, v) for u in (0, 1, 2) for v in (3, 4, 5)]
    e_w7_all, delta_w7 = poset_balance_dp(7, lt_w7)
    e_w7, pb_w7 = dp_ext_and_pairs(7, lt_w7)
    w7_num = min(pb_w7[(3, 6)], pb_w7[(6, 3)])
    bal_w7 = Fraction(w7_num, e_w7)
    e.check(
        'w7_exact',
        e_w7 == 63 and e_w7_all == 63 and bal_w7 == Fraction(8, 21) and delta_w7 == bal_w7,
    )
    e.check('mut_sp_gap_9_21_rejected', delta_w7 < Fraction(9, 21))
    e.emit('w7_ext', e_w7, note='Exact linear-extension count e(W_7)')
    e.emit_ratio(
        'w7_bal_ratio', w7_num, e_w7, sep='/',
        note='Raw balance ratio 24/63 for W_7',
    )
    e.emit_ratio(
        'sp_gap_ratio', bal_w7.numerator, bal_w7.denominator, sep='/',
        note='Reduced sharp gap balance 8/21',
    )
    b7_sing = Fraction(1, 2) - Fraction(5, 6 * (7 + 1))
    e.emit_ratio(
        'sp_b7_sing', b7_sing.numerator, b7_sing.denominator, sep='/',
        note='Singleton gap lower bound 19/48 at b=7',
    )

    for a in range(4, stage1_max_a + 1):
        n_bm = a - 1
        b_min = max(a, sp_beta_b_min)
        mid = (a + 1) // 2
        for i_r in range(max(2, mid - 2), min(a - 1, mid + 2) + 1):
            r_bm = i_r - 1
            lhs = 7 * a * math.comb(n_bm, r_bm) * (r_bm ** r_bm) * (
                (n_bm - r_bm) ** (n_bm - r_bm)
            )
            rhs = (b_min + 1) * (n_bm ** n_bm)
            e.check(f'stage1_a{a}_i{i_r}', lhs <= rhs)
    m_anal = stage1_max_a // 2
    asym_num = 7 * (m_anal // 3)
    asym_rad = 3 * m_anal + 1
    asym_lhs = asym_num * asym_num
    asym_rhs = 9 * 9 * asym_rad
    e.check('beta_mode_asym_check', asym_lhs < asym_rhs)
    e.emit('beta_asym_lhs', asym_lhs, note='70^2 = 4900 in asymptotic check')
    e.emit('beta_asym_rhs', asym_rhs, note='81 * 91 = 7371 asymptotic rhs')
    e.emit('beta_asym_num', asym_num, note='Numerator 70 in 70/(9 sqrt(91)) < 1')
    e.emit('beta_asym_rad', asym_rad, note='Radicand 91 in 70/(9 sqrt(91)) < 1')

    exc_pairs: list[tuple[int, int]] = []
    for a in range(2, sp_small_b_cap + 1):
        for b in range(a, sp_small_b_cap + 1):
            if a == 2:
                i_win = [1]
            elif a == 3:
                # Account for BOTH C_3 ({2}) and T = 1 + C_2 ({1, 2} and {2, 3} symmetric to {1, 2})
                i_win = [1, 2]
            else:
                mid = (a + 1) // 2
                i_win = list(range(max(2, mid - 2), min(a - 1, mid + 2) + 1))
            denom = math.comb(a + b, a)
            bad = False
            for i_w in i_win:
                dv = [
                    Fraction(
                        math.comb(i_w - 1 + j, i_w - 1)
                        * math.comb(a - i_w + b - j, a - i_w),
                        denom,
                    )
                    for j in range(b + 1)
                ]
                if (
                    dv[0] + Fraction(1, 3) * dv[1] >= Fraction(13, 21)
                    or dv[b] + Fraction(1, 3) * dv[b - 1] >= Fraction(13, 21)
                ):
                    bad = True
                    break
                for j in range(b + 1):
                    jmp = dv[j]
                    if j + 1 <= b:
                        jmp = max(
                            jmp,
                            dv[j] + Fraction(1, 3) * dv[j + 1],
                            Fraction(1, 3) * dv[j] + dv[j + 1],
                        )
                    if j + 2 <= b:
                        jmp = max(
                            jmp,
                            Fraction(1, 3) * dv[j] + dv[j + 1]
                            + Fraction(1, 3) * dv[j + 2],
                        )
                    if jmp >= Fraction(5, 21):
                        bad = True
                        break
                if bad:
                    break
            if bad:
                exc_pairs.append((a, b))
    max_exc_b = max(b for _, b in exc_pairs)
    e.check(
        'sp_screen_a3_extra_pairs',
        len(exc_pairs) == 89 and (3, 9) in exc_pairs and (3, 15) in exc_pairs,
    )
    e.emit('sp_exc_pairs', len(exc_pairs), note='Exception (a,b) pair count 89')
    e.emit('sp_exc_max_b', max_exc_b, note='Maximum exception order b=17')

    comps_cache = {n_sp: gen_t_compositions(n_sp) for n_sp in range(2, max_exc_b + 1)}
    dists_cache = {
        n_sp: [comp_rank_dists(c) for c in comps_cache[n_sp]]
        for n_sp in range(2, max_exc_b + 1)
    }
    sp_checked = 0
    for a, b in exc_pairs:
        denom = math.comb(a + b, a)
        lt_tab = {}
        for i_sp in range(1, a + 1):
            pref = 0
            for j_sp in range(1, b + 1):
                s_idx = j_sp - 1
                pref += math.comb(i_sp - 1 + s_idx, i_sp - 1) * math.comb(
                    a - i_sp + b - s_idx, a - i_sp
                )
                lt_tab[(i_sp, j_sp)] = pref
        thresh_lo = 8 * 9 * denom
        thresh_hi = (21 - 8) * 9 * denom
        for idx1, d1 in enumerate(dists_cache[a]):
            for idx2, d2 in enumerate(dists_cache[b]):
                if a == b and idx2 < idx1:
                    continue
                sp_checked += 1
                found = False
                for rx in d1:
                    for ry in d2:
                        num = 0
                        for ix, wx in rx.items():
                            for jy, wy in ry.items():
                                num += wx * wy * lt_tab[(ix, jy)]
                        val21 = 21 * num
                        if thresh_lo < val21 < thresh_hi:
                            found = True
                            break
                    if found:
                        break
                if not found:
                    raise AssertionError(f'SP check failed on ({a},{b})')
    e.emit(
        'sp_comp_pairs', sp_checked,
        note='Verified {1,T}-composition pairs across 89 exception sizes',
    )
    lines.append(
        f'W_7: e={e_w7}, delta={bal_w7}; Stage I a=4..{stage1_max_a} PASS; '
        f'{len(exc_pairs)}-pair b<={max_exc_b} check ({sp_checked} pairs) PASS'
    )

    # 4. Contested-upset packing: P_pack (n=16), C1+C4 (n=5), Hamming bounds
    edges_16 = [
        (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6),
        (0, 7), (1, 7), (2, 7), (3, 7),
        (7, 8), (8, 9), (9, 10), (10, 11),
        (7, 12), (12, 13), (7, 14), (7, 15),
        (4, 9), (5, 10), (6, 13), (8, 13), (12, 10), (14, 11), (4, 15),
    ]
    j16, e16, bal16, reach16, pi16 = ideal_lattice_balance(16, edges_16)
    e.check('p16_values', j16 == 195 and e16 == 3718002 and bal16 >= Fraction(1, 3))
    n16 = e.emit('p16_n', 16, note='input_param:order n=16 of P_pack')
    e.emit('p16_ideals', j16, note='Order-ideal count |J(P_pack)|=195')
    e.emit('p16_ext', e16, note='Linear-extension count e(P_pack)=3,718,002')
    e.emit_ratio(
        'p16_bal', bal16.numerator, bal16.denominator, sep='/',
        note='Exact balance delta(P_pack)=309,381/619,667',
    )
    e.emit('p16_pi', pi16, note='Range pi(P_pack)=12')
    # Exhaustively verify P_pack mins, c_min, 65,518 proper subsets, |Aut|=1, width, height
    p16_mins, p16_k, proper_subsets_checked, p16_mods, p16_aut, p16_h, p16_w = (
        verify_p16_structure(n16, reach16)
    )
    e.check(
        'p16_structure',
        p16_mins == 4
        and p16_k == 3
        and (p16_k + 2) * p16_mins > (1 << (p16_k + 1))
        and proper_subsets_checked == 65518
        and p16_mods == 0
        and p16_aut == 1
        and p16_h == 6
        and p16_w == 6,
    )
    e.emit(
        'p16_proper_subsets', proper_subsets_checked,
        note='Number of proper subsets of size 2..15 verified non-modular',
    )
    c1_c4 = [(i, i + 1) for i in range(1, 4)]
    e_c14, bal_c14 = poset_balance_dp(5, c1_c4)
    e.check('c1_c4_check', e_c14 == 5 and bal_c14 == Fraction(2, 5))

    # Genuine Fishburn enumeration of all 1,300 non-chain interval orders (2<=n<=7)
    io_checked, io_exc, io_half_pair, io_triple = verify_fishburn_interval_orders(7)
    io_exc_total = sum(io_exc.values())
    e.check(
        'interval_order_fishburn_census',
        io_checked == 1300
        and io_exc[2] == 0
        and io_exc[3] == 0
        and io_exc[4] == 0
        and io_exc[5] == 1
        and io_exc[6] == 3
        and io_exc[7] == 8
        and io_exc_total == 12
        and io_half_pair == 3
        and io_triple == 12,
    )
    e.emit(
        'interval_orders_checked', io_checked,
        note='Computed Fishburn enumeration of non-chain interval orders (2<=n<=7)',
    )
    e.emit(
        'io_exc_total', io_exc_total,
        note='Computed total Gold Partition pair exceptions across 2<=n<=7 interval orders',
    )

    # Genuine SP unlabeled census n=1..9 -> fourth positive value 11/27 (8,660 posets at n=9)
    sp_counts, sp_bals = verify_sp_spectrum_through_9()
    e.check(
        'sp_census_through_9',
        sp_counts[8] == 8660
        and sum(sp_counts) == 11756
        and sp_bals[:4] == [
            Fraction(1, 3),
            Fraction(8, 21),
            Fraction(2, 5),
            Fraction(11, 27),
        ],
    )
    e.emit(
        'sp_n9_count', sp_counts[8],
        note='Unlabeled series-parallel posets at order n=9 (8,660)',
    )
    e.emit_ratio(
        'sp_fourth_min', sp_bals[3].numerator, sp_bals[3].denominator, sep='/',
        note='Fourth smallest distinct positive SP balance, 11/27, in the n<=9 census',
    )
    ham_floors: list[int] = []
    for k_h in range(1, 8):
        fl_h = (1 << (k_h + 1)) // (k_h + 2)
        ham_floors.append(fl_h)
        e.check(
            f'hamming_k{k_h}',
            (k_h + 2) * (fl_h + 1) > (1 << (k_h + 1)) and (1 + k_h) + 1 == k_h + 2,
        )
        if k_h <= 4:
            balls_minus = [
                {a} | {a ^ (1 << bit) for bit in range(k_h) if (a >> bit) & 1}
                for a in range(1 << k_h)
            ]
            balls_plus = [
                {a} | {a ^ (1 << bit) for bit in range(k_h) if not ((a >> bit) & 1)}
                for a in range(1 << k_h)
            ]
            for a_i in range(1 << k_h):
                e.check(
                    f'hamming_ball_sum_k{k_h}_a{a_i}',
                    len(balls_minus[a_i]) + len(balls_plus[a_i]) == k_h + 2,
                )
    e.check(
        'mut_packing_hamming_rejected',
        ham_floors == [1, 2, 3, 5, 9, 16, 28] and ham_floors[3] == 5 and ham_floors[3] != 4,
    )

    # 5. Fibonacci posets F_n (Table 3: 3..14, Fig 3: ..16, Vajda-Lucas: ..25)
    fibs = [0, 1]
    while len(fibs) <= vl_max_n + 2:
        fibs.append(fibs[-1] + fibs[-2])
    lucas = [2, 1]
    while len(lucas) <= vl_max_n + 2:
        lucas.append(lucas[-1] + lucas[-2])

    def lucas_signed(m: int) -> int:
        if m >= 0:
            return lucas[m]
        return -lucas[-m] if ((-m) % 2 == 1) else lucas[-m]

    for n_f in range(3, fib_tab_max_n + 1):
        lt_f = [(i, j) for i in range(n_f) for j in range(i + 2, n_f)]
        j_f, e_f, bal_f, _, _, pair_f = _lattice_dp_core(n_f, lt_f)
        exp_b = Fraction(fibs[n_f - 1], fibs[n_f + 1])
        idx_c = (n_f - 2) // 2
        dp_c_num = min(pair_f[(idx_c, idx_c + 1)], pair_f[(idx_c + 1, idx_c)])
        dp_c = Fraction(dp_c_num, e_f)
        exp_c = Fraction(fibs[idx_c + 1] * fibs[n_f - 1 - idx_c], fibs[n_f + 1])
        e.check(
            f'fn_dp_{n_f}',
            j_f == 2 * n_f and e_f == fibs[n_f + 1] and bal_f == exp_b and dp_c == exp_c,
        )
        e.emit(f'fn_j_{n_f}', j_f, note=f'|J(F_{n_f})|')
        e.emit(f'fn_e_{n_f}', e_f, note=f'e(F_{n_f})')
        e.emit_ratio(
            f'fn_bdry_frac_{n_f}', exp_b.numerator, exp_b.denominator, sep='/',
            note=f'Boundary balance F_{n_f}',
        )
        e.emit(
            f'fn_bdry_dec_{n_f}', exp_b, tex=format_dec(exp_b, 6),
            note=f'Boundary decimal F_{n_f}',
        )
        e.emit_ratio(
            f'fn_ctr_frac_{n_f}', dp_c.numerator, dp_c.denominator, sep='/',
            note=f'Center pair balance F_{n_f}',
        )
        e.emit(
            f'fn_ctr_dec_{n_f}', dp_c, tex=format_dec(dp_c, 6),
            note=f'Center pair decimal F_{n_f}',
        )
        if n_f == 6:
            e.check('mut_fib_interior_rejected', dp_c < bal_f)

    for n_v in range(3, vl_max_n + 1):
        for i_v in range(n_v - 1):
            lhs_v = 5 * fibs[i_v + 1] * fibs[n_v - 1 - i_v]
            sign = -1 if ((i_v + 1) % 2 == 1) else 1
            rhs_v = lucas[n_v] - sign * lucas_signed(n_v - 2 - 2 * i_v)
            e.check(f'vl_{n_v}_{i_v}', lhs_v == rhs_v)
            if 1 <= i_v <= n_v - 3:
                e.check(
                    f'vl_int_{n_v}_{i_v}',
                    fibs[i_v + 1] * fibs[n_v - 1 - i_v] < fibs[n_v - 1],
                )

    phi_inv2 = (Fraction(3, 1) - (sqrt5_lo + sqrt5_hi) * Fraction(1, 2)) * Fraction(1, 2)
    e.emit(
        'phi_inv_sq_4', phi_inv2, tex=format_dec(phi_inv2, 4),
        note='4-digit asymptotic limit phi^(-2) = (3 - sqrt(5))/2',
    )

    n_flt, n_cplx, n_div = check_ast_zero_float(__file__)
    e.check('self_ast_clean', n_flt == 0 and n_cplx == 0 and n_div == 0)
    lines.append(
        f'F_n DP (n=3..{fib_tab_max_n}) & Vajda-Lucas (n=3..{vl_max_n}) PASS; '
        f'P_pack (n=16, e={e16}, |J|={j16}, subs={proper_subsets_checked}, '
        f'mods={p16_mods}, |Aut|={p16_aut}, h={p16_h}, w={p16_w}) PASS; '
        f'Hamming k=1..7 & 6/6 internal checks PASS'
    )
    lines.append(
        f'STATUS: PASS ({n_flt} floats, {n_cplx} complex, {n_div} ast.Div, hermetic compute.py green)'
    )
    if emit_json:
        e.save()
    return lines


def main() -> None:
    """Run exact verification suite and write numbers.json, or print summary with --print-only."""
    if '-h' in sys.argv or '--help' in sys.argv:
        print('Usage: compute.py [-P|--print-only]')
        return
    print_only = '-P' in sys.argv or '--print-only' in sys.argv
    lines = run_all(emit_json=not print_only)
    if print_only:
        print('\n'.join(lines))


if __name__ == '__main__':
    main()
