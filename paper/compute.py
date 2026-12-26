"""Hermetic exact computation script for ModularFlatPacking."""

# Standard Library
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import math
from random import Random

# First Party
from ouropen_emit import Emitter


def _check(ok: bool, msg: str = 'exact check failed') -> None:
    if not ok:
        raise AssertionError(msg)


def _format_scaled(scaled: int, places: int) -> str:
    scale = 10 ** places
    whole, frac = divmod(scaled, scale)
    return f'{whole}.{frac:0{places}d}'


def _ceil_decimal(val: F, places: int) -> str:
    """Directed upward decimal rounding of exact rational `val`."""
    scale = 10 ** places
    scaled = (val.numerator * scale + val.denominator - 1) // val.denominator
    _check(val <= F(scaled, scale))
    _check(F(scaled - 1, scale) < val)
    return _format_scaled(scaled, places)


def _floor_decimal(val: F, places: int) -> str:
    """Directed downward decimal rounding of exact rational `val`."""
    scale = 10 ** places
    scaled = (val.numerator * scale) // val.denominator
    _check(F(scaled, scale) <= val)
    _check(val < F(scaled + 1, scale))
    return _format_scaled(scaled, places)


def _ceil_offset_sqrt(offset: int, coeff: int, rad: int, places: int) -> str:
    """Directed upward decimal rounding of `offset + coeff * sqrt(rad)`."""
    scale = 10 ** places
    target = coeff * coeff * scale * scale * rad
    root = math.isqrt(target)
    if root * root < target:
        root += 1
    _check(root * root >= target)
    _check((root - 1) * (root - 1) < target)
    return _format_scaled(offset * scale + root, places)


def _span_f2(points):
    out = {0}
    for v in points:
        if v not in out:
            out |= {v ^ x for x in out}
    return out


def _dim_f2(space) -> int:
    return len(space).bit_length() - 1


def _subsets(ids):
    ids = tuple(ids)
    for n in range(len(ids) + 1):
        yield from combinations(ids, n)


def _packs(blocks, ids) -> bool:
    space = _span_f2(v for i in ids for v in blocks[i])
    return _dim_f2(space) == sum(_dim_f2(blocks[i]) for i in ids)


def _flag(labels):
    last = F(0)
    for t in sorted(set(labels.values())):
        flat = _span_f2(v for (_, v), h in labels.items() if h >= t)
        yield t, t - last, flat
        last = t


def _price(block, labels):
    return sum((w * _dim_f2(block & flat) for _, w, flat in _flag(labels)), F(0))


def _height(v, labels):
    return max((t for t, _, flat in _flag(labels) if v in flat), default=F(0))


def _adapt(block, labels):
    a = {v: _height(v, labels) for v in block if v}
    basis = []
    for v in sorted(a, key=lambda x: (-a[x], x)):
        if v not in _span_f2(basis):
            basis.append(v)
    _check(_span_f2(basis) == block)
    _check(sum((a[v] for v in basis), F(0)) == _price(block, labels))
    return [(v, a[v]) for v in basis]


def _extract(records, ids, weights, gains, blocks):
    chosen = set()
    points = []
    for i in reversed(ids):
        prior = [pair for j in ids if j < i for pair in records[j]]
        prev = []
        for v, u in records[i]:
            if v in _span_f2(points + prev + [b for b, h in prior if h >= u]):
                break
            prev.append(v)
        else:
            points.extend(prev)
            chosen.add(i)
    _check(_packs(blocks, chosen))
    score = sum((weights[j] for j in chosen), F(0))
    _check(score >= sum((gains[j] for j in ids), F(0)))
    return chosen, score


def _insert(chains, history, key, a, g, alpha):
    v = key[1]
    _check(_height(v, history) == a)
    tips = [chain[-1] for chain in chains]
    if v in _span_f2(b for _, b in tips):
        candidates = [
            j for j in range(len(tips))
            if v not in _span_f2(b for l, (_, b) in enumerate(tips) if j != l)
        ]
        j = min(candidates, key=lambda l: history[tips[l]])
        _check(history[tips[j]] == a and a + g > alpha * a)
        chains[j].append(key)
    else:
        _check(a == F(0))
        chains.append([key])
    history[key] = a + g
    for t, _, flat in _flag(history):
        _check(flat == _span_f2(c[-1][1] for c in chains if history[c[-1]] >= t))


def _run(blocks, weights, alpha, length, stats, bucket, value=None, coins=None,
         restrictions=False):
    records, gains, history, costs = {}, {}, {}, {}
    live, chains = set(), []
    alpha = F(alpha)
    weights = [F(w) for w in weights]
    k = max(map(_dim_f2, blocks))
    r = _dim_f2(_span_f2(v for space in blocks for v in space))
    total = F(0)
    lost = F(0)
    for i, block in enumerate(blocks):
        if value is not None:
            weights[i] = F(value(live | {i}) - value(live))
        old = {key: u for key, u in history.items() if key[0] in live}
        costs[i] = cost = _price(block, old)
        _check(cost == _price(block, history))
        if length:
            _check(len(live | {i}) <= r * length + 1)
            if len(live) == r * length:
                stats['extra_slot'] += 1
                stats[f'{bucket}_extra_slot'] += 1
        if weights[i] <= alpha * cost or (coins and not coins[i]):
            continue
        g = gains[i] = weights[i] - cost
        records[i] = []
        for v, a in _adapt(block, old):
            _insert(chains, history, (i, v), a, g, alpha)
            records[i].append((v, a + g))
        live = {j for c in chains for j, _ in c[-length:]}
        total += _dim_f2(block) * g
        _check(total == sum((w * _dim_f2(f) for _, w, f in _flag(history)), F(0)))
        lost = sum(
            (_dim_f2(blocks[j]) * gains[j] for j in records if j not in live),
            F(0),
        )
        if length:
            _check(len(live) <= r * length)
            _check(lost * alpha**length <= total)
        else:
            _check(lost == F(0))
    ev = len(records) - len(live)
    stats['evictions'] += ev
    stats[f'{bucket}_evictions'] += ev
    stats['runs'] += 1
    stats[f'{bucket}_runs'] += 1
    if restrictions:
        for ids in _subsets(records):
            _extract(records, ids, weights, gains, blocks)
            stats['restrictions'] += 1
            stats[f'{bucket}_restrictions'] += 1
    chosen, ans = _extract(records, sorted(live), weights, gains, blocks)
    if value is not None:
        val_chosen = F(value(chosen))
        _check(val_chosen >= ans)
        return val_chosen
    for j, block in enumerate(blocks):
        z = _price(block, history)
        _check(z >= costs[j] + _dim_f2(block) * gains.get(j, F(0)))
        _check(weights[j] <= alpha * z)
    optimum = max(
        (sum((weights[j] for j in ids), F(0))
         for ids in _subsets(range(len(blocks)))
         if _packs(blocks, ids)),
        default=F(0),
    )
    q = F(1, alpha**length) if length else F(0)
    _check(optimum <= alpha * total)
    _check(optimum * (1 - q) <= alpha * k * ans)
    return optimum, ans, F(lost, total) if total else F(0)


def _check_uniform_flags(stats):
    ground = set(range(4))

    def closure(s):
        return s if len(s) < 3 else ground

    def threshold(v, labels):
        return max(
            (t for t in set(labels.values())
             if t and v in closure({b for b, h in labels.items() if h >= t})),
            default=F(0),
        )

    for labels in product(range(3), repeat=4):
        old = {idx: F(val) for idx, val in enumerate(labels)}
        flats = [
            closure({b for b, h in old.items() if h >= t})
            for t in (F(1), F(2))
        ]
        for block in map(set, _subsets(ground)):
            if not block or block != closure(block):
                continue
            d = min(3, len(block))
            cost = sum(
                (F(d + min(3, len(f)) - min(3, len(f | block))) for f in flats),
                F(0),
            )
            local = cost == sum((F(min(3, len(f & block))) for f in flats), F(0))
            possible = False
            for basis in permutations(block, d):
                current = old.copy()
                heights = []
                for v in basis:
                    h = threshold(v, current)
                    heights.append(h)
                    current[v] = h + F(1)
                if (sum(heights, F(0)) == cost
                        and heights == sorted(heights, reverse=True)):
                    possible = True
                    break
            _check(possible == local)
            stats['nonmodular_failures' if not local else 'local_ok'] += 1
    _check(stats['nonmodular_failures'] == 42)
    _check(stats['local_ok'] == 849)


def _check_gjs_examples():
    """Verify GJS Lemma 1 (2 matroids) and Proposition 21 (3 matroids)."""
    eps = F(1, 10)
    elems_l1 = ['a', 'b', 'c', 'd']
    w_l1 = {'a': F(1), 'b': F(1) + eps, 'c': 2 * eps, 'd': 3 * eps}

    def indep_l1_m1(s):
        return not ({'a', 'b'} <= s)

    def indep_l1_m2(s):
        return len(s) <= 2

    def rank_from_indep(indep, s):
        best = 0
        for r in range(len(s) + 1):
            for sub in combinations(s, r):
                if indep(set(sub)):
                    best = r
                    break
        return best

    def cl_from_indep(indep, s, ground):
        rs = rank_from_indep(indep, s)
        return {x for x in ground if rank_from_indep(indep, s | {x}) == rs}

    def run_k_matroid(elems, weights, indeps):
        ground = set(elems)
        k = len(indeps)
        stack = []
        for e in elems:
            ths = []
            for j in range(k):
                vals = sorted({rec[2][j] for rec in stack}, reverse=True)
                th = F(0)
                for t in vals:
                    hi = {rec[0] for rec in stack if rec[2][j] >= t}
                    if e in cl_from_indep(indeps[j], hi, ground):
                        th = t
                        break
                ths.append(th)
            cost = sum(ths, F(0))
            if weights[e] > cost:
                g = weights[e] - cost
                labs = tuple(th + g for th in ths)
                stack.append((e, g, labs))
        naive = set()
        for e, _, _ in reversed(stack):
            if all(indep(naive | {e}) for indep in indeps):
                naive.add(e)
        guarded = set()
        for idx in range(len(stack) - 1, -1, -1):
            e, _, labs = stack[idx]
            prior = stack[:idx]
            ok = True
            for j in range(k):
                qj = {rec[0] for rec in prior if rec[2][j] >= labs[j]}
                if e in cl_from_indep(indeps[j], guarded | qj, ground):
                    ok = False
                    break
            if ok:
                guarded.add(e)
        _check(all(indep(guarded) for indep in indeps))
        gain_sum = sum((rec[1] for rec in stack), F(0))
        guarded_w = sum((weights[e] for e in guarded), F(0))
        naive_w = sum((weights[e] for e in naive), F(0))
        _check(guarded_w >= gain_sum)
        opt_w = max(
            sum((weights[e] for e in sub), F(0))
            for sub in _subsets(elems)
            if all(indep(set(sub)) for indep in indeps)
        )
        return stack, naive, naive_w, guarded, guarded_w, gain_sum, opt_w

    st1, nv1, nvw1, gd1, gdw1, gs1, opt1 = run_k_matroid(
        elems_l1, w_l1, [indep_l1_m1, indep_l1_m2]
    )
    _check(len(st1) == 4)
    _check(nv1 == {'c', 'd'} and nvw1 == 5 * eps)
    _check(gd1 == {'a', 'd'} and gdw1 == F(1) + 3 * eps)
    _check(gs1 == F(1) + 3 * eps and opt1 == F(1) + 4 * eps)

    elems_p21 = ['a', 'x', 'y', 'z', 'b']
    w_p21 = {'a': F(1), 'x': F(3), 'y': F(3), 'z': F(3), 'b': F(8)}

    def make_p21(ban_pair, needed):
        def indep(s):
            if len(s) >= 4:
                return False
            if ban_pair <= s:
                return False
            if len(s) == 3 and needed not in s:
                return False
            return True
        return indep

    st2, nv2, nvw2, gd2, gdw2, gs2, opt2 = run_k_matroid(
        elems_p21, w_p21,
        [make_p21({'a', 'x'}, 'z'),
         make_p21({'a', 'y'}, 'x'),
         make_p21({'a', 'z'}, 'y')],
    )
    _check(len(st2) == 5 and gs2 == F(9))
    _check(gd2 == {'x', 'b'} and gdw2 == F(11) and opt2 == F(11))
    return {
        'l1_naive_num': nvw1.numerator,
        'l1_naive_den': nvw1.denominator,
        'l1_guarded_num': gdw1.numerator,
        'l1_guarded_den': gdw1.denominator,
        'l1_opt_num': opt1.numerator,
        'l1_opt_den': opt1.denominator,
        'p21_gain_sum': int(gs2),
        'p21_guarded_weight': int(gdw2),
        'p21_opt_weight': int(opt2),
    }


def _random_blocks(rng, n):
    out = []
    for _ in range(n):
        d = rng.randint(1, 3)
        b = {0}
        while _dim_f2(b) < d:
            b = _span_f2([*b, rng.randrange(1, 32)])
        out.append(b)
    return out


def main() -> None:
    e = Emitter()
    stats = Counter()
    _check_uniform_flags(stats)
    gjs = _check_gjs_examples()

    planes = sorted(
        {tuple(sorted(_span_f2(pair))) for pair in combinations(range(1, 8), 2)}
    )
    _check(len(planes) == 7)
    f2_triple_count = 0
    for ids in product(range(7), repeat=3):
        blocks = [set(planes[i]) for i in ids]
        for w in product((1, 2, 4), repeat=3):
            _run(blocks, w, 1, 0, stats, 'triples', restrictions=True)
            f2_triple_count += 1
    basis_ex = _adapt(_span_f2([1, 2]), {(0, 3): F(1), (0, 4): F(1)})
    _check(basis_ex == [(3, F(1)), (1, F(0))])

    for k in range(1, 5):
        blocks = [_span_f2(1 << j for j in range(k))]
        for i in range(k):
            blocks.append(
                _span_f2(
                    [1 << i]
                    + [1 << (k + i * (k - 1) + j) for j in range(k - 1)]
                )
            )
        _check(_run(blocks, [1] * (k + 1), 1, 0, stats, 'sharp_k') == (F(k), F(1), F(0)))

    beta = F(20001, 10000)
    loss_rel_fracs = {}
    for length in range(1, 7):
        w = [beta**i for i in range(length + 1)]
        _, _, loss = _run([{0, 1}] * len(w), w, 2, length, stats, 'rank1')
        _check(loss == beta**(-length))
        rel = (F(2) ** length) * loss
        _check(F(99, 100) < rel < F(1))
        loss_rel_fracs[length] = rel

    _run([{0, 1}] * 3, [1, 2, 4], F(19, 10), 2, stats, 'probe')
    _check(stats['probe_extra_slot'] == 1)

    rng = Random(210204348)
    random_stream_count = 0
    for trial in range(360):
        blocks = _random_blocks(rng, 8)
        weights = [rng.randrange(100) for _ in blocks]
        _run(blocks, weights, 1, 0, stats, 'seeded', restrictions=True)
        _run(blocks, weights, F(3, 2), 1 + trial % 3, stats, 'seeded')
        random_stream_count += 1

    n = 5
    submod_instance_count = 0
    for trial in range(32):
        submod_instance_count += 1
        blocks = _random_blocks(rng, n)
        k = max(map(_dim_f2, blocks))
        features = [rng.randrange(1, 256) for _ in blocks]
        arcs = [
            (i, j, rng.randrange(8))
            for i in range(n) for j in range(n) if i != j
        ]

        def cover(s):
            mask = 0
            for i in s:
                mask |= features[i]
            return mask.bit_count()

        def cut(s):
            return sum(w for i, j, w in arcs if i in s and j not in s)

        feasible = [set(ids) for ids in _subsets(range(n)) if _packs(blocks, ids)]
        length = trial % 3
        q = F(1, 2**length) if length else F(0)
        c = F(1) + F(k) * q / (F(1) - q)
        factor = c * F(2 * k + 2)
        ans = _run(blocks, [0] * n, 2, length, stats, 'submod', cover)
        _check(isinstance(factor * ans, F))
        _check(F(max(map(cover, feasible))) <= factor * ans)
        p = F(1, 1 + 2 * k)
        mean = F(0)
        for coins in product((0, 1), repeat=n):
            prob = p**sum(coins) * (F(1) - p)**(n - sum(coins))
            mean += prob * _run(blocks, [0] * n, 2, length, stats, 'submod', cut, coins)
            stats['coin_vectors'] += 1
        _check(isinstance(factor * mean, F))
        _check((F(1) - p) * F(max(map(cut, feasible))) <= factor * mean)

    _check(stats['evictions'] == 69 and stats['coin_vectors'] == 1024)
    _check(stats['runs'] == 11048 and stats['restrictions'] == 38248)
    _check(stats['seeded_evictions'] == 61 and stats['seeded_extra_slot'] == 3)
    _check(stats['rank1_evictions'] == 6 and stats['rank1_extra_slot'] == 6)
    _check(stats['probe_evictions'] == 1 and stats['probe_extra_slot'] == 1)
    _check(stats['submod_evictions'] == 1 and stats['submod_extra_slot'] == 0)
    _check(stats['extra_slot'] == 10)

    # Exact rational pruning parameter table with directed upward rounding
    param_specs = [
        ('k2e50', 2, F(1, 2)),
        ('k2e10', 2, F(1, 10)),
        ('k3e50', 3, F(1, 2)),
        ('k3e10', 3, F(1, 10)),
        ('k4e50', 4, F(1, 2)),
        ('k4e10', 4, F(1, 10)),
    ]
    for tag, k_val, eps_val in param_specs:
        alpha = F(1) + eps_val / F(2 * k_val)
        rhs = F(2) * (F(k_val) + eps_val) / eps_val
        L_val = 1
        while alpha**L_val < rhs:
            L_val += 1
        _check(alpha**L_val >= rhs)
        _check(L_val == 1 or alpha**(L_val - 1) < rhs)
        q_val = F(1, alpha**L_val)
        exact_ratio = alpha * F(k_val) / (F(1) - q_val)
        _check(exact_ratio <= F(k_val) + eps_val)
        ratio_up = _ceil_decimal(exact_ratio, 4)
        _check(F(ratio_up) <= F(k_val) + eps_val)
        e.emit(f'param_{tag}_alpha', f'{alpha.numerator}/{alpha.denominator}',
               note=f'Exact rational threshold alpha for k={k_val}, eps={eps_val}')
        e.emit(f'param_{tag}_L', L_val,
               note=f'Minimal integer tail length L for k={k_val}, eps={eps_val}')
        e.emit(f'param_{tag}_ratio', ratio_up,
               note=f'Directed-upward 4-decimal certified upper bound on alpha*k/(1-q) for k={k_val}, eps={eps_val}')

    # Directed-upward 3-decimal upper bounds for non-integer unpruned optimal submodular ratios
    for k_val in (2, 3):
        mono_up = _ceil_offset_sqrt(k_val + 1, 2, k_val, 3)
        e.emit(f'submod_mono_k{k_val}', mono_up,
               note=f'Directed-upward 3-decimal upper bound on unpruned optimal monotone ratio k+1+2*sqrt(k) at k={k_val}')
    for k_val in (1, 2, 4):
        gen_up = _ceil_offset_sqrt(k_val + 2, 2, k_val + 1, 3)
        e.emit(f'submod_gen_k{k_val}', gen_up,
               note=f'Directed-upward 3-decimal upper bound on unpruned optimal general ratio k+2+2*sqrt(k+1) at k={k_val}')

    # Exact Figure 1(b) L=1 values at alpha = 5/4
    for k_val in (2, 3, 4):
        r_l1 = F(5, 4) * F(k_val) / (F(1) - F(4, 5))
        if r_l1.denominator == 1:
            r_str = str(r_l1.numerator)
        else:
            r_str = f'{float(r_l1):.2f}'.rstrip('0').rstrip('.')
        e.emit(f'fig1b_l1_k{k_val}', r_str,
               note=f'Exact ratio alpha*k/(1-alpha^(-1)) at alpha=5/4, L=1, k={k_val}')

    e.check('u34_exact_match', stats['local_ok'] + stats['nonmodular_failures'] == 891)
    e.check('all_runs_passed', stats['runs'] == 11048)
    e.check('gjs_examples_passed', gjs['p21_guarded_weight'] == 11)

    e.emit('u34_total', stats['local_ok'] + stats['nonmodular_failures'],
           note='Total two-level U(3,4) prefix-flat configurations tested')
    e.emit('u34_ok', stats['local_ok'],
           note='U(3,4) configurations satisfying both local modularity and sequential ordering')
    e.emit('u34_fail', stats['nonmodular_failures'],
           note='U(3,4) configurations failing both local modularity and sequential ordering')
    e.emit('f2_planes', len(planes),
           note='Number of 2-dimensional subspaces in F_2^3')
    e.emit('f2_triple_streams', f2_triple_count,
           note='Exhaustive ordered plane triples times weight triples in {1,2,4}^3')
    e.emit('f2_triple_restrictions', stats['triples_restrictions'],
           note='Retained-subset reverse-scan checks across the exhaustive F_2^3 plane triples')
    e.emit('total_runs', stats['runs'],
           note='Total deterministic and randomized algorithm runs verified')
    e.emit('total_restrictions', stats['restrictions'],
           note='Total retained-subset reverse-scan checks verified')
    e.emit('total_evictions', stats['evictions'],
           note='Total record evictions observed across all pruned runs')
    e.emit('extra_slot_hits', stats['extra_slot'],
           note='Total instances reaching exact r*L live records before incoming insertion across all suites')
    e.emit('random_streams', random_stream_count,
           note='Seeded 8-block random streams over F_2^5 tested unpruned and pruned')
    e.emit('random_runs', stats['seeded_runs'],
           note='Total runs (unpruned plus pruned) on the 360 seeded 8-block streams over F_2^5')
    e.emit('random_restrictions', stats['seeded_restrictions'],
           note='Retained-subset reverse-scan checks on the 360 seeded 8-block streams over F_2^5')
    e.emit('random_evictions', stats['seeded_evictions'],
           note='Record evictions observed on the 360 seeded 8-block streams over F_2^5')
    e.emit('random_extra_slots', stats['seeded_extra_slot'],
           note='Peak r*L arrival-slot hits observed on the 360 seeded 8-block streams over F_2^5')
    e.emit('rank1_evictions', stats['rank1_evictions'],
           note='Record evictions observed in the 6 geometric rank-1 sharpness runs (L=1..6)')
    e.emit('rank1_extra_slots', stats['rank1_extra_slot'],
           note='Peak r*L arrival-slot hits observed in the 6 geometric rank-1 sharpness runs (L=1..6)')
    e.emit('probe_evictions', stats['probe_evictions'],
           note='Record evictions in the explicit 3-item rank-1 peak-slot probe')
    e.emit('probe_extra_slots', stats['probe_extra_slot'],
           note='Peak r*L arrival-slot hits in the explicit 3-item rank-1 peak-slot probe')
    e.emit('submod_instances', submod_instance_count,
           note='Random 5-item submodular test instances over F_2^5')
    e.emit('submod_runs', stats['submod_runs'],
           note='Total deterministic monotone plus randomized directed-cut runs')
    e.emit('submod_evictions', stats['submod_evictions'],
           note='Record evictions observed across the submodular suite')
    e.emit('coin_vectors', stats['coin_vectors'],
           note='Exact coin-cube paths evaluated for randomized directed cut')
    e.emit('loss_l1_exact', f'{loss_rel_fracs[1].numerator}/{loss_rel_fracs[1].denominator}',
           note='Exact rational fraction (W_del/W)/q reached at L=1, alpha=2, beta=20001/10000')
    e.emit('loss_l1_pct', _floor_decimal(F(100) * loss_rel_fracs[1], 3),
           note='Directed-downward 3-decimal percentage lower bound on (W_del/W)/q at L=1, alpha=2, beta=20001/10000')
    e.emit('loss_l6_pct', _floor_decimal(F(100) * loss_rel_fracs[6], 3),
           note='Directed-downward 3-decimal percentage lower bound on (W_del/W)/q at L=6, alpha=2, beta=20001/10000')
    e.emit('gjs_l1_naive', f'{gjs["l1_naive_num"]}/{gjs["l1_naive_den"]}',
           note='Naive reverse greedy weight on GJS Lemma 1 instance at eps=1/10')
    e.emit('gjs_l1_guarded', f'{gjs["l1_guarded_num"]}/{gjs["l1_guarded_den"]}',
           note='Label-guarded reverse scan weight on GJS Lemma 1 instance at eps=1/10')
    e.emit('gjs_l1_opt', f'{gjs["l1_opt_num"]}/{gjs["l1_opt_den"]}',
           note='Optimal weight on GJS Lemma 1 instance at eps=1/10')
    e.emit('gjs_p21_gain', gjs['p21_gain_sum'],
           note='Total admission gain g(S) on GJS Proposition 21 instance')
    e.emit('gjs_p21_guarded', gjs['p21_guarded_weight'],
           note='Label-guarded reverse scan weight on GJS Proposition 21 instance')
    e.save()


if __name__ == '__main__':
    main()
