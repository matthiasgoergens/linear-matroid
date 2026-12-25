"""Finite checks for the rare dyadic split construction.

Use integer multiplicities and exact rational arithmetic for the pair law.
The anchor checks are random examples of guard placement, not proofs of
its concentration or tests of the full channel algorithm.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, isclose, log2
from random import Random


def entropy(counts):
    n = sum(counts)
    return sum(w/n * log2(n/w) for w in counts if w)


def split(states, bit):
    """A state is the satellite's macro, resident win indicator and mass."""
    by_bit = [[], []]
    for state in states:
        by_bit[int(bool(state[0] & bit))].append(state)
    total = sum(w for _, _, w in states)
    wins = sum(w*y for _, y, w in states)
    masses = [sum(w for _, _, w in side) for side in by_bit]
    gain = F(0)
    for side, mass in zip(by_bit, masses):
        if mass:
            posterior = F(sum(w*y for _, y, w in side), mass)
            gain += 2 * F(mass, total) * (posterior - F(wins, total))**2
    return entropy(masses), gain


def pair(d, home):
    states = [(home, winner, 7*d) for winner in (0, 1)]
    for j in range(d):
        dest = home ^ (1 << j)
        states.append((dest, int(dest > home), 2))
    dest_mass = Counter()
    for dest, _, weight in states:
        dest_mass[dest] += weight
    total = sum(dest_mass.values())
    assert total == 16*d

    # With an anchored satellite the guard anchors identify its macro.
    # If the resident is anchored too, the tie order at home is known.
    for dest in dest_mass:
        known = [s for s in states if s[0] == dest]
        for resident_anchor in (False, True):
            for _, win, _ in known:
                posterior = [s for s in known if not resident_anchor or s[1] == win]
                assert all(split(posterior, 1 << j) == (0, 0) for j in range(d))

    # A resident anchor alone gives no information. With no satellite
    # anchor the split gains and entropies telescope over the path.
    info = 0.
    gain = F(0)
    initial = F(sum(y*w for _, y, w in states), total)
    live = states
    for depth in range(d):
        bit = 1 << (d-depth-1)
        t, g = split(live, bit)
        mass = sum(w for _, _, w in live)
        survival = F(mass, total)
        p = F(1, 8*d-depth)
        assert survival == 1-F(depth, 8*d)
        stay = [s for s in live if (s[0] & bit) == (home & bit)]
        mean = F(sum(w*y for _, y, w in stay), mass-2)
        move_win = int(not (home & bit))
        assert F(7, 16) <= mean <= F(9, 16)
        assert isclose(t, entropy([1, 8*d-depth-1]))
        assert g == 2*p*(1-p)*(move_win-mean)**2
        assert p/3 <= g <= 2*p/3
        gain += survival*g
        info += float(survival)*t
        live = stay
    assert isclose(info, entropy(dest_mass.values()))
    assert isclose(info, entropy([1, 7])+log2(d)/8)
    assert gain == 2*initial*(1-initial)-F(7, 8)*F(1, 2)


def correlated(home):
    """Three pairs, with a fair bit shared by each two move-level indices."""
    b = 2
    d = 2**b
    labels = range(b+1)
    edges = list(combinations(labels, 2))
    neighbors = [[j for j in labels if j != i] for i in labels]
    worlds = []
    for bits in product((0, 1), repeat=len(edges)):
        shared = dict(zip(edges, bits))
        levels = [sum(shared[tuple(sorted((i, j)))] << (b-1-k)
                      for k, j in enumerate(neighbors[i])) for i in labels]
        for enabled in product((False, True), repeat=len(labels)):
            moves = tuple(levels[i] if enabled[i] else d for i in labels)
            dest = [home ^ (1 << (d-1-j)) if j < d else home for j in moves]
            for i in labels:
                if enabled[i]:
                    level = d - (dest[i] ^ home).bit_length()
                    for k, j in enumerate(neighbors[i]):
                        bit = (level >> (b-1-k)) & 1
                        assert bit == shared[tuple(sorted((i, j)))]
                else:
                    assert dest[i] == home
            # Integrate out stationary tie coins. Neither the destination
            # nor any dyadic split reveals the coin of an unanchored pair.
            twice_win = [1 if z == home else 2*int(z > home) for z in dest]
            worlds.append((moves, twice_win, 7**enabled.count(False)))

    histories = 0
    expected_info = 0.
    total = sum(w for _, _, w in worlds)
    destinations = Counter()
    for moves, _, w in worlds:
        destinations[moves] += w
    for depth in range(d):
        histories_at_depth = defaultdict(list)
        for moves, wins, w in worlds:
            prior = tuple(j if j < depth else d for j in moves)
            histories_at_depth[prior].append((moves, wins, w))
        for prior, states in histories_at_depth.items():
            histories += 1
            live = [i for i in labels if prior[i] == d]
            groups = defaultdict(list)
            for moves, wins, w in states:
                answer = tuple(moves[i] == depth for i in live)
                groups[answer].append((moves, wins, w))
            masses = {a: sum(w for _, _, w in row) for a, row in groups.items()}
            mass = sum(masses.values())
            t = entropy(masses.values())
            expected_info += t*mass/total
            g = F(0)
            sum_p = F(0)
            marginal_h = 0.
            for pos, i in enumerate(live):
                moving = sum(q for a, q in masses.items() if a[pos])
                sum_p += F(moving, mass)
                marginal_h += entropy([moving, mass-moving])
                mean = F(sum(w*y[i] for _, y, w in states), 2*mass)
                for a, row in groups.items():
                    post = F(sum(w*y[i] for _, y, w in row), 2*masses[a])
                    g += 2*F(masses[a], mass)*(post-mean)**2
            assert g >= sum_p/8
            assert t <= marginal_h + 1e-12
    assert isclose(expected_info, entropy(destinations.values()))
    return histories


def guard_trial(d, width, rng):
    """Sample anchors by home ID, then sort by their realised positions."""
    macros = 1 << d
    n = width*macros
    count = ceil(n/(1+log2(n)))
    quarter = width//4
    anchors = []
    for label in rng.sample(range(n), count):
        home, offset = divmod(label, width)
        if offset < quarter or offset >= width-quarter:
            anchors.append((home, 0 if offset < quarter else 2))
            continue
        dest = home
        if offset % 2:
            draw = rng.randrange(8*d)
            if draw < d:
                dest ^= 1 << draw
        anchors.append((dest, 1))
    anchors.sort()
    # Check both possible boundary anchors for the rounded rank.
    for i in range(1, macros):
        rank = count*i//macros
        assert all(a in ((i-1, 2), (i, 0)) for a in anchors[rank-1:rank+1])


if __name__ == '__main__':
    cases = 0
    for d in range(1, 10):
        for home in range(1 << d):
            pair(d, home)
            cases += 1
    print(f'{cases} dyadic pair laws passed')
    checked = sum(correlated(home) for home in range(16))
    print(f'{checked} correlated split histories passed')
    rng = Random(8712)
    for d in (3, 4, 5, 6):
        for _ in range(4):
            guard_trial(d, 1 << 15, rng)
    print('16 sampled guard checks passed')
