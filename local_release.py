"""Exact random projections via small ordinary minors and one shared repair."""
from math import isqrt

from cross_release import pooled
from key_repair import repair
from table_route import local_candidates
from sorted_minor import solve_sorted


def batch(rank, ground, basis, blocks, train, levels, order, least, greatest, rng, solve, *,
          shrink=None):
    """For disjoint blocks, solve(rank, domain) returns a minimum basis.
    Pass shrink=(before, D) to remove the sorted core at expected
    total oracle volume at most (1+1/D) times the non-core count.
    Explicit train and blocks allow adversarial tests of correctness.
    """
    blocks = list(blocks)
    core, = pooled(rank, ground, [basis-train], set(), levels, order, greatest, rng)
    sequence = list(order(core))
    lists = local_candidates(rank, ground, basis, train, core, blocks,
                             lambda _: sequence, least, greatest, rng)
    fixed = [basis-t for t in blocks]
    pred, occurrences = set(), set()
    for j, (domain, c) in enumerate(zip(lists, fixed, strict=True)):
        def minor(a, c=c):
            return rank(c | a) - len(c)
        assert len(domain) <= 2*len(blocks[j])
        if domain:
            if shrink is None:
                answer = solve(minor, domain)
            else:
                before, divisor = shrink
                chain = [x for x in sequence if x in domain]
                answer = solve_sorted(minor, domain, chain, solve, before,
                                      least, greatest, rng, D=divisor)
            pred.update((j, x) for x in answer)
        if blocks[j]:
            occurrences.update((j, x) for x in ground-c)

    def direct_sum(a):
        by_block = {}
        for j, x in a:
            by_block.setdefault(j, set()).add(x)
        return sum(rank(fixed[j] | xs)-len(fixed[j]) for j, xs in by_block.items())

    exact = repair(direct_sum, occurrences, pred, lambda i: i[1],
                   order, least, greatest, rng)
    answers = [set() for _ in blocks]
    for j, x in exact:
        answers[j].add(x)
    return answers


def partition(rank, ground, basis, order, least, greatest, rng, solve, count=None, *,
              shrink=None):
    """Return nonempty colour classes and their separate answers."""
    length = max(2, len(ground).bit_length())
    levels = (length-1).bit_length()
    scale = length*levels
    minimum = scale * max(4, 1+isqrt(scale-1))
    if count is None:
        count = minimum
    if count < minimum:
        raise ValueError("too few colours for the stated bound")
    colours = {}
    for i in basis:
        colours.setdefault(rng.randrange(count), set()).add(i)
    train = {i for i in basis if not rng.randrange(scale)}
    blocks = list(colours.values())
    return blocks, batch(rank, ground, basis, blocks, train, levels, order,
                         least, greatest, rng, solve, shrink=shrink)
