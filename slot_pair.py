"""Two nested chains with all cross-chain pairs crossing. See SLOT_PAIR.md."""
import slot_cross


def split(n, jobs):
    ids = slot_cross.ordering(n, jobs)
    chains = [[], []]
    side = 0
    for j in ids:
        a, b = jobs[j]
        if chains[side] and b > chains[side][-1][1]:
            if side:
                raise ValueError('not two chains')
            side = 1
        chains[side].append((a, b))
    left, right = chains
    if right and not (left[-1][0] < right[0][0] and right[-1][0] < left[-1][1]
                      and left[0][1] < right[-1][1]):
        raise ValueError('not all cross')
    return ids, left, right


def schedule(cost, jobs, **backends):
    n = len(cost)
    jobs = list(jobs)
    ids, left, right = split(n, jobs)
    if not right:
        return slot_cross.schedule(cost, jobs, hybrid=False, **backends)
    for relaxed in (left + [(right[0][0], b) for _, b in right],
                    [(a, left[0][1]) for a, _ in left] + right):
        slots = slot_cross.schedule(cost, relaxed, hybrid=False, **backends)
        used = [False]*n
        for x in slots:
            used[x] = True
        pref = [0]
        for flag in used:
            pref.append(pref[-1]+flag)
        if all(pref[b]-pref[a] >= k for chain in (left,right)
               for k,(a,b) in enumerate(reversed(chain),1)):
            return slot_cross.assign(n,jobs,ids,used)
    raise ValueError("infeasible")
