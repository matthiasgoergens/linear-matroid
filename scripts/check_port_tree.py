"""Compare the delayed-chunk predictor to direct submodular minimisation.

Use small chunks even below the theorem's cutoff to exercise mixed
vertices. Enumerating actual prefixes stands in for comparison solvers.
"""
from random import Random


def trial(rng):
    k = rng.randint(2, 6)
    adj = [0]*k
    for i in range(1,k):
        bit = 1 << (i-1)
        adj[i] |= bit
        adj[rng.randrange(i)] |= bit
    states = list(range(1 << (k-1)))
    # Private labels are binary columns. Each edge bit activates
    # multiple extra columns at both ends, for a modular rebate.
    sizes = [rng.randint(2,15) for _ in adj]
    ts = [rng.choice([0,2,3,4]) for _ in adj]
    order = [(v,i) for v,m in enumerate(sizes) for i in range(m)]
    rng.shuffle(order)
    local = [[x for x in order if x[0] == v] for v in range(k)]
    bits = [[1 << i for i in range(k-1) if a >> i & 1] for a in adj]
    tab = []
    for v,m in enumerate(sizes):
        dim = rng.randint(2,m+5)
        def col():
            return rng.randrange(1 << dim)
        slot = {b:[col() for _ in range(rng.randint(1,6))] for b in bits[v]}
        rebate = {b:rng.randint(0,len(slot[b])+1) for b in bits[v]}
        cols = [col() for _ in range(m)]
        table = {}
        for s in states:
            z = s & adj[v]
            if z in table:
                continue
            basis = {}
            def insert(x):
                while x:
                    j = x.bit_length()
                    if j not in basis:
                        basis[j] = x
                        return
                    x ^= basis[j]
            for b in bits[v]:
                if b & z:
                    for x in slot[b]:
                        insert(x)
            offset = sum(rebate[b] for b in bits[v] if b & z)
            seq = [len(basis)-offset]
            for x in cols:
                insert(x)
                seq.append(len(basis)-offset)
            table[z] = seq
        tab.append(table)

    def solve(p, extra):
        vals = [sum(tab[v][s & adj[v]][p[v]] for v in range(k)) + extra[s]
                for s in states]
        opt = min(vals)
        greatest = 0
        for s,c in enumerate(vals):
            if c == opt:
                greatest |= s
        assert vals[greatest] == opt
        return opt,greatest

    zero = [0]*len(states)
    bias = [-sum(t*(s & a).bit_count() for t,a in zip(ts,adj)) for s in states]
    actual, delayed = [0]*k, [0]*k
    init,_ = solve(actual, zero)
    start,_ = solve(delayed,bias)
    truth,marks = set(),set()
    paid = probes = mixed = 0
    for x in order:
        v = x[0]
        old,state = solve(actual,zero)
        actual[v] += 1
        now,_ = solve(actual,zero)
        if now > old:
            truth.add(x)
        i,j = delayed[v],actual[v]
        if ts[v] and j-i < ts[v] and j < sizes[v]:
            continue
        before,s = solve(delayed,bias)
        assert state & ~s == 0
        if not ts[v]:
            delayed[v] = j
            after,_ = solve(delayed,bias)
            if after > before:
                marks.add(x)
            continue
        z = 0
        for bit in bits[v]:
            probes += 1
            before,s = solve(delayed,bias)
            assert state & ~s == 0
            bias = [c+int(not (u & bit)) for u,c in enumerate(bias)]
            after,_ = solve(delayed,bias)
            assert after-before == int(not (s & bit))
            if after == before:
                z |= bit
            paid += after-before
        before,s = solve(delayed,bias)
        assert state & adj[v] & ~z == z & ~s == 0
        mixed += z != s & adj[v]
        delayed[v] = j
        after,_ = solve(delayed,bias)
        seq = tab[v][z]
        assert after-before <= seq[j]-seq[i]
        marks.update(local[v][u] for u in range(i,j) if seq[u+1] > seq[u])
    end,_ = solve(delayed,bias)
    assert marks <= truth
    assert len(marks) >= end-start-paid
    assert end-start >= len(truth)-sum(t*a.bit_count() for t,a in zip(ts,adj))
    assert len(truth) == now-init and paid <= probes
    return len(marks),mixed


if __name__ == '__main__':
    rng = Random(9982)
    data = [trial(rng) for _ in range(2000)]
    print(len(data), 'trees,', sum(x for x,y in data), 'safe marks,',
          sum(y for x,y in data), 'probe vectors different from post-probe state')
