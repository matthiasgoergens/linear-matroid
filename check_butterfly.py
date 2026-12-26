"""Check switch routing and two independent greedy implementations."""
from collections import Counter
from itertools import combinations, product


def greedy(order, endpoints, graphic):
    owner, parent, answer = {}, {}, set()

    def root(x):
        while x in parent:
            x = parent[x]
        return x

    def augment(edge, seen):
        for job in endpoints[edge]:
            if job not in seen:
                seen.add(job)
                if job not in owner or augment(owner[job], seen):
                    owner[job] = edge
                    return True
        return False

    for edge in order:
        if graphic:
            x, y = map(root, endpoints[edge])
            if x != y:
                parent[x] = y
                answer.add(edge)
        elif augment(edge, set()):
            answer.add(edge)
    return answer


def check(h, t):
    w = 2**h
    links, switches, ports, spine = {}, {}, {}, {}
    previous = None
    for i in range(h+1):
        for x in range(w):
            a,b,c,d = [(i,x,j) for j in range(4)]
            links['in',i,x] = (a,b)
            links['out',i,x] = (b,c)
            ports['port',i,x] = (b,d)
            if previous is not None:
                spine['hub',i,x] = (previous,d)
            previous = d
            if i < h:
                for z in range(2):
                    switches['edge',i,x,z] = (c,(i+1,x^(z<<i),0))

    graphic = links | switches | ports | spine
    jobs = links | switches | {p: v[:1] for p,v in ports.items()}
    for table in (graphic,jobs):
        assert max(Counter(x for e in table.values() for x in e).values()) <= 3
    groups = (h+1)//(t+1)
    keys = [(i,x) for i in range(groups*(t+1)) if i%(t+1)<t
            for x in range(w) if not x & (1<<i)]
    counts = Counter()
    trials = 0
    for choices in product((0,1),repeat=len(keys)):
        bits = dict(zip(keys,choices))
        early = list(links)
        paths = []
        for start in range(0,groups*(t+1),t+1):
            for origin in range(w):
                x = origin
                for i in range(start,start+t):
                    z = bits[i,x & ~(1<<i)]
                    early.append(('edge',i,x,z))
                    x ^= z<<i
                paths.append((('port',start,origin),('port',start+t,x)))
        early += [p for p in ports if p[1]>=groups*(t+1)]
        # Groups use independent bits, so check all simultaneous
        # requests within each group and multiply across groups.
        for i in range(0,len(paths),w):
            for s in range(1,w+1):
                counts.update(combinations(paths[i:i+w],s))
        late = sorted(set(jobs)-set(early)-{x for pair in paths for x in pair})
        flips = product((0,1),repeat=len(paths)) if h<=2 else [[0]*len(paths),[1]*len(paths)]
        for f in flips:
            order = early+[x for pair,z in zip(paths,f) for x in (pair[z],pair[1-z])]+late
            answer = set(early) | {pair[z] for pair,z in zip(paths,f)}
            assert len(order) == len(set(order)) == len(jobs)
            assert greedy(order,jobs,False)==answer
            assert greedy(list(spine)+order,graphic,True)==answer|set(spine)
            trials += 1
    for subset,c in counts.items():
        assert c*c * 2**(t*len(subset)) <= 4**len(keys)
    print(h,t,trials,'paired greedy tests,',len(counts),'route probabilities')


if __name__ == '__main__':
    for args in [(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)]:
        check(*args)
