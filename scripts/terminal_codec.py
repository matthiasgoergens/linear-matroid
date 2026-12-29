"""Alternative code exercised by check_future_trees.py.

All labels are singleton bits. Local endpoint lists use IDs within the
child. Only pairs joining terminal pieces need global depth fields.
"""
from collections import Counter


def roundtrip(tree, edges, cutoff, bits, forest, reconstruct, stats):
    global_tags = {x: [] for x in bits(tree[0])}
    stream = []

    def encode(node, depth):
        u, triggers, blocks, kids = node
        slot = len(stream)
        stream.append(None)
        if not kids:
            return forest(u, edges)[1]
        stream[slot] = triggers
        result = []
        for child in kids:
            v, ct, cb, ck = child
            where = len(stream)
            sub = encode(child, depth + 1)
            parts, whole = forest(v, sub + list(edges))
            assert parts == (v,) and whole[:len(sub)] == sub
            extra = whole[len(sub):]
            assert len(extra) == len(cb)-1
            free = max(0, len(ct)-1)
            local = [x for edge in extra[:free] for x in edge]
            # Reserve one terminal allowance if the child has no triggers.
            assert len(extra[free:]) <= len(cb)-len(ct)
            for x, y in extra[free:]:
                global_tags[x].append(depth + 1)
                global_tags[y].append(depth + 1)
                stats['tagged_edges'] += 1
            result.extend(whole)
            for b in triggers:
                if any(x & v and y == b for x, y in edges):
                    # Only an incidence inside the child's closed block.
                    if not any(a & b and a & v for a in blocks):
                        continue
                    x = next(x for x, y in edges if x & v and y == b)
                    result.append((x, b))
                    local.append(x)
                    break
            stream[where] = (stream[where], tuple(local))
        assert forest(u, result) == (blocks, result)
        return result

    root = tree[0]
    top = Counter(x for e in encode(tree, 0) for x in e)
    header = tuple(stream)
    tags = tuple(tuple(sorted(global_tags[x])) for x in bits(root))
    degree = tuple(top[x] for x in bits(root))
    data = (header, tags, degree)

    def read(payload):
        headers, dates, counts = payload
        it = iter(headers)
        date = dict(zip(bits(root), dates))

        def decode(u, depth, parent):
            h = next(it)
            if depth:
                h, local = h
                remove = Counter(local)
                ds = {x: parent[x]-remove[x]-date[x].count(depth) for x in bits(u)}
            else:
                ds = parent
            if u.bit_count() <= cutoff:
                return (u, (), (u,), ())
            graph = tuple((x,y) for x,y in edges if x & u and y & u)
            blocks, _ = reconstruct(u, graph, tuple(ds[x] for x in bits(u)))
            children = sorted(v for a in blocks for v in forest(a & ~sum(h),graph)[0])
            return u, h, blocks, tuple(decode(v, depth+1, ds) for v in children)

        result = decode(root, 0, dict(zip(bits(root), counts)))
        assert list(it) == []
        return result

    assert read(data) == tree
