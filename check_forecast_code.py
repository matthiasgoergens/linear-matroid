"""All orders on three six-label examples and the eight-label Vámos matroid."""
from forecast_code import compile_tree
from check_batch_repair import vamos
from check_circuit_birth import binary


def check(n, rank, compact):
    run, lengths = compile_tree(n, rank, compact)
    peak = 0
    for order, length in lengths.items():
        count = 0
        pos = {x:i for i,x in enumerate(order)}

        def less(x, y):
            nonlocal count
            count += 1
            return pos[x] < pos[y]

        assert run(less) == order
        assert count <= 2*(n+length)
        peak = max(peak, count)
    print(len(lengths), 'orders, maximum comparisons', peak)


if __name__ == '__main__':
    for compact in (False, True):
        check(6, lambda s: min(3, len(s)), compact)
        check(6, binary([1, 1, 2, 2, 4, 4]), compact)
        check(6, binary([1, 2, 4, 3, 5, 6]), compact)
        check(8, vamos, compact)
