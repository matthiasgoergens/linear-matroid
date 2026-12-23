// Enumerate full-rank binary matrices modulo column permutations and
// row-weight ordering. Verify simultaneous prefix/suffix nonsingularity.
// c++ -O3 -std=c++17 exhaust.cpp -o /tmp/gabow && /tmp/gabow 7
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using U = unsigned;
using Count = std::uint64_t;
constexpr U limit = 7;
using Matrix = std::array<U,limit>;
U n, full;
Matrix rows{}, inverseRows{}, witnessCols{}, witnessRows{};
Count visited, represented, backtracks;
U fact[] = {1,1,2,6,24,120,720,5040};
U weight(U a) { return __builtin_popcount(a); }
U first(U a) { return __builtin_ctz(a); }

// At a node the two arrays are the Schur complements of M and M^{-T}
// at the already used rows and columns. A common nonzero pivot extends
// both nonsingular prefixes. Jacobi identifies the second with a suffix.
bool path(const Matrix &a, const Matrix &b, U left, U avail, U depth) {
    for (U rr = left; rr; rr &= rr-1) {
        U i = first(rr);
        for (U cc = a[i] & b[i] & avail; cc; cc &= cc-1) {
            U j = first(cc), bit = 1u << j;
            witnessRows[depth] = i;
            witnessCols[depth] = j;
            U rest = left ^ (1u << i);
            if (!rest) return true;
            Matrix x{}, y{};
            for (U s = rest; s; s &= s-1) {
                U k = first(s);
                x[k] = a[k] ^ ((a[k] & bit) ? a[i] : 0);
                y[k] = b[k] ^ ((b[k] & bit) ? b[i] : 0);
            }
            if (path(x,y,rest,avail^bit,depth+1)) return true;
            ++backtracks;
        }
    }
    return false;
}

// Independent check of a successful path on the original matrix only.
bool independent(U rowSet, U colSet) {
    U piv[limit]{};
    while (rowSet) {
        U x = rows[first(rowSet)] & colSet;
        rowSet &= rowSet-1;
        while (x && piv[first(x)]) x ^= piv[first(x)];
        if (!x) return false;
        piv[first(x)] = x;
    }
    return true;
}
void fail(const char *what) {
    std::cerr << what << " rank " << n << " rows (decimal masks):";
    for (U i=0;i<n;i++) std::cerr << ' ' << rows[i];
    std::cerr << '\n';
    std::exit(1);
}
void check(Count mult) {
    // inverseRows[i] is the unique vector whose dot products with rows
    // are the i-th unit vector. Build by extending a dual basis.
    ++visited;
    represented += mult;
    if (!path(rows,inverseRows,full,full,0)) fail("no path");
    U r=0,c=0;
    for (U i=0;i<n;i++) {
        r |= 1u << witnessRows[i];
        c |= 1u << witnessCols[i];
        if (weight(r)!=i+1 || weight(c)!=i+1 ||
            !independent(r,c) || !independent(full^r,full^c))
            fail("invalid witness");
    }
}

// Enumerate rows of nondecreasing weight. For equally weighted rows
// retain *all* orders. Within each block of columns identical so far,
// require a run of ones followed by zeros in the new row.
// dual[0..d) is dual to the prefix, dual[d..n) spans its annihilator.
void enumerate(U d, U tied, U minWeight, U duplicates, const Matrix &dual) {
    if (d >= n || n > limit) std::abort();
    for (U x=1; x<=full; ++x) {
        if (((x>>1) & ~x & tied) || weight(x)<minWeight) continue;
        U dot=0;
        for (U i=0;i<n;i++) dot |= (__builtin_parity(x & dual[i]) << i);
        U freeBits = dot >> d;
        if (!freeBits) continue;
        Matrix next = dual;
        std::swap(next[d],next[d+first(freeBits)]);
        for (U i=0;i<n;i++)
            if (i!=d && __builtin_parity(x & next[i])) next[i] ^= next[d];
        rows[d]=x;
        U w=weight(x), run=1;
        for (U i=d;i && weight(rows[i-1])==w;--i) ++run;
        if (d+1==n) {
            inverseRows=next;
            check(Count(fact[n])*fact[n]/(duplicates*run));
        } else {
            enumerate(d+1,tied & ~(x^(x>>1)),w,duplicates*run,next);
        }
    }
}
int main(int argc,char **argv) {
    if (argc!=2 || (n=std::atoi(argv[1]))<1 || n>limit) return 2;
    full=(1u<<n)-1;
    Matrix start{};
    Count expected=1;
    for (U i=0;i<n;i++) {
        start[i]=1u<<i;
        expected*=(1u<<n)-(1u<<i);
    }
    enumerate(0,full>>1,1,1,start);
    std::cout << "rank " << n << ", checked " << visited << ", represented "
              << represented << ", GL order " << expected
              << ", backtracks " << backtracks << std::endl;
    return represented==expected ? 0 : 1;
}
