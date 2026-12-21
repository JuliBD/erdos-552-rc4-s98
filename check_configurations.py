"""Check cyclic (108_10) configurations for polarities without absolute points."""
from math import gcd

N = 108
units = [i for i in range(N) if gcd(N,i) == 1]
mask = (1 << N) - 1


def rotate(bits, n):
    return ((bits << n) & mask) | (bits >> (N-n))


def rulers(marks=(0,1), used=1 | (1 << 1) | (1 << 107)):
    # Any solution has 90 different nonzero differences, so some difference
    # is a unit. Translate and rescale to contain 0 and 1.
    if len(marks) == 10:
        yield marks
        return
    candidates = mask ^ ((1 << (marks[-1]+1))-1)
    for m in marks:
        candidates &= ~rotate(used,m)
    while candidates.bit_count() >= 10-len(marks):
        bit = candidates & -candidates
        candidates -= bit
        x = bit.bit_length()-1
        new = used
        for m in marks:
            a = x-m
            new |= (1 << a) | (1 << (N-a))
        # Also exclude opposite marks and collisions among new differences.
        if new.bit_count() == used.bit_count()+2*len(marks):
            yield from rulers(marks+(x,),new)


def colors(marks):
    # Point x meets line j when x+j is a mark. Swapping the two
    # parts is therefore a duality. Individualize point 0.
    adj = [[N-part + (m-x)%N for m in marks]
           for part in (0,N) for x in range(N)]
    c = [0]+[1]*(N-1)+[2]*N
    while True:
        ids = {}
        d = [ids.setdefault((c[i],tuple(sorted(c[v] for v in row))),len(ids))
             for i,row in enumerate(adj)]
        if len(set(c)) == len(ids):
            return len(ids)
        c = d


# Buratti and Stinson, Table 1, v=108. See LITERATURE.md.
published = (0, 2, 8, 27, 32, 36, 39, 49, 50, 65)


def check(full):
    diffs = {(x-y) % N for x in published for y in published if x != y}
    if len(diffs) != 90 or colors(published) != 216:
        raise ValueError("Check published ruler and automorphism argument")
    # Each part-preserving automorphism is a translation, since fixing 0
    # leaves 216 singleton colors. All dualities are part swap followed by
    # translation. For each, count incidences x with its image x+t.
    absolute = [sum((2*x+t) % N in published for x in range(N)) for t in range(N)]
    if min(absolute) == 0:
        raise ValueError("Found an absolute-point-free polarity")
    print("216 singleton colors, absolute point counts:", sorted(set(absolute)))
    if full:
        found = set(rulers())
        orbit = {tuple(sorted((u*(x-b)) % N for x in published))
                 for b in published for u in units if (b+pow(u,-1,N))%N in published}
        if found != orbit or len(found) != 32:
            raise ValueError("Enumeration disagrees with normalized published orbit")
        print(len(found), "normalized rulers, one affine class")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="enumerate all normalized rulers")
    check(parser.parse_args().all)
