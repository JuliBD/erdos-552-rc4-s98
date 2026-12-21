"""
Erdos Problem #552: R(C_4, S_n) = R(C_4, K_{1,n})
Remember:
  R(C_4, S_n) > N  <==>  exists C_4-free graph G on N vertices with min_deg(G) >= N - n.
Equivalently, for a given N, define:
  d_max(N) = max { delta(G) : G is C_4-free on N vertices }.
Then for any n:
  R(C_4, S_n) = min { N : d_max(N) < N - n }  (or wait: if d_max(N) >= N - n then R > N;
  since d_max(N) grows like sqrt(N), N - d_max(N) is roughly increasing, so
  R(C_4, S_n) > N iff d_max(N) >= N - n, i.e., N - d_max(N) <= n!).
WAIT A SECOND! Look how clean that inversion is:
  Given ANY C_4-free graph G on N vertices with min degree delta(G) = d:
  It IMMEDIATELY proves R(C_4, S_n) >= N + 1 for ALL n >= N - d!!
  In particular, at n = N - d, it proves R(C_4, S_{N-d}) >= N + 1 = n + d + 1!

This script:
1. Constructs exact Erdos-Renyi polarity graphs ER(q) for prime powers q (prime q first, plus q=4,8,9).
2. Verifies C_4-freeness and exact vertex/degree counts.
3. Computes the exact (N, delta) frontier achievable by:
   (a) Full ER(q) and single-vertex / line deletions from ER(q),
   (b) Greedy highest-min-degree induced subgraphs of ER(q) (iteratively deleting min-degree vertices / lines),
   (c) Standard upper bound (Parsons: R(C_4, S_n) <= n + floor(sqrt(n-1)) + 2, and exact Reiman bound!).
"""
import math

def build_er_prime(p):
    """
    Construct Erdos-Renyi polarity graph ER(p) over GF(p) for prime p.
    Vertices: projective points [x:y:z] in PG(2, p) (p^2 + p + 1 vertices).
    Edge between u and v (u != v) iff u . v = 0 (mod p).
    """
    pts = []
    # Normalize: first nonzero coordinate is 1
    for z in range(p):
        for y in range(p):
            pts.append((1, y, z))
    for z in range(p):
        pts.append((0, 1, z))
    pts.append((0, 0, 1))
    V = len(pts)
    assert V == p * p + p + 1
    adj = [set() for _ in range(V)]
    for i in range(V):
        x1, y1, z1 = pts[i]
        for j in range(i + 1, V):
            x2, y2, z2 = pts[j]
            if (x1 * x2 + y1 * y2 + z1 * z2) % p == 0:
                adj[i].add(j)
                adj[j].add(i)
    return pts, adj

def gf_tables(q):
    """Build addition and multiplication tables for GF(q) for prime powers q in {4, 8, 9}."""
    if q == 4:
        # GF(2)[x] / (x^2 + x + 1)
        add = [[a ^ b for b in range(4)] for a in range(4)]
        def mul4(a, b):
            res = 0
            for i in range(2):
                if (b >> i) & 1:
                    res ^= (a << i)
            if res & 4:
                res ^= 0b111
            return res
        mul = [[mul4(a, b) for b in range(4)] for a in range(4)]
        return add, mul
    elif q == 8:
        # GF(2)[x] / (x^3 + x + 1)
        add = [[a ^ b for b in range(8)] for a in range(8)]
        def mul8(a, b):
            res = 0
            for i in range(3):
                if (b >> i) & 1:
                    res ^= (a << i)
            for bit in (4, 3):
                if res & (1 << bit):
                    res ^= (0b1011 << (bit - 3))
            return res
        mul = [[mul8(a, b) for b in range(8)] for a in range(8)]
        return add, mul
    elif q == 9:
        # GF(3)[x] / (x^2 + 1), elements a + b*i encoded as 3*a + b
        add = [[0]*9 for _ in range(9)]
        mul = [[0]*9 for _ in range(9)]
        for x in range(9):
            a1, b1 = divmod(x, 3)
            for y in range(9):
                a2, b2 = divmod(y, 3)
                add[x][y] = 3 * ((a1 + a2) % 3) + ((b1 + b2) % 3)
                # (a1 + b1 i)(a2 + b2 i) = (a1 a2 - b1 b2) + (a1 b2 + b1 a2) i
                ra = (a1 * a2 - b1 * b2) % 3
                rb = (a1 * b2 + b1 * a2) % 3
                mul[x][y] = 3 * ra + rb
        return add, mul
    else:
        raise ValueError(q)

def build_er_prime_power(q):
    """Build ER(q) for prime power q (prime or 4, 8, 9)."""
    if q in (4, 8, 9):
        add, mul = gf_tables(q)
        pts = []
        for z in range(q):
            for y in range(q):
                pts.append((1, y, z))
        for z in range(q):
            pts.append((0, 1, z))
        pts.append((0, 0, 1))
        V = len(pts)
        adj = [set() for _ in range(V)]
        for i in range(V):
            x1, y1, z1 = pts[i]
            for j in range(i + 1, V):
                x2, y2, z2 = pts[j]
                s = add[add[mul[x1][x2]][mul[y1][y2]]][mul[z1][z2]]
                if s == 0:
                    adj[i].add(j)
                    adj[j].add(i)
        return pts, adj
    else:
        return build_er_prime(q)

def is_c4_free(adj):
    V = len(adj)
    for u in range(V):
        nu = adj[u]
        for v in range(u + 1, V):
            if len(nu & adj[v]) >= 2:
                return False
    return True

def induced_min_deg(adj, keep):
    keep_set = set(keep)
    return min(len(adj[v] & keep_set) for v in keep)

def best_er_deletions(q):
    """
    Explore structured deletions from ER(q):
    1. Delete k = 0, 1, 2, ... lines (polar lines of vertices, i.e., closed or open neighborhoods!)
    2. Delete partial lines (a line minus some points) to hit EVERY intermediate N!
    Returns dict: N -> best min_deg achieved from ER(q).
    """
    pts, adj = build_er_prime_power(q)
    V = len(pts)
    assert is_c4_free(adj)
    best = {}

    # Identify absolute points (self-orthogonal: deg == q) vs non-absolute (deg == q+1)
    abs_pts = [v for v in range(V) if len(adj[v]) == q]
    non_abs = [v for v in range(V) if len(adj[v]) == q + 1]
    # Polar lines: for each v, line(v) = adj[v] cup ({v} if v in abs_pts else empty)
    lines = []
    for v in range(V):
        L = set(adj[v])
        if v in abs_pts:
            L.add(v)
        lines.append(L)

    # 1. Full graph
    best[V] = q

    # 2. Delete 1 absolute point -> V-1 vertices, still min_deg q? Wait: neighbors of an abs pt have deg q+1!
    # Check: if v is an absolute point, ALL its neighbors are non-absolute (have deg q+1)!
    # So deleting 1 absolute point drops their degrees from q+1 to q -> min_deg stays q on V-1 = q^2+q vertices!
    for v in abs_pts[:1]:
        keep = [u for u in range(V) if u != v]
        d = induced_min_deg(adj, keep)
        best[len(keep)] = max(best.get(len(keep), 0), d)

    # 3. Delete k lines (choosing lines of absolute points first, or greedy lines) + partial next line
    # Try deleting 0..3 lines + prefixes of the next line
    chosen_lines = []
    # Pick lines of non-absolute points or absolute points
    for mode in ("abs", "nonabs"):
        pool = abs_pts if mode == "abs" else non_abs
        deleted = set()
        for step in range(min(4, len(pool))):
            L = lines[pool[step]]
            # Delete vertices of L one by one to hit all intermediate N
            rem_in_L = [u for u in L if u not in deleted]
            for u in rem_in_L:
                deleted.add(u)
                N_cur = V - len(deleted)
                if N_cur >= 4:
                    keep = [x for x in range(V) if x not in deleted]
                    d = induced_min_deg(adj, keep)
                    if d > best.get(N_cur, 0):
                        best[N_cur] = d
    return best

def parsons_upper_bound(n):
    # Parsons (1975): R(C4, S_n) <= n + floor(sqrt(n - 1)) + 2
    # Wait: Reiman/exact parity check: can a C4-free graph on N=n+d have delta>=d?
    # Necessary condition: N * d * (d - 1) <= N * (N - 1) => d*(d-1) <= n + d - 1 => (d-1)^2 <= n
    # Also if d is odd and N is odd, sum of degrees is odd -> at least one vertex has deg >= d+1!
    # Checking exact Parsons:
    return n + math.isqrt(n - 1) + 2

def main():
    global_best = {}  # N -> (best_d, source_q)
    for q in [2, 3, 4, 5, 7, 8, 9]:
        b = best_er_deletions(q)
        for N, d in b.items():
            if N not in global_best or d > global_best[N][0]:
                global_best[N] = (d, q)

    # Convert to lower bounds on R(C_4, S_n):
    # A C_4-free graph on N vertices with min_deg d proves R(C_4, S_n) >= N + 1 for all n >= N - d.
    lb = {}  # n -> (best_lb, N, d, q)
    for n in range(2, 66):
        best_lb = n + 1
        info = None
        for N, (d, q) in global_best.items():
            if N - d <= n:
                if N + 1 > best_lb:
                    best_lb = N + 1
                    info = (N, d, q)
        lb[n] = (best_lb, info)

    print("  n | sqrt(n) | ER(q) LB | Parsons UB | Gap (UB-LB) | ER source (N, d, q)")
    print("----+---------+----------+------------+-------------+--------------------")
    for n in range(20, 66):
        b_lb, info = lb[n]
        ub = parsons_upper_bound(n)
        gap = ub - b_lb
        sq = math.sqrt(n)
        src = f"N={info[0]}, d={info[1]}, ER({info[2]})" if info else "-"
        flag = "  <-- GAP >= 2!" if gap >= 2 else ""
        print(f" {n:2d} |  {sq:5.2f}  |    {b_lb:2d}    |     {ub:2d}     |      {gap:2d}     | {src}{flag}")

if __name__ == "__main__":
    main()
