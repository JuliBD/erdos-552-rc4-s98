"""
Test hybrid deletions from ER(q):
  - Delete k full lines + 1 interior-set D (for odd q) or + absolute line (for even q)!
Since absolute points lose 0 neighbors from an interior-set D (all vertices of D are interior,
or for q = 1 mod 4, D = {P, a1, a2} cup I(L) has 0 edges to remaining absolute points!),
every remaining absolute point loses at most k neighbors (degree >= q - k),
while every remaining non-absolute point has initial degree q + 1 and loses at most k + 1 neighbors
(degree >= (q + 1) - (k + 1) = q - k)!!

Let's verify this for k = 0, 1, 2 across q = 3, 4, 5, 7, 8, 9, 11, 13!
"""
import math
from er_polarity import build_er_prime_power, induced_min_deg, parsons_upper_bound

def test_hybrid_deletions(q):
    pts, adj = build_er_prime_power(q)
    V = len(pts)
    abs_pts = {v for v in range(V) if len(adj[v]) == q}
    non_abs = {v for v in range(V) if len(adj[v]) == q + 1}

    results = []
    if q % 2 == 0:
        # D0 = abs_pts cup {nucleus} (size q+2, drops non-abs by 1, removes all abs!)
        nuc = [v for v in non_abs if adj[v] == abs_pts][0]
        D0 = abs_pts | {nuc}
        # Now remaining graph on V \ D0 has q^2 - 1 vertices, ALL of degree q!
        # Deleting k additional polar lines (of vertices in V \ D0? Wait: deleting L_1 = adj[v1] cup {v1}? No, just adj[v1]!)
        # Wait: if we delete D0 + adj[v1], every vertex in V \ (D0 cup adj[v1]) loses at most 1 from adj[v1],
        # except v1 itself which loses ALL q neighbors! So we must delete {v1} cup adj[v1] (wait: if we delete v1 + adj[v1],
        # does any neighbor of v1 have another neighbor in adj[v1]? No, C4-free? Wait: a triangle on v1 would cause 2 losses!).
        # Actually, in ER(q), adj[v] is a LINE L, so any u not in L cup {v} has |adj[u] cap L| <= 1!
        # And if we delete L (not v), v drops to 0. If we delete L cup {v}, any u in L is already deleted,
        # and any u not in L cup {v} is NOT adjacent to v, so u loses at most 1 (from L)!
        # THEREFORE deleting D0 cup L1 cup {v1} drops delta from q to q - 1!
        rem0 = [v for v in range(V) if v not in D0]
        results.append((0, len(rem0), induced_min_deg(adj, rem0)))
        # Pick v1 in rem0
        v1 = rem0[0]
        D1 = D0 | {v1} | adj[v1]
        rem1 = [v for v in range(V) if v not in D1]
        results.append((1, len(rem1), induced_min_deg(adj, rem1)))
        # Pick v2 in rem1
        v2 = rem1[0]
        D2 = D1 | {v2} | adj[v2]
        rem2 = [v for v in range(V) if v not in D2]
        results.append((2, len(rem2), induced_min_deg(adj, rem2)))
    else:
        interior = {v for v in non_abs if len(adj[v] & abs_pts) == 0}
        exterior = non_abs - interior
        if q % 4 == 3:
            P = next(iter(interior))
            D0 = {P} | (adj[P] & interior)
        else:
            P = next(iter(exterior))
            D0 = {P} | (adj[P] & abs_pts) | (adj[P] & interior)
        rem0 = [v for v in range(V) if v not in D0]
        results.append((0, len(rem0), induced_min_deg(adj, rem0)))
        # Now delete k=1, 2 full lines L_i (plus their poles v_i)!
        # Wait: to maximize vertices deleted while keeping delta = q - 1, pick v1 in rem0 (non-abs, or abs!)
        # If v1 is a non-abs point NOT in D0, L1 = adj[v1] (size q+1) + {v1} (size 1):
        # Wait: every remaining u != v1 not in L1 is NOT adjacent to v1, and has <= 1 neighbor in L1!
        # So deleting D0 cup {v1} cup adj[v1] drops EVERY remaining vertex by at most 1 (abs: q -> q-1; non-abs: q+1 -> q-1)!
        best_k1 = (V, 0)
        for v1 in rem0:
            D1 = D0 | {v1} | adj[v1]
            rem1 = [v for v in range(V) if v not in D1]
            d1 = induced_min_deg(adj, rem1)
            if d1 == q - 1 and len(rem1) < best_k1[0]:
                best_k1 = (len(rem1), d1)
        results.append((1, best_k1[0], best_k1[1]))

        # k = 2
        best_k2 = (V, 0)
        # pick best v1 then best v2
        for v1 in rem0[:5]:
            D1 = D0 | {v1} | adj[v1]
            rem1 = [v for v in range(V) if v not in D1]
            for v2 in rem1[:10]:
                D2 = D1 | {v2} | adj[v2]
                rem2 = [v for v in range(V) if v not in D2]
                d2 = induced_min_deg(adj, rem2)
                if d2 == q - 2 and len(rem2) < best_k2[0]:
                    best_k2 = (len(rem2), d2)
        results.append((2, best_k2[0], best_k2[1]))

    print(f"q={q:2d} (V={V:3d}):")
    for k, N, d in results:
        n = N - d
        ub = parsons_upper_bound(n)
        print(f"  k={k}: N={N:3d}, delta={d:2d} -> n={n:3d}, R(C4, S_{n}) >= {N+1:3d} (Parsons UB={ub:3d}, gap={ub-(N+1)})")

if __name__ == "__main__":
    for q in [4, 5, 7, 8, 9, 11, 13]:
        test_hybrid_deletions(q)
