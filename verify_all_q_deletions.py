"""Test one polarity-graph deletion per listed q.

For even q remove the absolute points and nucleus. For odd q remove
the pole and interior points of the chosen line, plus its two absolute
points in the secant case. Compare the resulting bound at n = N-d
with Parsons. This calculation tests no intermediate orders.
"""
from er_polarity import build_er_prime_power, is_c4_free, induced_min_deg, parsons_upper_bound

for q in [3, 4, 5, 7, 8, 9, 11, 13]:
    pts, adj = build_er_prime_power(q)
    V = len(pts)
    abs_pts = {v for v in range(V) if len(adj[v]) == q}
    non_abs = {v for v in range(V) if len(adj[v]) == q + 1}

    if q % 2 == 0:
        # Nucleus is the unique non_abs point adjacent to all abs_pts
        nuc = [v for v in non_abs if adj[v] == abs_pts][0]
        D = abs_pts | {nuc}
        keep = [v for v in range(V) if v not in D]
        d = induced_min_deg(adj, keep)
        n = len(keep) - d
        print(f"EVEN q={q:2d}: |D|={len(D):2d}, N={len(keep):3d}, delta={d:2d} -> n={n:3d}, R >= {len(keep)+1:3d} (Parsons UB={parsons_upper_bound(n):3d}, exact={len(keep)+1 == parsons_upper_bound(n)})")
    elif q % 4 == 3:
        interior = {v for v in non_abs if len(adj[v] & abs_pts) == 0}
        P = next(iter(interior))
        L = adj[P]
        I_L = L & interior
        D = {P} | I_L
        keep = [v for v in range(V) if v not in D]
        d = induced_min_deg(adj, keep)
        n = len(keep) - d
        print(f"3%4  q={q:2d}: |D|={len(D):2d}, N={len(keep):3d}, delta={d:2d} -> n={n:3d}, R >= {len(keep)+1:3d} (Parsons UB={parsons_upper_bound(n):3d}, exact={len(keep)+1 == parsons_upper_bound(n)})")
    else:  # q % 4 == 1
        interior = {v for v in non_abs if len(adj[v] & abs_pts) == 0}
        exterior = non_abs - interior
        P = next(iter(exterior))
        L = adj[P]
        A_L = L & abs_pts
        I_L = L & interior
        assert len(A_L) == 2
        D = {P} | A_L | I_L
        keep = [v for v in range(V) if v not in D]
        d = induced_min_deg(adj, keep)
        n = len(keep) - d
        print(f"1%4  q={q:2d}: |D|={len(D):2d}, N={len(keep):3d}, delta={d:2d} -> n={n:3d}, R >= {len(keep)+1:3d} (Parsons UB={parsons_upper_bound(n):3d}, exact={len(keep)+1 == parsons_upper_bound(n)})")
