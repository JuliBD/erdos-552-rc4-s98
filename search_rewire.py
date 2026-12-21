"""
Try to beat our ER(7) interior-deletion bound (N=52, d=7) by finding a C_4-free graph on
N = 51 (or 50, 49) vertices with min_deg >= 7!
Starts from ER(7) minus 6 vertices (N=51) and runs fast C_4-free edge-swap / simulated annealing
minimizing deficit = sum_{v} max(0, target_d - deg(v)).
"""
import random
import time
from er_polarity import build_er_prime_power, is_c4_free

def build_er7_minus_5():
    pts, adj = build_er_prime_power(7)
    V = len(pts)
    abs_pts = {v for v in range(V) if len(adj[v]) == 7}
    non_abs = {v for v in range(V) if len(adj[v]) == 8}
    interior = {v for v in non_abs if len(adj[v] & abs_pts) == 0}
    P = next(iter(interior))
    D = {P} | (adj[P] & interior)
    keep = sorted(set(range(V)) - D)
    idx_map = {v: i for i, v in enumerate(keep)}
    N = len(keep)
    new_adj = [set() for _ in range(N)]
    for v in keep:
        for u in adj[v]:
            if u in idx_map:
                new_adj[idx_map[v]].add(idx_map[u])
    return new_adj

def delete_vertices(adj, del_set):
    keep = [v for v in range(len(adj)) if v not in del_set]
    idx_map = {v: i for i, v in enumerate(keep)}
    new_adj = [set() for _ in range(len(keep))]
    for v in keep:
        for u in adj[v]:
            if u in idx_map:
                new_adj[idx_map[v]].add(idx_map[u])
    return new_adj

def search_c4_free_min_deg(N, target_d, init_adj=None, restarts=30, steps=15000):
    """
    Search for a C_4-free graph on N vertices with min_deg >= target_d.
    Maintains a strictly C_4-free graph (using common-neighbor counts `cn[u][v] <= 1`)
    and uses edge additions + destructive/constructive swaps to drive deficit -> 0.
    """
    rng = random.Random(2026 + N * 17 + target_d)
    best_overall = 10**9

    for r in range(restarts):
        if init_adj is not None and r < restarts // 2:
            adj = [set(s) for s in init_adj]
        else:
            adj = [set() for _ in range(N)]

        # Track common neighbors cn[u][v] for u != v
        cn = [[0] * N for _ in range(N)]
        for w in range(N):
            nw = list(adj[w])
            for i in range(len(nw)):
                u = nw[i]
                for j in range(i + 1, len(nw)):
                    v = nw[j]
                    cn[u][v] += 1
                    cn[v][u] += 1

        deg = [len(adj[u]) for u in range(N)]

        def can_add(u, v):
            if u == v or v in adj[u]:
                return False
            # Adding (u, v) creates a C_4 iff there is a vertex x != v in adj[u] with cn[x][v] >= 1 (Wait: x in adj[u] and y in adj[v] with x ~ y -> path u-x-y-v, which is C_4!)
            # Check: any x in adj[u] adjacent to any y in adj[v] (with x != v, y != u)?
            # Equivalently, cn[u][y] >= 1 for some y in adj[v] (no, u-x-y-v means y in adj[v] has a neighbor x in adj[u], i.e. cn[u][y] >= 1!)
            # Wait: check BOTH: if x in adj[u] and x in adj[v] (triangle u-x-v), that's OK!
            # A C_4 u-v-y-x-u exists iff there is y in adj[v] (y != u) and x in adj[u] (x != v) with x ~ y and x != y!
            # That's equivalent to: for some y in adj[v], adj[y] & (adj[u] - {y}) is non-empty!
            nu = adj[u]
            for y in adj[v]:
                # Does y have a neighbor in nu other than y itself?
                # Note y is not u (since u not in adj[v]), and if y in nu, then y not in adj[y] anyway!
                # So just check if adj[y] and nu are disjoint!
                if not adj[y].isdisjoint(nu):
                    return False
            return True

        def add_edge(u, v):
            for x in adj[u]:
                cn[x][v] += 1
                cn[v][x] += 1
            for y in adj[v]:
                cn[u][y] += 1
                cn[y][u] += 1
            adj[u].add(v)
            adj[v].add(u)
            deg[u] += 1
            deg[v] += 1

        def rem_edge(u, v):
            adj[u].remove(v)
            adj[v].remove(u)
            deg[u] -= 1
            deg[v] -= 1
            for x in adj[u]:
                cn[x][v] -= 1
                cn[v][x] -= 1
            for y in adj[v]:
                cn[u][y] -= 1
                cn[y][u] -= 1

        # First greedily add all possible edges prioritizing low-degree vertices
        def greedy_fill():
            order = list(range(N))
            order.sort(key=lambda u: deg[u])
            for u in order:
                if deg[u] >= target_d + 2:
                    continue
                cands = [v for v in range(N) if v != u and v not in adj[u]]
                cands.sort(key=lambda v: deg[v])
                for v in cands:
                    if can_add(u, v):
                        add_edge(u, v)

        greedy_fill()
        deficit = sum(max(0, target_d - deg[u]) for u in range(N))
        if deficit < best_overall:
            best_overall = deficit
        if deficit == 0:
            assert is_c4_free(adj)
            return adj

        # Tabu / ruin-and-recreate search: pick a deficient vertex u, pick a non-neighbor v,
        # force-add (u, v) by deleting all conflicting edges (x, y) with x in adj[u], y in adj[v],
        # then greedily refill!
        for step in range(steps):
            low = [u for u in range(N) if deg[u] < target_d]
            if not low:
                assert is_c4_free(adj)
                return adj
            u = rng.choice(low)
            # Pick a non-neighbor v with minimum number of blocking edges (preferring low deg v)
            best_v = None
            best_score = 10**9
            non_nb = [v for v in range(N) if v != u and v not in adj[u]]
            sample_v = rng.sample(non_nb, min(len(non_nb), 15))
            nu = adj[u]
            for v in sample_v:
                # Find blocking edges (x, y) with x in nu, y in adj[v]
                cost = 0
                for y in adj[v]:
                    for x in (adj[y] & nu):
                        # Cost higher if x or y has degree <= target_d
                        cost += (3 if deg[x] <= target_d else 1) + (3 if deg[y] <= target_d else 1)
                score = cost - (2 if deg[v] < target_d else 0)
                if score < best_score or (score == best_score and rng.random() < 0.3):
                    best_score = score
                    best_v = v

            # Remove blocking edges for (u, best_v) and add (u, best_v)
            v = best_v
            to_rem = []
            for y in list(adj[v]):
                for x in list(adj[y] & adj[u]):
                    to_rem.append((x, y))
            for x, y in to_rem:
                if y in adj[x]:
                    rem_edge(x, y)
            add_edge(u, v)

            # Greedily repair low-degree vertices
            low_after = [w for w in range(N) if deg[w] < target_d]
            rng.shuffle(low_after)
            for w in low_after:
                # Try adding an edge to w
                cands = [z for z in range(N) if z != w and z not in adj[w]]
                cands.sort(key=lambda z: deg[z])
                for z in cands:
                    if can_add(w, z):
                        add_edge(w, z)
                        if deg[w] >= target_d:
                            break

            deficit = sum(max(0, target_d - deg[w]) for w in range(N))
            if deficit < best_overall:
                best_overall = deficit
            if deficit == 0:
                assert is_c4_free(adj)
                return adj

    print(f"  N={N}, d={target_d}: best deficit = {best_overall}")
    return None

def main():
    base52 = build_er7_minus_5()
    assert is_c4_free(base52) and min(len(s) for s in base52) == 7
    print("Verified base52 (N=52, d=7) from ER(7) minus 5 vertices.")

    for N in [51, 50, 49]:
        t0 = time.time()
        # Delete (52 - N) highest-degree vertices from base52 as warm start
        degs = sorted(range(52), key=lambda u: -len(base52[u]))
        init = delete_vertices(base52, set(degs[:52 - N]))
        res = search_c4_free_min_deg(N, 7, init_adj=init, restarts=6, steps=1200)
        if res is not None:
            md = min(len(s) for s in res)
            print(f"SUCCESS!! Found C_4-free graph on N={N} vertices with min_deg={md} in {time.time()-t0:.2f}s! => R(C4, S_{N-md}) >= {N+1}!")
            # Save adjacency list
            with open(rf"d:\Documents\GitHub\Math\Erdos Problems\552\c4free_N{N}_d{md}.txt", "w") as f:
                for u, nb in enumerate(res):
                    f.write(f"{u}: {sorted(nb)}\n")
        else:
            print(f"No graph found for N={N}, d=7 ({time.time()-t0:.2f}s)")

if __name__ == "__main__":
    main()
