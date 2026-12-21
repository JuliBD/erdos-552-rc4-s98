"""
r-Partite Cyclic Lift SAT Search (generalizing the 4-partite Z_12 graph found on N=48, d=7!).
All intra-orbit edges are forced to 0 (r independent sets of size m), dramatically shrinking
the SAT encoding and letting CaDiCaL explore N=60 (d=8), N=80 (d=9), N=76 (d=9), N=75 (d=9),
N=62 (d=8), N=49 (d=7), etc.
"""
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from er_polarity import is_c4_free

def solve_rpartite_cyclic_sat(r, m, d, conf_budget=300000):
    N = r * m
    # Only inter-orbit variables: (i, j, s) for 0 <= i < j < r, 0 <= s < m
    var_id = {}
    top = 0
    for i in range(r):
        for j in range(i + 1, r):
            for s in range(m):
                top += 1
                var_id[(i, j, s)] = top

    def get_var(u, v):
        iu, tu = divmod(u, m)
        iv, tv = divmod(v, m)
        if iu == iv:
            return 0
        if iu > iv:
            iu, iv = iv, iu
            tu, tv = tv, tu
        return var_id[(iu, iv, (tv - tu) % m)]

    clauses = []
    # Symmetry breaking: shift orbits j = 1..r-1 so (0, j, 0) is True
    for j in range(1, r):
        clauses.append([var_id[(0, j, 0)]])

    # Representative pairs modulo Z_m
    rep_pairs = []
    for i in range(r):
        for s in range(1, m // 2 + 1):
            rep_pairs.append((i * m, i * m + s))
    for i in range(r):
        for j in range(i + 1, r):
            for s in range(m):
                rep_pairs.append((i * m, j * m + s))

    aux_id = {}
    def get_aux(e1, e2):
        nonlocal top
        key = (e1, e2) if e1 < e2 else (e2, e1)
        if key not in aux_id:
            top += 1
            aux_id[key] = top
            clauses.append([-e1, -e2, top])
        return aux_id[key]

    for u, v in rep_pairs:
        cnt_direct = {}
        cn_lits = []
        for w in range(N):
            e1, e2 = get_var(u, w), get_var(v, w)
            if e1 == 0 or e2 == 0:
                continue
            if e1 == e2:
                cnt_direct[e1] = cnt_direct.get(e1, 0) + 1
                if cnt_direct[e1] == 1:
                    cn_lits.append(e1)
                elif cnt_direct[e1] == 2:
                    clauses.append([-e1])
            else:
                cn_lits.append(get_aux(e1, e2))
        if len(cn_lits) > 1:
            seen = {}
            uniq = []
            for lit in cn_lits:
                seen[lit] = seen.get(lit, 0) + 1
                if seen[lit] == 1:
                    uniq.append(lit)
                elif seen[lit] == 2:
                    clauses.append([-lit])
            if len(uniq) > 1:
                cnf = CardEnc.atmost(lits=uniq, bound=1, top_id=top, encoding=EncType.seqcounter)
                top = max(top, cnf.nv)
                clauses.extend(cnf.clauses)

    # Degree constraints for each orbit i = 0..r-1
    for i in range(r):
        deg_lits = []
        for j in range(r):
            if j == i: continue
            for s in range(m):
                a, b = (i, j) if i < j else (j, i)
                deg_lits.append(var_id[(a, b, s)])
        cnf = CardEnc.atleast(lits=deg_lits, bound=d, top_id=top, encoding=EncType.seqcounter)
        top = max(top, cnf.nv)
        clauses.extend(cnf.clauses)

    with Solver(name="cd195", bootstrap_with=clauses) as s:
        s.conf_budget(conf_budget)
        res = s.solve_limited()
        if res is True:
            model = set(s.get_model())
            adj = [set() for _ in range(N)]
            for u in range(N):
                for v in range(u + 1, N):
                    vid = get_var(u, v)
                    if vid and vid in model:
                        adj[u].add(v)
                        adj[v].add(u)
            assert is_c4_free(adj)
            assert min(len(adj[u]) for u in range(N)) >= d
            return ("SAT", adj)
        elif res is False:
            return ("UNSAT", None)
        else:
            return ("TIMEOUT", None)

def main():
    jobs = [
        # (r, m, d) -> N = r*m, n = N - d
        (4, 12, 7),  # sanity check: N=48, d=7
        (4, 15, 8),  # N=60, d=8 -> n=52, R(C4, S_52) = 61!
        (5, 12, 8),  # N=60, d=8 -> n=52, R(C4, S_52) = 61!
        (6, 10, 8),  # N=60, d=8 -> n=52, R(C4, S_52) = 61!
        (4, 19, 9),  # N=76, d=9 -> n=67, R(C4, S_67) = 77!
        (4, 20, 9),  # N=80, d=9 -> n=71, R(C4, S_71) = 81!
        (5, 16, 9),  # N=80, d=9 -> n=71, R(C4, S_71) = 81!
        (3, 27, 9),  # N=81, d=9 -> n=72, R(C4, S_72) = 82!
        (6, 13, 9),  # N=78, d=9 -> n=69, R(C4, S_69) = 79!
        (7, 7, 7),   # N=49, d=7 -> n=42, R(C4, S_42) = 50!
    ]
    for r, m, d in jobs:
        N = r * m
        t0 = time.time()
        status, adj = solve_rpartite_cyclic_sat(r, m, d, conf_budget=250000)
        dt = time.time() - t0
        if status == "SAT":
            md = min(len(s) for s in adj)
            edges = sum(len(s) for s in adj) // 2
            print(f"*** FOUND!! *** r={r}, m={m} -> N={N}, d={md}, edges={edges} ({dt:.2f}s) => R(C4, S_{N-md}) >= {N+1}!")
            with open(rf"d:\Documents\GitHub\Math\Erdos Problems\552\rpart_N{N}_d{md}_r{r}_m{m}.txt", "w") as fp:
                for u, nb in enumerate(adj):
                    fp.write(f"{u}: {sorted(nb)}\n")
        else:
            print(f"r={r}, m={m:2d} (N={N:2d}, d={d}, n={N-d:2d}): {status} ({dt:.2f}s)")

if __name__ == "__main__":
    main()
