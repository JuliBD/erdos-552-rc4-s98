"""
Targeted r-partite cyclic lift SAT sweep for d = 10 on N in [100, 112] (n = 90..102),
around the famous non-prime-power square 10^2 = 100 (where no projective plane of order 10 exists,
and ER(11) hybrid deletion only reaches N=113, d=10!).

Any SAT hit on N in [100, 110] with d = 10 immediately proves:
  R(C_4, S_n) = n + 11  (EXACT, matching Parsons UB!) for ALL N - 10 <= n <= 100!
"""
import time
from search_multipartite_sat import solve_rpartite_cyclic_sat

def main():
    jobs = [
        # Start from looser N=112, 110, 108, 105, 104, 100
        (4, 28, 10),  # N=112, d=10 -> n=102, R(C4, S_102) >= 113!
        (5, 22, 10),  # N=110, d=10 -> n=100, R(C4, S_100) = 111 (EXACT!)
        (4, 27, 10),  # N=108, d=10 -> n=98,  R(C4, S_98..100) = n + 11 (EXACT!)
        (6, 18, 10),  # N=108, d=10 -> n=98
        (5, 21, 10),  # N=105, d=10 -> n=95,  R(C4, S_95..100) = n + 11 (EXACT!)
        (4, 26, 10),  # N=104, d=10 -> n=94,  R(C4, S_94..100) = n + 11 (EXACT!)
        (4, 25, 10),  # N=100, d=10 -> n=90,  R(C4, S_90..100) = n + 11 (EXACT!)
        (5, 20, 10),  # N=100, d=10 -> n=90
    ]
    for r, m, d in jobs:
        N = r * m
        t0 = time.time()
        st, adj = solve_rpartite_cyclic_sat(r, m, d, conf_budget=150000)
        dt = time.time() - t0
        if st == "SAT":
            md = min(len(s) for s in adj)
            edges = sum(len(s) for s in adj) // 2
            print(f"*** FOUND!! *** r={r}, m={m} -> N={N}, d={md}, edges={edges} ({dt:.2f}s) => R(C4, S_{N-md}) >= {N+1}!")
            with open(rf"d:\Documents\GitHub\Math\Erdos Problems\552\rpart_N{N}_d{md}_r{r}_m{m}.txt", "w") as fp:
                for u, nb in enumerate(adj):
                    fp.write(f"{u}: {sorted(nb)}\n")
        else:
            print(f"r={r}, m={m:2d} (N={N:3d}, d={d}, n={N-d:3d}): {st} ({dt:.2f}s)")

if __name__ == "__main__":
    main()
