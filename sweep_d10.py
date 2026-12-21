"""Search for degree-10 cyclic lifts at selected orders from 100 to 112.

A verified witness gives R(C4, S_n) >= N+1 for every n >= N-10.
For 100 <= N <= 110 this matches Parsons at n = N-10.
The verified N=108 graph gives equality at 98 leaves only.
"""
import time
from search_multipartite_sat import solve_rpartite_cyclic_sat

def main():
    jobs = [
        # Start from looser N=112, 110, 108, 105, 104, 100
        (4, 28, 10),  # N=112, d=10 -> n=102
        (5, 22, 10),  # N=110, d=10 -> n=100
        (4, 27, 10),  # N=108, d=10 -> n=98
        (6, 18, 10),  # N=108, d=10 -> n=98
        (5, 21, 10),  # N=105, d=10 -> n=95
        (4, 26, 10),  # N=104, d=10 -> n=94
        (4, 25, 10),  # N=100, d=10 -> n=90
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
