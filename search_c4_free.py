"""
Fast targeted search for Modular Sidon Sets S in Z_N (size k) giving C_4-free sum graphs
G(N, S) on N vertices with min_deg >= k - 1 (proving R(C_4, S_{N-(k-1)}) >= N + 1!).

Specifically checks the smallest N for each k in {6, 7, 8, 9, 10}:
  k=6 (d=5): N in [31..42]  (note N=31 is Singer q=5)
  k=7 (d=6): N in [43..56]  (note N=43 impossible by Bruck-Ryser q=6; what about N=44,45,46,47?!)
  k=8 (d=7): N in [57..72]  (note N=57 is Singer q=7)
  k=9 (d=8): N in [73..90]  (note N=73 is Singer q=8)
  k=10 (d=9): N in [91..110] (note N=91 is Singer q=9)
  k=11 (d=10): N in [111..132] (note q=10 has NO projective plane! What is smallest N with Sidon size 11?!)
"""
import random
import time
from er_polarity import is_c4_free

def find_sidon(N, k, restarts=30, steps=2000):
    if k * (k - 1) > N - 1:
        return None
    rng = random.Random(1000 + N * 31 + k)
    for _ in range(restarts):
        # Fix 0 in S without loss of generality
        S = [0] + rng.sample(range(1, N), k - 1)
        in_S = set(S)
        diff_cnt = [0] * N
        collisions = 0
        for a in S:
            for b in S:
                if a != b:
                    d = (a - b) % N
                    if diff_cnt[d] >= 1:
                        collisions += 1
                    diff_cnt[d] += 1
        if collisions == 0:
            return sorted(S)

        for _ in range(steps):
            # Pick a colliding element (not 0)
            bad = [i for i in range(1, k) if any(diff_cnt[(S[i] - b) % N] > 1 for b in S if b != S[i])]
            if not bad:
                return sorted(S)
            idx = rng.choice(bad)
            old = S[idx]
            for b in S:
                if b != old:
                    d1, d2 = (old - b) % N, (b - old) % N
                    diff_cnt[d1] -= 1
                    if diff_cnt[d1] >= 1: collisions -= 1
                    diff_cnt[d2] -= 1
                    if diff_cnt[d2] >= 1: collisions -= 1
            in_S.remove(old)

            best_c = old
            best_add = 10**9
            for c in rng.sample(range(1, N), min(N - 1, 20)):
                if c in in_S:
                    continue
                add = 0
                for b in S:
                    if b == old: continue
                    if diff_cnt[(c - b) % N] >= 1: add += 1
                    if diff_cnt[(b - c) % N] >= 1: add += 1
                # Also check 2*(c-b) == 0 mod N (self-collision of c-b and b-c when N is even)
                if N % 2 == 0:
                    half = N // 2
                    for b in S:
                        if b != old and (c - b) % N == half:
                            add += 1
                if add < best_add or (add == best_add and rng.random() < 0.25):
                    best_add = add
                    best_c = c
            S[idx] = best_c
            in_S.add(best_c)
            for b in S:
                if b != best_c:
                    d1, d2 = (best_c - b) % N, (b - best_c) % N
                    if diff_cnt[d1] >= 1: collisions += 1
                    diff_cnt[d1] += 1
                    if diff_cnt[d2] >= 1: collisions += 1
                    diff_cnt[d2] += 1
            if collisions == 0:
                return sorted(S)
    return None

def main():
    t0 = time.time()
    for k, N_lo, N_hi in [(6, 31, 38), (7, 43, 55), (8, 57, 68), (9, 73, 84), (10, 91, 105), (11, 111, 130)]:
        d = k - 1
        found_N = []
        for N in range(N_lo, N_hi + 1):
            S = find_sidon(N, k, restarts=20, steps=1500)
            if S is not None:
                found_N.append((N, S))
                if len(found_N) >= 4:
                    break
        if found_N:
            N0, S0 = found_N[0]
            # Verify C4-free
            adj = [set() for _ in range(N0)]
            Sset = set(S0)
            for u in range(N0):
                for s in Sset:
                    v = (s - u) % N0
                    if v != u: adj[u].add(v)
            assert is_c4_free(adj)
            md = min(len(adj[u]) for u in range(N0))
            print(f"k={k:2d} (d={md:2d}): smallest found N={N0:3d} -> n={N0-md:3d}, R(C4, S_{N0-md}) >= {N0+1:3d} (sqrt(n)={((N0-md)**0.5):.2f}, n+sqrt(n)={N0-md+((N0-md)**0.5):.2f}) | S={S0}")
        else:
            print(f"k={k:2d}: none found in [{N_lo}, {N_hi}]")
    print(f"Done in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
