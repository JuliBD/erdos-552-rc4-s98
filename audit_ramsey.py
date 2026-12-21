"""Standalone audit of the supplied graphs. Run with Python 3.10+."""
import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def from_report():
    shifts = {(0, 1): [0, 4, 13], (0, 2): [0, 5, 12], (0, 3): [0, 1, 3, 11],
              (1, 2): [1, 17, 18, 20], (1, 3): [3, 10, 25], (2, 3): [1, 15, 19]}
    g = [set() for _ in range(108)]
    for (i, j), offsets in shifts.items():
        for t in range(27):
            for s in offsets:
                u, v = 27*i + t, 27*j + (t+s) % 27
                g[u].add(v)
                g[v].add(u)
    return g


def audit(path):
    size, degree = path.stem.split('_N')[1].split('_')[:2]
    N, d = int(size), int(degree[1:])
    lines = path.read_text().splitlines()
    require(len(lines) == N, path)
    g = []
    for u, line in enumerate(lines):
        label, data = line.split(':')
        row = json.loads(data)
        require(int(label) == u and type(row) is list, line)
        require(all(type(v) is int and 0 <= v < N and v != u for v in row), line)
        require(len(row) == len(set(row)) == d, line)
        g.append(set(row))
    require(all(u in g[v] for u in range(N) for v in g[u]), 'asymmetric graph')
    if N == 108:
        require(g == from_report(), 'report and file differ')
    hits = 0
    for u, v in combinations(range(N), 2):
        common = g[u] & g[v]
        require(len(common) <= 1, (u, v, common))
        hits += len(common)
    require(hits == N*d*(d-1)//2, 'path count')
    n = N - d
    blue = max(len(set(range(N)) - {u} - g[u]) for u in range(N))
    require(blue < n, 'blue star')
    # At N+1 vertices, avoiding a blue star forces minimum red degree d+1.
    exact = (d+1)*d > N
    print(f'{path.name}: edges={N*d//2} blue_max={blue} '
          f'pairs(0,1,2+)={N*(N-1)//2-hits},{hits},0 '
          f'f({n}) {("=" if exact else ">=")} {N+1}')


if __name__ == '__main__':
    audit(ROOT / 'rpart_N108_d10_r4_m27.txt')
    for file in sorted(ROOT.glob('*_N*_d*.txt')):
        if file.name != 'rpart_N108_d10_r4_m27.txt':
            audit(file)
