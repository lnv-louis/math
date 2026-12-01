# Log

## 2026-12-01 — H1, orders 144 and 162

- Every connected Cayley graph on a group of order 144 or 162 has a Hamiltonian cycle (computer-assisted, not Lean). See [README](README.md).
- 40,154 sets: 38,067 for 187 nonabelian groups of order 144, and 2,087 for 50 of order 162. One set, in `SmallGroup(144,191)`, needed Pósa rotations.
- An independent checker replays every word. Completeness was rerun by brute force for every group except `SmallGroup(162,54)`, which was checked by count against GAP orbit sizes.
- Next open order below 200 outside the published families: 192.
