# Random-greedy and all-order minimum-degree bounds

## The uniform \(C_4\)-free process stops too early

Start with \(N\) isolated vertices and repeatedly choose a uniformly
random edge from those that can be added without creating a \(C_4\).
For the terminal graph \(G\), [Bohman–Keevash, Theorem 1.1](https://doi.org/10.1007/s00222-010-0247-x)
gives \(\delta(G)\ge c(N\log N)^{1/3}\) with high probability.
In their strictly 2-balanced formula, \(C_4\) has \(v=e=4\).
[Picollelli](https://doi.org/10.1017/S0963548311000368) gives
\(\Delta(G)\le C(N\log N)^{1/3}\) with high probability; this is
also the cycle-length-four case of [Warnke's theorem](https://doi.org/10.1002/rsa.20468).
Thus the terminal minimum degree has order \((N\log N)^{1/3}\),
not order \(\sqrt N\), with high probability.

This rules out deletion-only alteration on any comparable-size
vertex set: it cannot raise the maximum degree. More generally, a
spanning alteration of a typical terminal graph attaining
\(\delta\ge(1-o(1))\sqrt N\) needs at least
\((\tfrac12-o(1))N^{3/2}\) **net** edge additions, by the handshake
lemma and \(e(G)=O(N^{4/3}(\log N)^{1/3})\). Simply balancing degrees
without such an edge gain cannot work. These results are about
uniform legal-edge selection, not a theorem about processes that
bias the next choice toward low-degree vertices or start with a
dense algebraic seed. The cited results give no square-root degree
guarantee for those variants.

## Degree-favoring experiment

At each of six gap orders, compare uniform legal-edge selection
against choosing a lowest-degree vertex with any legal partner,
then a lowest-degree legal partner (breaking ties uniformly).
Both runs start empty and stop only when no legal edge remains.
The table gives the best minimum degree across eight runs in
each mode. The [per-run CSV](degree-process.csv) includes edge
counts, maximum degrees and triangle coverage.

| Order | Best uniform \(\delta\) | Best degree-favoring \(\delta\) | Recorded deletion \(\delta\) |
|---:|---:|---:|---:|
| 196 | 8 | 9 | 11 |
| 225 | 8 | 9 | 14 |
| 576 | 12 | 13 | 22 |
| 1156 | 16 | 17 | 30 |
| 1225 | 16 | 18 | 32 |
| 1296 | 16 | 18 | 34 |

The degree-biased rule improves the best uniform degree by one
or two at every tested order, but still trails every recorded
polarity-deletion graph. These are finite comparisons, not a
bound on the biased process. The
[triangle-covered seed experiments](witness-growth.md)
also use the degree-favoring rule once the initial seed is fixed.

    clang++ -O3 -std=c++20 -Wall -Wextra -pedantic degree_process.cpp -o degree_process
    python3 verify_degree_process.py ./degree_process uniform balance

An independent graph-only check verifies four-cycle freeness,
the reported degrees and that every nonedge closes a four-cycle.

## Random deletion from an algebraic parent does reach the leading term

[Burr–Erdős–Faudree–Rousseau–Schelp, Theorem 2](https://www.renyi.hu/~p_erdos/1989-32.pdf)
use random deletion from a polarity graph for their Ramsey lower
bound. The same argument directly at prescribed graph order \(N\)
gives the following finite estimate. Choose a prime \(q\ge\sqrt N\)
and start with the \(v=q^2+q+1\) vertex polarity graph, with simple
degrees between \(q\) and \(q+1\). Delete a uniformly chosen
\(s=v-N\) vertices. For a fixed vertex \(u\) and integer \(t\ge1\),
the probability of deleting at least \(t\) of its neighbors is at most
\[
\binom{q+1}{t}(s/v)^t \le (e\mu/t)^t,\qquad
\mu=(q+1)s/v.
\]
The first inequality is a union bound over sets of \(t\) neighbors,
each of which is wholly deleted with probability at most \((s/v)^t\).
Taking \(t=\lceil\max(2e\mu,2\log_2 v)\rceil\) makes the chance that
**any** vertex loses \(t\) or more neighbors at most \(v2^{-t}<1\).
Thus an induced graph of order \(N\) has minimum degree at least
\(q-t+1\).

[Baker–Harman–Pintz](https://doi.org/10.1112/plms/83.3.532) allow
the choice \(q=\sqrt N+O(N^{21/80})\) just above \(\sqrt N\).
Then \(\mu=O(N^{21/80})\) and this gives
\[
h(N)\ge \sqrt N-O(N^{21/80})
\quad\text{for every sufficiently large }N.
\]
In particular the all-order \((1-o(1))\sqrt N\) target is already
achievable, by random deletion from a finite geometry rather than
random edge addition from the empty graph. A prime-in-short-interval
exponent \(\theta>0\) gives the same transfer with error
\(O(N^{\theta/2}+\log N)\); see the [literature note](literature.md)
for the published and preprint exponents. An \(o(\sqrt N)\) error is
not the constant error required for 552(ii).

## Stability and Erdős 765 do not supply the constant error

[He–Ma–Yang](https://doi.org/10.4208/csiam-am.SO-2021-0006)
show that for sufficiently large even \(q\), at order \(q^2+q+1\),
graphs within roughly \(q/2\) edges of the polarity edge bound are
spanning subgraphs of a unique polarity graph (with the theorem's
specified \(o(q)\) correction to the threshold). This is a structural
result for already dense graphs at a prescribed order, not a
construction at arbitrary order. The [deletion obstruction](algebraic-deletions.md)
still applies to the listed algebraic parents in its size range.

The leading asymptotic in [Erdős 765](https://www.erdosproblems.com/765)
is known. [Ma–Yang](https://doi.org/10.1112/blms.12810) refute the
specific second term \(N/4+o(N)\) but not the weaker two-sided
\(O(N)\) error. No cited result supplies the all-order linear-error
lower bound, much less an all-order minimum-degree guarantee with
constant error (which would imply that edge bound).
