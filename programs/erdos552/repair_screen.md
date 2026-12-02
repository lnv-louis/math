# Bounded edge-repair screen

For each seed in [the deletion table](degree_ten_twelve.tsv) with
certified degree below $\lfloor\sqrt N\rfloor$, fix all its edges except
for a sampled 0%, 5%, 10%, 15% or 20%. Then seek any completion of
the fixed graph, not necessarily a subgraph of the original
polarity host, using degree constraints and clauses forbidding
potential four-cycles. A nonedge is excluded in advance only
if adding it alone closes a four-cycle with three fixed edges.

Run **python3 repair_search.py** with PySAT and CaDiCaL 1.9.5.
The default run fixes 17 edge sets per order, with a 4,000-conflict
limit per SAT solve. All 238 restrictions at 100–112 and 144,
and all 238 at 145–158, were infeasible; none hit the limit.
These refutations apply only to completions of the tested fixed
edge sets. They do not bound $\mu(N)$ for arbitrary graphs.
The encoding was cross-checked against brute-force completion
of all 548 labelled $C_4$-free five-vertex hosts at degree
bounds one to three.
