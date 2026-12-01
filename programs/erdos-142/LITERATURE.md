# Literature

- [Kelley–Meka](https://arxiv.org/abs/2302.05537) obtain a stretched-exponential saving for \(k=3\). [Green–Tao](https://arxiv.org/abs/1705.01703) obtain a logarithmic-power saving for \(k=4\). [Leng–Sah–Sawhney](https://arxiv.org/abs/2402.17995) obtain \(\exp[-(\log\log N)^{c_k}]\) for \(k\ge5\).
- OpenAI's [September 2026 preprint][paper] claims \(r_k(N)\le C_k N\exp[-c_k(\log N)^{\varepsilon_k}]\) for fixed \(k\ge3\). This is strong enough for the four stretched-exponential leaves below. No independent validation of the preprint is asserted here.
- The public Lean [implementation][conclusions] also exports a result called
  `manuscriptQuantitativeDensityTheorem`, but its [actual type][model] has
  \((\log\log N)^{1+\eta}\) in the exponent, not \((\log N)^{\varepsilon_k}\).
  It gives a summable dyadic density bound, but it does not discharge the
  four stronger leaves. The [comparator scope][scope] is the reciprocal-sum
  theorem, not the preprint's stronger bound.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf
[conclusions]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean
[model]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean
[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md
