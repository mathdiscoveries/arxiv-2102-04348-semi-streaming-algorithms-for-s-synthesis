# Where the random-subset bound is quoted

| Key | Work consulted | URL / DOI | Read depth | Use |
|---|---|---|---|---|
| `garg2021` | P. Garg, L. Jordan, and O. Svensson, *Semi-Streaming Algorithms for Submodular Matroid Intersection*, IPCO 2021 and *Math. Program.* 197 (2023), 967–990; `arXiv:2102.04348v1`. | https://arxiv.org/abs/2102.04348v1 | full text (`arXiv:2102.04348v1`) | Lemma 13 quotes Lemma 2.2 of N. Buchbinder, M. Feldman, J. Naor, and R. Schwartz, *Submodular Maximization with Cardinality Constraints* (SODA 2014). The original was not read. |
| `levin2021` | R. Levin and D. Wajc, *Streaming Submodular Matching Meets the Primal-Dual Method*; `arXiv:2008.10062v2`. | https://arxiv.org/abs/2008.10062v2 | full text (`arXiv:2008.10062v2`) | Lemma 2.2 quotes the same lemma. |

`submodular_expect_union_ge` in `ModularFlatPacking/Submodular.lean` proves the finite
Bernoulli-cube specialization of this bound.

```json
{"standard": "cited-places v1", "places": [
  {"key": "garg2021", "place": "Lemma 13", "opened": "https://arxiv.org/abs/2102.04348v1", "edition": "arXiv v1, p. 13", "words": "Lemma 13 (Lemma 2.2 in [BFNS14]). ... be a non-negative submodular function ... not necessarily independently"},
  {"key": "levin2021", "place": "Lemma 2.2", "opened": "https://arxiv.org/abs/2008.10062v2", "edition": "arXiv v2, printed p. 6 (PDF page 7)", "words": "Lemma 2.2 ([14]). ... be a non-negative submodular function ... not necessarily independently"}
]}
```
