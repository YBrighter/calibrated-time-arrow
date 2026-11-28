# Calibrated Time Arrow

[Lean formalization supplements](formalization/README.md) — machine-checked proofs of selected core results.

**Sharp comparison horizons for calibrated hidden Markov observations of continuous-time irreversibility.**

How many observations are sufficient to distinguish a non-reversible sampled Markov dynamics from a reversible one when both share the same calibrated noisy sensor? With $n$ hidden states, rank-$r$ positive row-distinct emissions and common positive stationarity, a nonsingular non-detailed-balanced transition differs from a reversible PSD comparator on a word of length at most $2(n-r)+1$. Genuine CTMC examples attain this bound over the rank class. The first reversal witness can instead require $2(n-r)+2$ symbols. A longer $2(n-r)+3$ window provides stability on nonsingular compact classes. Fixed-interval sampling can erase generator irreversibility entirely.

- [English paper and complete proofs](paper/MANUSCRIPT.md) · [中文说明](README.zh-CN.md)
- [Reproduction instructions](reproduce/README.md) · [Original review status](reviews/STATUS.md)
- [Sources and citation](SOURCES.md) · [Exact records](catalog.json) · [Provenance map](provenance/manifest.json)

```sh
python -m pip install -r requirements.txt
python -B reproduce/run.py
python -B reproduce/verify_catalog.py .
```

P10-R01, AI-Native Science. The original E01 results have scoped Z01 independent-conversation support; two priority reviews remain insufficient. No claim of thermodynamic entropy production or generator identification at arbitrary sampling rates.

## Public research release v1

[Licenses and attribution](LICENSE.md) · [Public object availability and exact source mapping](provenance/public-availability.json) · [AI-Native Science](https://github.com/YBrighter/ai-native-science)

The scientific manuscript and reproduction programs are preserved from the frozen candidate. The active catalog covers the closed public selection; retained historical records may have restricted administrative dependencies. The availability map distinguishes those records from live entries. The original exact review scopes are unchanged; historical candidate-era rights wording is retained only inside original scientific/evidence bytes. Cite public manuscript record `ni:///sha-256;U41saiLKmnco9lWwS5cxOM6x3TWNsy2tjFJeKvc7SgI` and the release commit.
