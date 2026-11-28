# LF02-B — formal proof supplement

Part II: same-rank-class sharpness in discrete and continuous time, plus arbitrary fixed sensors at rank two and codimension one; intermediate-rank sensors are existential.

Source: [paper/MANUSCRIPT.md](https://github.com/YBrighter/calibrated-time-arrow/blob/75edf01e2b9bab876c3244f02c223d99706a1dca/paper/MANUSCRIPT.md), public commit `75edf01e2b9bab876c3244f02c223d99706a1dca`. See [CLAIMS.md](CLAIMS.md) for exact statement mapping and scope, and [FORMALIZATION.json](FORMALIZATION.json) for source hashes and the fixed evidence record.

## Rebuild

Install [Lean via elan](https://lean-lang.org/install/), then run from this directory on a compatible system with Bash, Git, and network access for the initial dependency acquisition:

```sh
bash check.sh --fetch-cache
```

The checked-in `lean-toolchain` pins Lean 4.19.0. `lakefile.toml` and `lake-manifest.json` pin Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its dependencies. The optional cache step requests the imported Mathlib modules and their dependencies. Once dependencies and caches are present, `bash check.sh` rechecks the project source using `lean --trust=0`; it creates temporary local proof build products and prints the axiom reports. No private environment bundle is required.

The original author run completed with exit 0, with 45 audited declarations. The source and original compiler/axiom output are included; only local paths in the compiler log have been normalized. The original run used a prepared fixed-version Mathlib environment. This standalone public wrapper was prepared from that check procedure; it has not yet been executed in that new configuration.

## License and attribution

AI-Native Science contributors (LF02-B); maintained by YBrighter. Project source and scripts: MIT. Authorized research documentation and generated evidence: CC BY 4.0. See [repository licenses](../../LICENSE.md); upstream libraries remain subject to their own licenses.
