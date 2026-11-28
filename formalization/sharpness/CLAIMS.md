# P10-LF02-B — claims and exact coverage / 原命题映射

## Scientific scope and formal definitions

Fixed public source: `paper/MANUSCRIPT.md`, R01 commit 75edf01e2b9bab876c3244f02c223d99706a1dca, tree a8175ddbd11537ee8a90e7b00fa0bb1228a6dcab, NI `ni:///sha-256;MfxSadpkjXZmswBfmvAYEzDkbZo2_CJfrsgA32SZcz0`. Part II, comparison sharpness, not reversal sharpness or the Part I upper bound. Original LF02 proof unchanged (SHA256 `5a6f324ca0eacb9a28167cf1a35601f50132b4436a257366a7debde5bae638c5`). `LF02-v0-CLAIMS.md` documents the inherited discrete theorem and prior incomplete CTMC scope. Its incomplete status is historical.

`Mode j = Fin (j+2)`, `Vec j = Mode j → ℝ`, `Mat j = Matrix (Mode j) (Mode j) ℝ`. `SensorOK E r`: E stored by observation column, positive entries, each hidden-state row sums to one, injective hidden-state rows, and exact dimension r of the real span of emission columns. `ModelOK π P Q`: strictly positive entries for both, row stochastic, stationary for π, both matrix units, P fails weighted detailed balance, Q satisfies it, and vᵀ diag(π) Q v>0 for every nonzero real v. All primary statements quantify π strictly positive and normalized. `law π K E w` is the stationary HMM word probability (as in original LF02); `SharpAt π P Q E L` asserts equality on **all** lists of length < L and existence of an actual list of length L with different law.

New `CTMCOK π P Q GP GQ` is exactly:

```lean
GeneratorOK π GP ∧ GeneratorOK π GQ ∧
  diagonal π * GQ = GQᵀ * diagonal π ∧
  NormedSpace.exp ℝ GP = P ∧ NormedSpace.exp ℝ GQ = Q
```

`GeneratorOK` means every off-diagonal entry is nonnegative, `G *ᵥ 1 = 0`, `π ᵥ* G = 0`. These are real finite-state Markov generators (row convention). Sampling interval is 1; any positive interval can be handled mathematically by rescaling generators, not a separate formal theorem here. Q's generator obeys detailed balance explicitly. No conclusion-equivalent premise, no symbolic `exp` stub, no eigenvalue or determinant criterion in place of the exponential equation.

## Fully proved declarations in CTMC.lean

| Original Part II | Declaration | Actual scope |
|---|---|---|
| Scalar exp series agrees with Real.exp and Complex.exp | `scalar_complex_exp`, `scalar_real_exp` | Uses the defining Cauchy sequence and Mathlib series summability; standard exp, no new axiom. |
| Centered scalar decay | `projectorHom`, `exp_center` | Any real idempotent J: exp(a(I−J)) = J+exp(a)(I−J). Uses continuous unital ring map ℝ×ℝ. |
| Explicit log/rotation | `planeHom`, `exp_plane`, `exp_plane_quarter` | Arbitrary real finite square matrices with Π²=Π, R²=−Π, ΠR=RΠ=R. Continuous unital ring map ℝ×ℂ. Full exp(cΠ+θR)=(I−Π)+exp(c)cos(θ)Π+exp(c)sin(θ)R. For b=1 choose c=log(sqrt 2), θ=pi/4 and prove exp(cΠ+θR)=I+R exactly. |
| Active Jacobi block | `modeG_exp_null`, `modeG_exp_quarter`, `stateG_exp_null`, `stateG_exp_quarter`, `stateG_null_DB` | Combine commuting center and terminal plane; similarity by the actual weighted Gram–Schmidt frame; exp of the candidate generators is exactly stateP. Q generator weighted DB. |
| Fixed binary sensor | `binary_ctmc_sharpness` | Every j≥1 and admissible π,x, binary E rank 2, both ModelOK and SharpAt at 2j+1 plus CTMCOK. Choose a below both generator and sampled-entry positivity bounds, δ=Real.exp a, b=1. No conditions on frame added. |
| Singleton padding | `pad_exp`, `padG_DB` | Matrix direct sum with zero singleton generator, identity singleton sample. Actual exp equality by continuous unital ring hom from matrix × ℝ. |
| Common reset | `exp_mul_reset_projector`, `reset_exp`, `resetG_DB` | For normalized π and any GeneratorOK, exp(G)J=J by absolutely summable series; commuting generator exp(G+a(I−J))=reset π (exp a) (exp G). DB preserved. |
| Padding + reset + positive channel | `padded_binary_ctmc_sharpness` | s≥0 arbitrary; rank s+2, j+2+s states, same first difference 2j+1. Reset coefficient 1/2 from log(1/2); positive output channel parameter 1/2. All positivity, distinct rows, rank, word laws and model conditions inherited from previously checked lemmas. |
| General same-rank CTMC sharpness | **`all_rank_ctmc_sharpness`** | Every n≥3, 2≤r<n. Explicit cardinalities n and r. Existential π,E,P,Q,GP,GQ satisfying all three old specifications and CTMCOK. First difference at 2(n−r)+1. |
| Fixed rank-two sensor | **`fixed_rank_two_ctmc_sharpness`** | Arbitrary finite alphabet, arbitrary fixed admissible E of rank 2, arbitrary fixed positive normalized π; first difference 2j+1, both actual CTMC generators. Equality of column spans transfers all shorter words and existence of an actual distinguishing word in the original alphabet. |

## Fixed codimension one — independently completed

`CodimPlane.lean`: rank-nullity pairing map yields nonzero invisible vector; normalized weighted orthogonal construction `codim_plane` gives v in sensor span U, v perpendicular to 1, z perpendicular to U (including 1 and v), and unit weighted norms. `CodimAlgebra.lean`: weighted rank-one operators; root J, projector Π, skew R with checked algebra; P=J+δ(I−J+R), Q=J+δ(I−J); row/column stationarity, Q weighted DB and SPD, P nonDB; U two-letter compression equality and lag-two v-moment difference. `CodimWords.lean`: positivity for both sample matrices and both generators; `WeightedPlane.fixed_plane_sharp` proves equality of every word of length <3, some actual word of length 3 differs by span multilinearity (v,1,v virtual moment, not treated as a real letter). `CodimCTMC.lean`: explicit exp identities and Q generator detailed balance, invertibility via Matrix.isUnit_exp. **`fixed_codim_one_ctmc_sharpness`** quantifies every j≥1, arbitrary finite alphabet, arbitrary fixed `SensorOK E (j+1)` and arbitrary positive normalized π. Since n=j+2, r=n−1, L=3. Returns ModelOK, SharpAt and CTMCOK. This is not inferred from all-rank existential calibration.

## Limits

The requested Part II comparison lower-bound family for 2≤r<n is fully checked, including both endpoint fixed-sensor results. Intermediate ranks are **existential** in π,E, not universal for each fixed sensor. No theorem for the full row rank r=n paragraph, Part III reversal witness, Part I upper bound, Part IV, or general b/arctan parameter family is asserted here. The full plane exp formula is general; witnesses use b=1, which suffices for these existential claims. Strict positivity of sampled transitions is explicit in ModelOK. For general ranks the final reset generator has strictly positive off-diagonal entries by the inherited reset_generator theorem; CTMCOK itself requires nonnegative off-diagonals as requested. No claim about hidden-trajectory entropy or the paper's scientific priority.

## Evidence

All six proof modules compile using Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, `--trust=0`. See exact compiler statements, exit codes, and axiom output in `evidence/author-compile.log`, `evidence/author-compile.exit`, and `evidence/axioms.log`. All 45 audited declarations depend only on propext, Classical.choice, Quot.sound. No proof placeholder, custom axiom or native_decide in the accepted source. Initial missing closure: 278; one more CauSeqFilter module needed for the scalar exp series identification (total 279). The first build reached 251 successful modules, failed on OperatorNorm.Bilinear due to missing `maxSynthPendingDepth=3` Mathlib setting, and succeeded for remaining 27 with the pinned lakefile options. Network cache DNS lookup failed, so all additions compiled offline from pinned sources. These dependency-build details describe the original author run. No full library rebuild. The public check script instead uses the pinned Mathlib dependencies and, optionally, upstream precompiled caches.
