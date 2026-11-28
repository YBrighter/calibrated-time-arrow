# Review status

Z01: self-reported new independent conversation, nonblind, shared controller and possible model family, no host attestation. The following statuses attach to the original exact target; no review transfers to the R01 manuscript.

| Z01 review | Outcome | Dimension | Exact target | Review NI |
|---|---|---|---|---|
| PSD-SPD-CTMC-correctness | accept | mathematical correctness: SPD/CTMC upper | `ni:///sha-256;8chwtkg4saDY9WkQ40UhJDc-GXtIQKujTFRAe50RkTI` | [ni:///sha-256;m7D9MBCODM_-gQD6mzEHA_JjQPgdVYvaN8RBfwvNS5I](../objects/9bb0fd30108e0ccffe8100fa9b310703f26340f81d558bda37c4417f0bcd4b92) |
| PSD-singular-correctness | accept | mathematical correctness: singular PSD | `ni:///sha-256;8chwtkg4saDY9WkQ40UhJDc-GXtIQKujTFRAe50RkTI` | [ni:///sha-256;FOff3FGDannaQu9rcNMaQ0Qxauq18B8mW61XIyiwY4o](../objects/14e7dfdc51836a79da42ef6b70d31a4344316aeab5f01f265bad572328b0638a) |
| PSD-sharpness-correctness | accept | mathematical correctness: sharpness | `ni:///sha-256;8chwtkg4saDY9WkQ40UhJDc-GXtIQKujTFRAe50RkTI` | [ni:///sha-256;5w34VjnmfnDpEBGKeq1YMh0autDEDkWsZ-5CZnjEPxE](../objects/e70df85639e67e70e910118a7aad58321d1abad0c40e45ac67ee426678c43f11) |
| rate-inverse-correctness | accept | mathematical correctness: long-window inverse | `ni:///sha-256;9SJm6sdjeBKdmdYolr-lRn_TpuYwErewVbQo9T7ikSo` | [ni:///sha-256;StUoTIJRtoeKyh-YYvM__i86x8Jvg_bEdnmTcJlZ2x8](../objects/4ad5284c8251b6878aca1f9862f33ffe2f3ac7c26f83f6c4767993709959db1f) |
| rate-alias-correctness | accept | mathematical correctness: generator/sampling | `ni:///sha-256;9SJm6sdjeBKdmdYolr-lRn_TpuYwErewVbQo9T7ikSo` | [ni:///sha-256;BqJjhBA009X4rS74Hup8oM5s_Mb8yuq4rWhd8IpNoj0](../objects/06a263841034d3d5f8ad2ef81eea7ca0ce6cfcc6fccaeab8ad685df08a4da23d) |
| rate-KL-correctness | accept | mathematical correctness: conditional KL/testing | `ni:///sha-256;9SJm6sdjeBKdmdYolr-lRn_TpuYwErewVbQo9T7ikSo` | [ni:///sha-256;ScGY5kNsA2cW-UE0vuOUb8RLuI4Cu9LT9OAg-Py00-o](../objects/49c198e6436c036716f94134bee3946fc44bb88e02bbd2d3f4e020f8fcb4d3ea) |
| exact-checks-reproduction | accept | evidence reproducibility and scope | `ni:///sha-256;pndCO2g-zibTGtRaN8MjuYPFZmg2rNu0vS0L7IS8onY` | [ni:///sha-256;-MJFZ8cfu_cl3PdAEoorjSLpgVZWpV8vkOAap9Zo9RU](../objects/f8c24567c71fbbf725dcf740128a2b8d22e9815656a55f2f90e01aa7d668f515) |
| PSD-priority | insufficient | novelty and priority | `ni:///sha-256;8chwtkg4saDY9WkQ40UhJDc-GXtIQKujTFRAe50RkTI` | [ni:///sha-256;3-ZLrfdrDg3B3Ri_u4muCRZPxJupD_f9UhDDfBPfBSE](../objects/dfe64badf76b0e0dc1dd18bfbb89ae09164fc49ba90ff7fd5210c37c13df0521) |
| rate-priority | insufficient | novelty and priority | `ni:///sha-256;9SJm6sdjeBKdmdYolr-lRn_TpuYwErewVbQo9T7ikSo` | [ni:///sha-256;q2juUtefQm7Ws9Jr_c_UmT02KIKYRz5ADYdN2a5AWTw](../objects/ab68ee52d79f426ed6b3d26bfdcfd4993d36288298473e400d874dd9ae40593c) |

## Exact scopes and evidence

### PSD-SPD-CTMC-correctness
Fixed positive row-distinct E, common pi, 2≤r<n, nonsingular non-DB P, SPD Q and singular Q with no reachable kernel encounter; exact bound 2(n-r)+1; reversible CTMC Q SPD, require sampled non-DB P

Evidence: [ni:///sha-256;xOb5MtvTt3jJdVgE67-U00fIUIAj00uL-hbFslaRDVQ](../objects/c4e6f932dbd3b778c9755804ebbf94d347c8508023d34b8bfa16c5b256910d54), [ni:///sha-256;LOiSO8iLu4Ga3RgPEKlZlqcazxl-0bNLtAuT5XsgkCE](../objects/2ce8923bc88bbb819add180f10a95996a71acf197ed1b34bb40b93e57b209021)

### PSD-singular-correctness
Only rank n-1 singular kernel encounter after word relation proof; rank-two kernel step, F=G, oblique compression, rational square and cyclic isometry; also no-encounter singular case

Evidence: [ni:///sha-256;xOb5MtvTt3jJdVgE67-U00fIUIAj00uL-hbFslaRDVQ](../objects/c4e6f932dbd3b778c9755804ebbf94d347c8508023d34b8bfa16c5b256910d54), [ni:///sha-256;LOiSO8iLu4Ga3RgPEKlZlqcazxl-0bNLtAuT5XsgkCE](../objects/2ce8923bc88bbb819add180f10a95996a71acf197ed1b34bb40b93e57b209021)

### PSD-sharpness-correctness
Genuine CTMC lower for each rank class, every fixed rank-two/defect-one E and pi; intermediate fixed E not proven; comparison not reversal witness

Evidence: [ni:///sha-256;xOb5MtvTt3jJdVgE67-U00fIUIAj00uL-hbFslaRDVQ](../objects/c4e6f932dbd3b778c9755804ebbf94d347c8508023d34b8bfa16c5b256910d54), [ni:///sha-256;LOiSO8iLu4Ga3RgPEKlZlqcazxl-0bNLtAuT5XsgkCE](../objects/2ce8923bc88bbb819add180f10a95996a71acf197ed1b34bb40b93e57b209021)

### rate-inverse-correctness
Word length ≤2h+1, fixed E/pi and common singular floor s; finite uniform b_s and inverse Lipschitz; no claim at 2h-1

Evidence: [ni:///sha-256;C_ikRAR_sj4caqSzcFmE7qGphlz60_X8t6z9NXxUM54](../objects/0bf8a444047fb23e1c6aa4b3705984eea1a9865cfad3f5fcb7acfd357c54339e), [ni:///sha-256;xOb5MtvTt3jJdVgE67-U00fIUIAj00uL-hbFslaRDVQ](../objects/c4e6f932dbd3b778c9755804ebbf94d347c8508023d34b8bfa16c5b256910d54)

### rate-alias-correctness
Weighted singular floor exp(-2tau R), exact 3-state alias, tau R<π sufficient principal log uniqueness and Lipschitz, not necessary; arbitrary bounded rate generator flux not identified

Evidence: [ni:///sha-256;C_ikRAR_sj4caqSzcFmE7qGphlz60_X8t6z9NXxUM54](../objects/0bf8a444047fb23e1c6aa4b3705984eea1a9865cfad3f5fcb7acfd357c54339e)

### rate-KL-correctness
Uniform null Dobrushin lower KL rate and both-side mixing test; matching lower only classes with interior reversible base and small skew perturbations; no short-window quantitative law

Evidence: [ni:///sha-256;C_ikRAR_sj4caqSzcFmE7qGphlz60_X8t6z9NXxUM54](../objects/0bf8a444047fb23e1c6aa4b3705984eea1a9865cfad3f5fcb7acfd357c54339e)

### exact-checks-reproduction
Author program 14 cases 23056 words byte-identical log, symbolic identities; separate 126 word and three four-dimensional exact checks; not a machine proof

Evidence: [ni:///sha-256;LOiSO8iLu4Ga3RgPEKlZlqcazxl-0bNLtAuT5XsgkCE](../objects/2ce8923bc88bbb819add180f10a95996a71acf197ed1b34bb40b93e57b209021), [ni:///sha-256;g-VDYR0MFyg59t4w9nmE5e5TRQ04XmrLm20k6pie1yk](../objects/83e543611d0c172839f6de30f67984e5ee53450d385e6acb9b6d24ea989ed729)

### PSD-priority
No full literature priority check in this bounded final review

Evidence: [ni:///sha-256;g-VDYR0MFyg59t4w9nmE5e5TRQ04XmrLm20k6pie1yk](../objects/83e543611d0c172839f6de30f67984e5ee53450d385e6acb9b6d24ea989ed729)

### rate-priority
No full literature priority check in this bounded final review

Evidence: [ni:///sha-256;g-VDYR0MFyg59t4w9nmE5e5TRQ04XmrLm20k6pie1yk](../objects/83e543611d0c172839f6de30f67984e5ee53450d385e6acb9b6d24ea989ed729)

Public availability: see [public object map](../provenance/public-availability.json). The public verifier checks the closed public selection and retained exact historical bytes, not private administrative dependency closure. Historical descriptions refer to the frozen candidate.
