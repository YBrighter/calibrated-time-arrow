# Lean formalization supplements

Fixed source: [paper/MANUSCRIPT.md](../paper/MANUSCRIPT.md), original public commit `75edf01e2b9bab876c3244f02c223d99706a1dca`.

| Project | Verified scope in original author run | Entry |
|---|---|---|
| LF01 | Part I: general finite-word comparison upper bound, including singular PSD comparators. | [upper-bound/README.md](upper-bound/README.md) |
| LF02-B | Part II: same-rank-class sharpness in discrete and continuous time, plus arbitrary fixed sensors at rank two and codimension one; intermediate-rank sensors are existential. | [sharpness/README.md](sharpness/README.md) |

Each proof project uses Lean 4.19.0 and the same pinned Mathlib commit. The projects retain their original mathematical representations; they are independently checked, not a single unified Lean theorem. The supplied compiler reports refer to the original author runs. Follow each project’s README for a standalone rebuild.

This supplement is scoped to its explicit declarations. The original research paper, exact objects, review scope, and catalog are unchanged; the formalization files have their own [manifest](manifest.json).

## 中文说明

- **[LF01](upper-bound/README.md)**：Part I 一般判别上界（含奇异 PSD 比较器）。
- **[LF02-B](sharpness/README.md)**：Part II 离散及连续时间同秩类锐性；固定秩二和余维一传感器两端点；中间秩为存在性。

公开版保留证明源码原字节、固定依赖、命题映射与原运行证据。各工程分别形式化，不将其称为整个论文的机器证明。许可及署名沿用[仓库许可](../LICENSE.md)。
