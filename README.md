# FuseCert v1.0.0

[![License: MIT / CC0-1.0](https://img.shields.io/badge/License-MIT%20%2F%20CC0--1.0-blue.svg)](LICENSE)
[![Lean 4.37.0 Pure-Init](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init%20(88%20theorems)-blueviolet.svg)](lean/Challenge.lean)
[![Z3 + AVX-512 Parity](https://img.shields.io/badge/3--Way%20Parity-Lean%20%E2%86%94%20Z3%20%E2%86%94%20AVX--512-brightgreen.svg)](artifacts/golden_vectors.json)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39.svg)](https://orcid.org/0009-0007-1081-324X)

**Proof-Carrying Stateful Traversal Fusion, Retractable Incremental Folds, Composable ADT Bit-Layouts, and Read-Write Interface Certifier.**

FuseCert v1.0.0 unifies four orthogonal soundness laws into one fail-closed proof-carrying certification stack backed by a **Pure-`Init` Lean 4.37.0** formal proof tower (`0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `bv_decide`, `0` `grind`), a **Z3 5.5.0** symbolic verifier (`0` `z3.unknown` accepts), a **zero-dependency zero-FMA C++20/AVX-512** native library, and a drop-in Python SDK & CLI (`fusecert`).

## Four Certified Laws & Concrete Bug Refutations

| Law | Formal Guarantee | Concrete Refutation Certified in Lean & Z3 |
| :--- | :--- | :--- |
| **FC1** Stateful Traversal Fusion | Exact multi-stage product-automaton BFS (up to $2m^r - 1$) + `StageSwapBisim` / disjoint-state fusion (`FuseCert/TraversalFusion.lean`) | **`BUG1a`**: Gibbons–Oliveira self-commuting $f(s,x)=(s\oplus x, s)$ fails at length 2 (`156/256` 2-state stages fail); **`BUG1b`**: 4-state idempotent triple fuses pairwise yet breaks jointly (sharp: `0` failures at 3 states); $(2t+1)$-stage family forces shortest counterexample $2^t$ ($t=1..8$) |
| **FC2** Retractable Incremental Folds | Local relational invariant preservation (`init'`, `add'`, `del'`, `out'`) lifts globally over legal traces (`FuseCert/RetractableFold.lean`) | **`BUG2`**: naive `max`-only summary collapses `{0, 2}` and `{1, 2}` before retracting `2`; blocks count=0/absent underflow (`ATK-05`) and float64 cancellation (`ATK-06`); certifies exact `(sum, count, sum_sq)` and counted `0/1/>1` `relTagEntry` |
| **FC3** Composable ADT Bit-Layouts | Disjoint bitfield masks & domain bounds imply `decode(encode(v)) = v`, strict injectivity, and transitive rewrite composition (`FuseCert/ADTLayout.lean`) | **`BUG3`**: widening `RelID` to unconstrained `uint32` in `packRelColKey` (`<< 40`) collides `0xBF000000` and `0x40000000` to packed key `0`; certifies all 6 `dred-egglog` key packers |
| **FC4** Global RW Interfaces & Exploration | Reachable-state record-quotient bisimulation (RAW, Non-Interference, Visible Idempotence, Commutativity) + exploration floors (`FuseCert/ReadWriteCert.lean`) | **`BUG4`**: `read0 = b0 ^ (b0 & b1)` passes 100% of depth-1 checks from `(0,0)` yet fails at depth 2; blocks fixed-length walks (100% false pass at distance 1/2) and sublinear $2d + \ell < m$ |

## Verified Receipts (`0 B` GPU, Ryzen 7 9800X3D)

- **Lean 4.37.0 Proof Tower (`lean/`):** **88 public theorems** across 6 modules (`Core`, `TraversalFusion`, `RetractableFold`, `ADTLayout`, `ReadWriteCert`, `GoldenAndChallenge`), `0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `bv_decide`, `0` `grind`, axioms subset of `{propext, Classical.choice, Quot.sound}` (`0` `Classical.choice` on constructive core). **5/5 Palomar kernels passed** (`lean/Challenge.lean`, `formalization.yaml`, `comparator.json`) and **10/10** negative controls (`lean/neg/neg_01..neg_10.lean`) fail genuinely on Lean kernel elaboration.
- **Z3 & 3-Way Semantic-Fidelity Parity:** `11/11` symbolic checks pass (`proofs/symbolic/verify_fusecert_z3.py`); `21/21` golden-vector checks pass with **`0` mismatches** across Lean 4.37.0 (`artifacts/golden_vectors.json`), Python/Z3, C++20 AVX-512F, and C++20 Scalar (`SHA-256` verified by Lean, Python, and native `fc_sha256_canonical`).
- **Cohort A (`artifacts/phase1_report.json`):** `156/256` Gibbons–Oliveira self-fusion reproduction; 3-state sharp Z3 UNSAT; $(2t+1)$-stage $2^t$ scaling verified for $t=1..8$; `14/14` Apache Flink-style retractable folds (`12` certified + `2` broken rejected); RW exploration sweep across `m ∈ {2, 4, 8, 12, 16}`.
- **Cohort B Read-Only Channel-1 Audits (`0` disk writes):** `dred-egglog` (`6/6` packed keys certified, `3/3` retractable summaries certified, synthetic `u32 RelID` `BUG3` rejected) and `MathAbstract` (`EClassId = u32`, `104` exact 2-cycle involutions + `2` alias-canonicalizing arms in `dual_const_partner`, Klein-4 $\mathbb{Z}_2\times\mathbb{Z}_2$ `normalize_r0_klein` certified via `StageSwapBisim`).
- **Cohort C Red-Team (`ATK-01..ATK-12`):** **`12/12`** adversarial attacks blocked fail-closed (including `z3.unknown`, unknown schema key smuggling, and 1-bit SHA-256 tamper).

### Native C++20 / AVX-512F Benchmarks (`N >= 100,000`, `n_boot = 5,000`, `0` Drift)

| Workload | Elements | Fast Path | Baseline (Scalar/Seq) | Speedup (95% Paired CI) | vs. Python | Drift |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **FC1** Disjoint Traversal Fusion | 200,000 | 132.8 us (Fused) | 245.2 us (Seq) | **1.85x** `[1.82x, 2.12x]` | **127.3x** | 0 |
| **FC2** Retractable Group Fold | 200,000 | 42.0 us (AVX-512) | 727.3 us (Scalar) | **17.32x** `[17.03x, 18.24x]` | **536.2x** | 0 |
| **FC3** ADT64 `packRelColKey` | 200,000 | 65.4 us (AVX-512) | 252.8 us (Scalar) | **3.87x** `[3.02x, 4.44x]` | **897.8x** | 0 |
| **FC4** RW Batch Law Checker ($m=4$) | 100,000 | 144.9 us (AVX-512) | 421.9 us (Scalar) | **2.91x** `[2.81x, 3.02x]` | **687.0x** | 0 |

## Quickstart

```bash
uv sync --extra dev
uv run fusecert info
uv run fusecert verify-golden
uv run python proofs/symbolic/verify_fusecert_z3.py
uv run python bench/run_all_cohorts.py
uv run pytest -v
```

### Sequential Lean 4.37.0 Verification

Run Lean targets sequentially so `VerifyAxioms.lean` never reads stale `.olean` artifacts:

```bash
lake -d lean build
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)
```

### Building the Native Library

Windows (VS 2022 BuildTools, zero-CRT static `/MT`, zero-FMA `/fp:precise /arch:AVX512`):

```powershell
pwsh -NoLogo -NoProfile -NonInteractive -File csrc/build_dll.ps1
```

Portable CMake (default portable ISA; opt-in `-DFUSECERT_SIMD_ISA=AVX512`):

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DFUSECERT_SIMD_ISA=AVX512
cmake --build build --config Release
```

## License, Attribution & Disclaimer

- **Author:** Jordan D. Endres ([jordanendres.com](https://jordanendres.com), ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), GitHub `@inSeas0n`).
- **Dual Licensing:** Source code is licensed under the **MIT License** ([LICENSE](LICENSE)). Formal Lean 4 proofs, symbolic witnesses, golden vectors, and benchmark artifacts are dedicated to the public domain under **CC0-1.0** ([LICENSE-DATA-CC0](LICENSE-DATA-CC0)).
- **AI Assistance:** Developed with formalization, verification, and engineering assistance from **Gemini 4 Neon xHigh**.
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
