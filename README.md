<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="FuseCert v1.0.0: Proof-Carrying Traversal Fusion, Retractable Folds, ADT Layouts &amp; RW Certifier" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="lean/VerifyAxioms.lean"><img src="https://img.shields.io/badge/Lean_4.37.0-106_Theorems_%C2%B7_0_Mathlib-1a73e8?style=flat-square" alt="Lean 4.37.0"></a>
  <a href="formalization.yaml"><img src="https://img.shields.io/badge/Kernels-5%2F5_Paranoid_%2B_Palomar-188038?style=flat-square" alt="5-Kernel Audit"></a>
  <a href="https://doi.org/10.5281/zenodo.25325704"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25325704.svg" alt="Zenodo DOI"></a>
  <a href="https://github.com/inSeas0n/fusecert-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/fusecert-frontier/ci.yml?branch=main&style=flat-square&label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0_%2F_CC--BY--4.0-5f6368?style=flat-square" alt="Licenses"></a>
  <a href="llms.txt"><img src="https://img.shields.io/badge/Agent_Index-llms.txt-7472fe?style=flat-square" alt="Agent Index"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar II · Silicon & ML](https://jordanendres.com/systems) · `Neural & Tensor Compilers` · Related: [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [`MathAbstract`](https://github.com/inSeas0n/MathAbstract) · [`einsumcert-frontier`](https://github.com/inSeas0n/einsumcert-frontier) · [`simdcert-frontier`](https://github.com/inSeas0n/simdcert-frontier) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# FuseCert (`v1.0.0`): Proof-Carrying Traversal Fusion, Retractable Folds, ADT Layouts & RW Certifier

**Author:** Jordan D. Endres (`Independent Researcher`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **Preprint:** [Preprint PDF (`v1.0.0`)](https://github.com/inSeas0n/fusecert-frontier/releases/download/v1.0.0/fusecert-frontier-v1.0.0.pdf) ([LaTeX Source](paper/main.tex), [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0))

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

## Four Formal Laws (`FuseIR`, Strictly `0 B` GPU)

`FuseCert v1.0.0` unites four compiler and runtime verification walls inside one typed `FuseIR` with **3-way semantic-fidelity parity** across **Pure-`Init` Lean `4.37.0`**, **Z3 `5.5.0` / Python**, and **zero-FMA `C++20/AVX-512`**:

1. **`FC1` Traversal Fusion (arXiv:2612.02336):** Product-automaton bisimulation (disjoint + general reachable equivalence); refutes Gibbons-Oliveira (`BUG1a`, `156/256` fail), sharp 3-state vs 4-state `BUG1b`, and `(2t+1)`-stage `2^t` counterexamples.
2. **`FC2` Retractable Folds (arXiv:2611.35493):** Relational invariant certs for group folds, bounded `relTagEntry` counters, and multisets; blocks naive `max` (`BUG2`), count-zero underflow (`ATK-05`), and `float64` cancellation (`ATK-06`).
3. **`FC3` Composable ADT Layouts (arXiv:2611.19113):** Disjoint bitfield bijections and width-preserving chains over `uint64_t`; certifies `6/6` `dred-egglog` keys and blocks overlaps (`ATK-07`), `u32 RelID` overflow (`BUG3`), and truncation (`ATK-09`).
4. **`FC4` Read-Write Quotient & Exploration (arXiv:2611.11899):** Exact `(r, w)` commutation + idempotence laws and geometric walk budgets; blocks depth-2 parity bombs (`BUG4`) and `100%` false-pass fixed walks (`ATK-11`).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/bench-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/bench-light.svg">
    <img alt="FuseCert v1.0.0 Sealed CPU Benchmarks and Formal Cohort Suites" src="assets/bench-light.svg" width="100%">
  </picture>
</p>

## Verified Release Metrics (`v1.0.0`, `0 B` GPU)

| Gate | Verified Outcome | Source |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower** | **106 declarations** (`88` public + `18` private, `32` `Challenge.lean`; `0` Mathlib/`sorryAx`/`native_decide`/`bv_decide`/`grind`) | [VerifyAxioms.lean](lean/VerifyAxioms.lean) |
| **5-Kernel + Palomar** | **5/5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `palomar_ready=true` | [formalization.yaml](formalization.yaml) |
| **Neg & Z3 `5.5.0`** | **10/10** Lean neg controls (`rc!=0`) · **11/11** Z3 checks (`0` `z3.unknown`, `BUG1a`/`BUG1b`/`BUG2`/`BUG3`/`BUG4`) | [verify_fusecert_z3.py](proofs/symbolic/verify_fusecert_z3.py) |
| **3-Way Parity** | **21/21 checks, `0` drift** (`Lean 4.37.0 <-> Z3/Python <-> C++20/AVX-512` + SHA-256 self-test) | [golden_vectors.json](artifacts/golden_vectors.json) |
| **Cohort A (FC1/FC2)** | **156/256** Gibbons-Oliveira refuted · sharp 3-state UNSAT · `2^t` (`t=1..8` -> `2..256`) · **14/14** Flink folds | [phase1_report.json](artifacts/phase1_report.json) |
| **Cohort A (FC4 RW)** | `m in {2,4,8,12,16}`: fixed walk `100%` false-pass vs geometric **`40.2%–50.2%`** detection (`40–10,240` samples) | [phase1_report.json](artifacts/phase1_report.json) |
| **Cohort B (Zen 5)** | AVX-512F `0` drift: `FC2` **`17.32x`** (`536x` Py), `FC3` **`3.87x`** (`898x` Py), `FC1` **`1.85x`** (`127x` Py), `FC4` **`2.91x`** (`687x` Py) | [fusecert_avx512.cpp](csrc/fusecert_avx512.cpp) |
| **Read-Only Channel-1** | `0` sibling writes: `dred-egglog` **6/6** keys + **3/3** folds (`BUG3` rejected) · `MathAbstract` **106** arms + Klein-4 `r0` | [channel1_audit.py](src/fusecert/channel1_audit.py) |
| **Red-Team & Suite** | **12/12** attacks (`ATK-01..12`) blocked fail-closed · `43/43` `pytest`, `0` `ruff`/`ty` | [run_all_cohorts.py](bench/run_all_cohorts.py) |

## Quickstart & Sequential Verification (`0 B` GPU, `concurrency = 1`)

```bash
export CUDA_VISIBLE_DEVICES=-1
sha256sum -c SHA256SUMS.txt
uv sync --locked --extra dev
uv run --no-sync fusecert verify-golden
uv run --no-sync fusecert certify-fusion --demo disjoint
uv run --no-sync fusecert certify-layout --demo relcol32_bug3   # BUG3 fail-closed (rc=2)
uv run --no-sync fusecert audit-channel1
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true -D linter.unusedSimpArgs=true -D linter.unusedVariables=true lean/VerifyAxioms.lean
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)
uv run --no-sync python proofs/symbolic/verify_fusecert_z3.py
uv run --no-sync pytest -v && uv run --no-sync ruff check . && uv run --no-sync ty check
```

## Licensing & AI Assistance

- **AI Assistance:** Assisted by **Gemini 4 Neon xHigh**; all theorems, certificates, native kernels, and numerical artifacts are machine-checked via Lean `4.37.0`, 5 proof kernels, Z3, and `pytest`.
- **Hybrid Licensing:** Code under **[MIT](LICENSE)**; Lean proofs, golden vectors, and sealed data under **[CC0-1.0](LICENSE-DATA-CC0)**; technical report (`paper/`) under **[CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)**. Zenodo DOI: [10.5281/zenodo.25325704](https://doi.org/10.5281/zenodo.25325704) (Concept: [10.5281/zenodo.25325703](https://doi.org/10.5281/zenodo.25325703)) · [SHA256SUMS.txt](SHA256SUMS.txt) · [CITATION.cff](CITATION.cff) · [codemeta.json](codemeta.json).
