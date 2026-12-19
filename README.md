# Exact general-product complexity for a four-by-two block Gram matrix

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25416093.svg)](https://doi.org/10.5281/zenodo.25416093)

Pure-core Lean 4.37.0 (`Init` only, zero Mathlib, zero `sorry`, standard axioms across all 141/141 public theorems, dual-ISA verified on x86_64 and aarch64 with `leanchecker --fresh` and identical `pp.all` statement hashes). Preprint PDF: `latex/main.pdf`. Priority is unassessed.

The candidate theorem gives a minimum of ten general products for a 4 × 2 input grid over ordered fields and, more generally, over infinite fields in which −1 is nonsquare. The lower bound allows arbitrary field coefficients and any finite number of recursive squares. Keven Crick's upper construction uses ten general products and fourteen squares with strict ternary integer coefficients. Its integer identity gives an upper bound after casting to any commutative ring.

- **Original Discovery** covers the candidate compound lower bound and, separately, Keven Crick's fourteen-square table.
- **Formalization** combines the frozen lower proof with a direct transcription and integer certificate for the fourteen-square table in the lower proof's coefficient model.
- **Independent Verification** records the desk review and arithmetic controls described in [Provenance.md](Provenance.md). The combined package passes clean dual-ISA `Lean 4.37.0` builds (0 errors, 0 warnings), fresh kernel replay (`leanchecker --fresh GramObstructions`), 141/141 standard-axiom checks, identical cross-ISA `pp.all` statement freeze, 6/6 source-mutant kills plus true control, and independent 1,024/1,024 exact symbolic + ternary + sign-perturbation checks.
- **Rediscovery + Extension** records the overlap between the separately developed lower arguments and credits the frozen proof's nonsquare-field statement. The intake's lower proof is a separate artifact.
- **Compounding Leverage** comes from using one coefficient model for the field-independent upper certificate and the field-sensitive lower obstruction.

[Proof.md](Proof.md) gives the coefficient conversion and the nine-product control over fields containing a square root of −1, including ℚ(i). [Stage0.md](Stage0.md) records the dated literature screen and its coverage gaps.

Lean entry points under `GramObstructions.C42` are `scheme42With14`, `scheme42With14_ternary`, `exactNoRootWith14`, and `exactOrderedWith14`. The finite-list avoidance hypothesis in `exactNoRootWith14` expresses infinitude. `Audit.lean` inventories public theorem declarations for axiom replay.

The minimum concerns the count of general products in the exact ordered-word Gram model. It does not assert optimality of the square count, a result for a 4 × 4 input grid, a scalar-only identity as a lower bound, a characteristic-two lower bound, border rank, numerical stability, or runtime.
