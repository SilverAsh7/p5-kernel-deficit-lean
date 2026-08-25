# Vendored Schoenflies topology dependency

This directory is a source snapshot of
[`alonamaloh/schoenflies-lean`](https://github.com/alonamaloh/schoenflies-lean)
at upstream commit
`05a43d29cde026618777db3d4e4316204ccca237` (2026-08-06).

The upstream project targets Lean/Mathlib 4.32.2. This snapshot is retargeted
to the containing MathLab project's Lean/Mathlib 4.33.0 and carries one
compatibility-only source change in `Schoenflies/Subarc.lean`: the image of
the affine reparameterization is exposed with `change` before simplifying
`smul_eq_mul`. No theorem statement or mathematical argument is changed.

Validation before vendoring:

- upstream `lake build Schoenflies`: 2,518 jobs, exit 0;
- upstream audit: 4,908 declarations checked, 0 unclean, 0 unresolved;
- 4.33 port `lake build Schoenflies.JordanClosed
  Schoenflies.AlternatingCrosscuts`: 2,457 jobs, exit 0;
- no `sorry`, `admit`, or `native_decide` in the default `Schoenflies`
  source target.

The intentionally incomplete comparator challenge from upstream is not
vendored. The upstream Apache License 2.0 text is retained as `LICENSE`, and
all source copyright and license headers are unchanged.
