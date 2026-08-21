# Jonathan Ho Brunn–Minkowski port

This subtree vendors the minimum source dependency chain needed for the Math
Lab planar Brunn–Minkowski wrapper. The original development is Jonathan Ho’s
[isoperimetric](https://github.com/hojonathanho/isoperimetric) repository,
pinned exactly at commit `29768f8beeaf17295cdf3853d37da35d7e2b0a5f`.

The upstream work is licensed under Apache License 2.0; a verbatim copy is in
[LICENSE](LICENSE). This notice and license apply to the vendored files in this
subtree and do not relicense the rest of the Math Lab repository.

## Local modifications

- Imports were relocated from `Isoperimetric.*` to
  `MathLab.External.HoBrunnMinkowski.*`.
- All declarations were wrapped in the collision-safe namespace
  `MathLab.External.HoBrunnMinkowski`.
- `PrekopaLeindler.lean` was adapted to Mathlib v4.33.0 at three compatibility
  points only: the `ae_restrict_iff` API, the volume-preserving uniqueness
  rewrite used for a marginal integral, and stale induction case tags.
- `BrunnMinkowski.lean` is otherwise theorem-content preserving; the project’s
  planar theorem is a separate thin wrapper around its `d = 1` result.
