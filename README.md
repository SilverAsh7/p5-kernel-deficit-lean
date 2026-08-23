# P5 kernel-deficit formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22062707.svg)](https://doi.org/10.5281/zenodo.22062707)
[![Lean CI](https://github.com/SilverAsh7/p5-kernel-deficit-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/SilverAsh7/p5-kernel-deficit-lean/actions/workflows/lean.yml)

This is the small public entry point for the Lean 4 development accompanying
the P5 preprint by Dakota Charles Baker.  The implementation uses Lean 4.33.0
and Mathlib v4.33.0.  The maintained public repository is
<https://github.com/SilverAsh7/p5-kernel-deficit-lean>.

## Preprint

Dakota Charles Baker, *The Kernel Deficit Dominates Twice the Hull Deficit: A
sharp strengthening of Nakano's inequality*, Zenodo, 2026,
<https://doi.org/10.5281/zenodo.22062707> (CC BY 4.0).

The link above is the Zenodo *concept* DOI and always resolves to the latest
version.  To cite an exact text, use the version DOI: the current version (v3) is
<https://doi.org/10.5281/zenodo.22064616>.  Earlier deposits are v2
<https://doi.org/10.5281/zenodo.22064316> and v1
<https://doi.org/10.5281/zenodo.22062708>.  Machine-readable citation metadata
is in [`CITATION.cff`](CITATION.cff).

## Headline theorems

- `MathLab.P5.c1` is the audited subtraction-free form

  `2 * area(K) * area(conv(F)) <= area(F)^2 + area(K) * area(F)`.

- `MathLab.P5.kernelDeficit_dominates_twice_hullDeficit` is the equivalent
  paper-facing form

  `2 * area(K) * (area(conv(F)) - area(F))
    <= area(F) * (area(F) - area(K))`.

Here `F` is a simple positively oriented polygonal cycle and `K` is the
geometric visibility kernel of its literal enclosed region.  The theorem does
not assume that `K` is nonempty or has positive area.

## Check the package

From the Lake project directory (`lean/MathLab/` in the research checkout, or
the repository root in the standalone distribution), run:

```text
lake env lean MathLab/P5/KernelDeficit.lean
lake build MathLab.P5.KernelDeficit
lake build
```

The entry module prints the axioms of both public statements.  The bracketed
axiom set on each labeled output line is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` or project-specific axiom in either theorem's dependency
closure.  The complete underlying development remains available through the
imports `MathLab.P5.C1`, `MathLab.P5.SKV`, and `MathLab.P5.CapUnion`; readers
who only want to verify the headline result need import only
`MathLab.P5.KernelDeficit`.

## Source distribution

`lean/P5-kernel-deficit-lean.zip` is the portable source package.  It contains
the Lake project metadata, pinned toolchain and Mathlib manifest, this guide,
and all imported Lean sources needed by the entry module.  It deliberately
omits `.lake` build caches and research scratch files.  After extraction, run
the three commands above from the archive's `P5-kernel-deficit-lean/`
directory.

The GitHub repository contains the same source-only package.  Its root
`README.md` is a copy of this guide.

## License

The Math Lab sources are released under the Apache License 2.0.  The vendored
HoBrunnMinkowski development retains its own included Apache 2.0 license and
attribution.
