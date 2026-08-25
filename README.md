# P5 kernel-deficit formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22062707.svg)](https://doi.org/10.5281/zenodo.22062707)
[![Lean CI](https://github.com/SilverAsh7/p5-kernel-deficit-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/SilverAsh7/p5-kernel-deficit-lean/actions/workflows/lean.yml)

This is the small public entry point for the Lean 4 development accompanying
the P5 preprint by Dakota Charles Baker.  The implementation uses Lean 4.33.0
and Mathlib v4.33.0.  The maintained public repository is
<https://github.com/SilverAsh7/p5-kernel-deficit-lean>.

## Preprint

Dakota Charles Baker, *The Kernel Deficit Dominates Twice the Hull Deficit: A
sharp strengthening of Nakano's inequality*, Preprint v6, 2026,
<https://doi.org/10.5281/zenodo.22062707> (CC BY 4.0).

The link is the Zenodo concept DOI and always resolves to the latest public
version. For an exact text, use the version-specific DOI displayed by Zenodo.
This source tree corresponds to Preprint v6. GitHub and Zenodo are published
independently, so use a commit SHA for exact code and a version-specific DOI
for an exact manuscript.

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
lake build MathLab.P5.KernelDeficit
lake env lean MathLab/P5/KernelDeficit.lean
lake build
```

The named build comes first so a source-only fresh extraction creates the
project's local `.olean` files before the direct compiler check.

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

`P5-kernel-deficit-lean-v6.zip` is the portable source package accompanying
preprint v6.  It contains the Lake project metadata, pinned toolchain and
Mathlib manifest, this guide, every imported source needed by the public entry
module and the explicit `MathLab.Research` extension, and the source-only
vendored Schoenflies/Jordan dependency with its license and upstream record.
The proof architecture currently uses named `*Scratch.lean` modules, so their
full transitive import closure is included; `.lake` build caches are omitted.
After extraction, run the three commands above from the archive's
`P5-kernel-deficit-lean-v6/` directory. To compile the separately packaged
general-polygon route as well, run:

```text
lake build MathLab.Research
```

That research target is admission-free. Its general positive-ear removal,
positive-triangulation area certificate, shoelace/region-area bridge,
existential virtual-hull permutation/area certificate, and sorted-companion
theorems all report exactly `[propext, Classical.choice, Quot.sound]`.

This `main` branch publishes the proof-complete v6 source. The matching frozen
archive is 1,587,378 bytes with SHA-256
`6DD940DD393FDC2D9336C3D30C8E9C7BF34A9DF3DC4E598731B869AD4A12E10D`.
All theorem statements and proofs, Lake metadata, licenses, vendored sources,
and the `P5-KERNEL-DEFICIT.md` reproduction guide match that archive after
standard Git line-ending normalization. Five Lean-module comments in this
GitHub tree were updated to describe the now-completed route in present tense;
they do not change elaborated declarations. The root README, `CITATION.cff`,
`.gitattributes`, and `.github` workflow are maintained as repository-specific
presentation, Git hygiene, and CI metadata.

## License

The Math Lab sources are released under the Apache License 2.0.  The vendored
HoBrunnMinkowski development retains its own included Apache 2.0 license and
attribution. The source-only `schoenflies-lean` dependency is also Apache-2.0;
its included `LICENSE` and `UPSTREAM.md` record the upstream revision and local
Lean/Mathlib compatibility patch.
