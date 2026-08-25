# P5 kernel-deficit formalization

This is the small public entry point for the Lean 4 development accompanying
the P5 preprint by Dakota Charles Baker.  The implementation uses Lean 4.33.0
and Mathlib v4.33.0.  The maintained public repository is
<https://github.com/SilverAsh7/p5-kernel-deficit-lean>.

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

`lean/P5-kernel-deficit-lean-v6.zip` is the portable source package accompanying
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

That research target is admission-free. Its general ear-removal,
triangulation, shoelace/region-area, virtual-hull, and sorted-companion
theorems all report exactly `[propext, Classical.choice, Quot.sound]`.

The earlier `lean/P5-kernel-deficit-lean.zip` and the pinned GitHub snapshot
remain historical pre-split packages. The v6 archive retains the cleaner
production/research separation while supplying checked proofs on both sides.
The standalone archive's root `README.md` is a copy of this guide.

## License

The Math Lab sources are released under the Apache License 2.0.  The vendored
HoBrunnMinkowski development retains its own included Apache 2.0 license and
attribution. The source-only `schoenflies-lean` dependency is also Apache-2.0;
its included `LICENSE` and `UPSTREAM.md` record the upstream revision and local
Lean/Mathlib compatibility patch.
