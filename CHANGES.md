# Exponent 195

Version 0.29.1 · 29 December 2026

## Proof structure

[Final195.lean](Burnside253/Final195.lean) proves `narrow_195` using `hush_impossible` and deduces `reduced_195`. This supplies the local step needed in the induction on rank. The proof of `infinite195` applies `at195_of_narrow` to that step.

A second deduction, `Binary.direct195`, uses binary words. Both deductions share the local step. [Independent.lean](Independent.lean) checks that the binary argument does not invoke the earlier infinitude conclusions. The [dependency log](verification/independence.txt) lists the four declarations checked.

The final two theorems extend the result to arbitrary bases with at least two elements and to multiples of 195. The project retains the original namespace so all imports and proof terms match the verified Lean sources.

## Verification records

- [Clean build](verification/clean/build.txt) of the 806 project modules with the dependencies already installed.
- [Theorem statements and axioms](verification/statement.txt), [axiom audit](verification/audit.txt) and [kernel replay](verification/kernel.txt).
- [Nanoda check](verification/nanoda.txt) of 26,204 declarations exported for [23 targets](targets.txt) and their dependencies. To repeat this optional check after building the project, place `leanexport` from lean4export 3.1.0 and `nanoda_bin` from Nanoda 0.4.19 on your `PATH` and run `bash nanoda.sh`.

## Earlier versions

The [previous change log](upstream/CHANGES-201.md) and [original BurnsideOdd README](upstream/README.md) document the source history. Their file lists and build instructions refer to earlier releases. For this release use the [current instructions](README.md#verification).
