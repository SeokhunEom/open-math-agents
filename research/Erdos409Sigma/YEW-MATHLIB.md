# A standalone proof of the moving prime criterion

[**SigmaYewMathlib.lean**](SigmaYewMathlib.lean) contains the algebraic part of [YEW.md](YEW.md) through `SigmaYew.moving` and `SigmaYew.relation`, with only `import Mathlib`. Use it by itself because its declarations also occur in the larger collection. The height estimates and uniformity in `SigmaWren` are separate.

In a Mathlib project with matching dependencies, place the file in the project root and run

~~~sh
lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SigmaYewMathlib.olean SigmaYewMathlib.lean
lake env bash -ec 'export LEAN_PATH=.:$LEAN_PATH; leanchecker -v SigmaYewMathlib'
~~~

The same source passed local checks on Lean 4.33.1 and 4.34.1. All 152 printed axiom reports agreed. The SHA-256 digest of the Lean source is `c78110005e20c6dd748e8ffa7cc3b16a8b3ec1fdc541c15f261b73a909a6792d`.
