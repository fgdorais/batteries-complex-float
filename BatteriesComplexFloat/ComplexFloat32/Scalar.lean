/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.Float.Basic
public import Batteries.Data.Float.Elementary

/-!
# Scalar helpers for `ComplexFloat32`

Functions on `Float32` that the complex functions need and that neither Lean core nor Batteries
provides. `sqSumSubOne` is written in terms of core operations that have a logical model
(`Float32.Model`) and the error-free transformations of `Batteries.Data.Float.ErrorFree`; the
others call `exp`, `log` or `asinh`. Scaling (`twoPow`, `exponent?`, `ldexp`), `mulErr`,
`twoSum` and `hypot` come from Batteries.

## References

* [FreeBSD] FreeBSD msun library: `lib/msun/src/k_expf.c` (`__ldexp_cexpf`).
* [Goldberg1991] D. Goldberg, *What Every Computer Scientist Should Know About
  Floating-Point Arithmetic*, ACM Computing Surveys 23 (1991), no. 1, 5–48, Theorem 4.
-/

namespace Float32

/--
`a * a + b * b - 1` for `|b| ≤ |a|`, accurate also when the result is much smaller than `1`: the
squares are split exactly with `mulErr`, and the five terms are added with `twoSum`, keeping
their rounding errors.
-/
@[expose] public def sqSumSubOne (a b : Float32) : Float32 :=
  let aa := a * a
  let bb := b * b
  let (s₀, e₀) := twoSum aa (-1)
  let (s₁, e₁) := twoSum s₀ bb
  let (s₂, e₂) := twoSum s₁ (mulErr a a)
  let (s₃, e₃) := twoSum s₂ (mulErr b b)
  s₃ + (e₀ + e₁ + e₂ + e₃)

/-- `asinh (q * 2 ^ k)`, also when `q * 2 ^ k` overflows: then `asinh` of it is
`± (log |q| + (k + 1) log 2)` to within rounding. -/
public def asinhLdexp (q : Float32) (k : Nat) : Float32 :=
  let r := ldexp q k
  if r.isFinite then asinh r
  else copySign (log q.abs + (k + 1 : Nat).toFloat32 * 0.6931471805599453) q

/--
`c * exp x * 2 ^ k` for `x > 88.7`, where `exp x` overflows but the result may not. As in
`__ldexp_cexpf` of [FreeBSD], this uses `exp x = exp (x - k₀ * log 2) * 2 ^ k₀` with
`k₀ = 235`, a value for which `k₀ * log 2` rounds with an unusually small error. Both factors
are normalized to `[1, 2)` before they are multiplied, so that the result is rounded only twice.
-/
public def mulExpLarge (c x : Float32) (k : Int := 0) : Float32 :=
  let m := exp (x - 162.88958740)
  match m.exponent?, c.exponent? with
  | some e, some e' => ldexp (ldexp c (-e') * ldexp m (-e)) (e + e' + k + 235)
  | _, _ => c * m

/-- `log (1 + x)`, accurate also when `x` is small, by the method of [Goldberg1991, Theorem 4]
(due to Kahan): `log (1 + x) = x * log u / (u - 1)` with `u = 1 + x` rounded. -/
@[expose] public def log1p (x : Float32) : Float32 :=
  -- The rounding error of `1 + x` cancels out in `x / (u - 1)`.
  let u := 1 + x
  if u == 1 || x.isInf then x
  else log u * (x / (u - 1))

end Float32
