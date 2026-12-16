/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.Float.Basic
public import Batteries.Data.Float.Elementary

/-!
# Scalar helpers for `ComplexFloat`

Functions on `Float` that the complex functions need and that neither Lean core nor Batteries
provides. `sqSumSubOne` is written in terms of core operations that have a logical model
(`Float.Model`) and the error-free transformations of `Batteries.Data.Float.ErrorFree`; the
others call `exp`, `log` or `asinh`. Scaling (`twoPow`, `exponent?`, `ldexp`), `mulErr`,
`twoSum` and `hypot` come from Batteries.

## References

* [FreeBSD] FreeBSD msun library: `lib/msun/src/k_exp.c` (`__ldexp_cexp`) and
  `lib/msun/src/s_ctanh.c`.
* [Goldberg1991] D. Goldberg, *What Every Computer Scientist Should Know About
  Floating-Point Arithmetic*, ACM Computing Surveys 23 (1991), no. 1, 5–48, Theorem 4.
-/

namespace Float

/--
`a * a + b * b - 1` for `|b| ≤ |a|`, accurate also when the result is much smaller than `1`: the
squares are split exactly with `mulErr`, and the five terms are added with `twoSum`, keeping
their rounding errors.
-/
@[expose] public def sqSumSubOne (a b : Float) : Float :=
  let aa := a * a
  let bb := b * b
  let (s₀, e₀) := twoSum aa (-1)
  let (s₁, e₁) := twoSum s₀ bb
  let (s₂, e₂) := twoSum s₁ (mulErr a a)
  let (s₃, e₃) := twoSum s₂ (mulErr b b)
  s₃ + (e₀ + e₁ + e₂ + e₃)

/-- `asinh (q * 2 ^ k)`, also when `q * 2 ^ k` overflows: then `asinh` of it is
`± (log |q| + (k + 1) log 2)` to within rounding. -/
public def asinhLdexp (q : Float) (k : Nat) : Float :=
  let r := ldexp q k
  if r.isFinite then asinh r
  else copySign (log q.abs + (k + 1 : Nat).toFloat * 0.6931471805599453) q

/--
`c * exp x * 2 ^ k` for `x > 709`, where `exp x` overflows but the result may not. As in
`__ldexp_cexp` of [FreeBSD], this uses `exp x = exp (x - k₀ * log 2) * 2 ^ k₀` with `k₀ = 1799`, a
value for which `k₀ * log 2` rounds with an unusually small error. Both factors are normalized
to `[1, 2)` before they are multiplied, so that the result is rounded only twice.
-/
public def mulExpLarge (c x : Float) (k : Int := 0) : Float :=
  let m := exp (x - 1246.97177782734161156)
  match m.exponent?, c.exponent? with
  | some e, some e' => ldexp (ldexp c (-e') * ldexp m (-e)) (e + e' + k + 1799)
  | _, _ => c * m

/-- `log (1 + x)`, accurate also when `x` is small, by the method of [Goldberg1991, Theorem 4]
(due to Kahan): `log (1 + x) = x * log u / (u - 1)` with `u = 1 + x` rounded. -/
@[expose] public def log1p (x : Float) : Float :=
  -- The rounding error of `1 + x` cancels out in `x / (u - 1)`.
  let u := 1 + x
  if u == 1 || x.isInf then x
  else log u * (x / (u - 1))

end Float
