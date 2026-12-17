/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import Batteries.Data.Float.Basic
public import Batteries.Data.Float.ErrorFree
public import Batteries.Data.Float.Scale

/-!
# Scalar helpers for `ComplexFloat32`

Functions on `Float32` that the complex functions need and that neither Lean core nor Batteries
provides. `sqSumSubOne` is written in terms of core operations that have a logical model
(`Float32.Model`) and the error-free transformations of `Batteries.Data.Float.ErrorFree`; the
others call `exp`, `log` or `asinh`. Scaling (`twoPow`, `exponent?`, `ldexp`), `mulErr` and
`twoSum` come from Batteries.

`ComplexFloat32.hypot` is a `hypot` for `Float32` with a logical model, so that `ComplexFloat32.abs`
reduces in the kernel; core's `Float32.hypot` calls the C library.

## References

* [Borges2020] C. F. Borges, *Algorithm 1014: An Improved Algorithm for `hypot(x, y)`*, ACM
  Transactions on Mathematical Software 47 (2020), no. 1, Article 9, doi:10.1145/3428446.
* [FreeBSD] FreeBSD msun library: `lib/msun/src/k_expf.c` (`__ldexp_cexpf`).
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

end Float32

namespace ComplexFloat32

/--
`sqrt (a * a + b * b)` for `a ≥ b ≥ 0` in a range where the squares neither overflow nor
underflow, with the fused multiply-add correction step of [Borges2020], which makes the result
correctly rounded in almost all cases.
-/
@[expose] public def hypotCore (a b : Float32) : Float32 :=
  let h := Float32.sqrt (Float32.fma a a (b * b))
  let x := Float32.fma (-b) b (h * h - a * a) + Float32.mulErr h h - Float32.mulErr a a
  h - x / (2 * h)

/--
`sqrt (x * x + y * y)` for `Float32` without undue overflow or underflow, nearly always correctly
rounded [Borges2020]. As in IEEE 754-2019 §9.2 and C, the result is `inf` when either argument is
infinite, even if the other one is `NaN`. Arguments outside `[2 ^ (-50), 2 ^ 50]` are scaled by
powers of two first. Unlike core's `Float32.hypot`, this has a logical model.
-/
@[expose] public def hypot (x y : Float32) : Float32 :=
  if x.isInf || y.isInf then Float32.inf
  else if x.isNaN || y.isNaN then Float32.nan
  else
    let x := x.abs
    let y := y.abs
    let a := if x < y then y else x
    let b := if x < y then x else y
    if a == 0 then 0
    else if a > Float32.twoPow 50 then
      hypotCore (a * Float32.twoPow (-90)) (b * Float32.twoPow (-90)) * Float32.twoPow 90
    else if a < Float32.twoPow (-50) then
      hypotCore (a * Float32.twoPow 90) (b * Float32.twoPow 90) * Float32.twoPow (-90)
    else hypotCore a b

end ComplexFloat32
