import SMSFormula.StandardAxiomsGuardCache

/-!
# A checked standard-axiom guard

`#print axioms` only prints an axiom cone: the build stays green whatever it shows.  The commands
below turn the inspection into a build failure.

* `#assert_standard_axioms c` fails unless every axiom in the cone of `c` is one of Lean's standard
  `propext`, `Classical.choice`, `Quot.sound` (so in particular `sorryAx`, the compiler-trust axioms
  and every project axiom are rejected);
* `#assert_not_declared c` fails if the fully qualified name `c` is declared in the environment.

`#assert_standard_axioms` uses Lean's `collectAxioms`, the function behind `#print axioms`.  Since
Lean 4.30 every `.olean` stores the axiom list of each of its declarations, computed by the same
traversal when the module was written.  `collectAxioms` reads these lists for imported constants and
walks only the constants of the current module, taken from the kernel environment.  Lean's
`collectAxioms` is compiled code; the earlier traversal of this guard
(`StandardAxiomsGuard.collectAvoiding` in `SMSFormula.StandardAxiomsGuardCache`) walked the whole
import closure in the interpreter, which took 15–35 s in each guarded file.  `collectAvoiding` and
its cache extension `cleanExt` stay defined for diagnostics.
-/

open Lean Elab Command

/-- Fail unless the axiom cone of the constant is within `propext`, `Classical.choice`,
`Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← collectAxioms c
  let bad := axs.filter fun a => !StandardAxiomsGuard.allowed.contains a
  unless bad.isEmpty do
    throwError "{c} depends on non-standard axioms: {bad}"
  logInfo m!"{c}: standard axioms only"

/-- Fail if the fully qualified name is declared in the current environment. -/
elab "#assert_not_declared " id:ident : command => do
  let n := id.getId
  if (← getEnv).contains n then
    throwError "{n} is declared"
  logInfo m!"{n} is not declared"

/-! Self-tests of the guard. -/

/-- A theorem with an empty axiom cone. -/
theorem standardAxiomsGuard_selfTest : True := trivial

#assert_standard_axioms standardAxiomsGuard_selfTest

/-- error: sorryAx depends on non-standard axioms: [sorryAx] -/
#guard_msgs in
#assert_standard_axioms sorryAx

/-- error: Lean.ofReduceBool depends on non-standard axioms: [Lean.ofReduceBool, Lean.trustCompiler] -/
#guard_msgs in
#assert_standard_axioms Lean.ofReduceBool

#assert_not_declared standardAxiomsGuard_noSuchConstant
