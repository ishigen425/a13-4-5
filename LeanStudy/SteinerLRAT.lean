import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
Run this with `lean --run` on a DIMACS file and its binary or text LRAT
certificate. The DIMACS input uses one zero-terminated clause per line,
as emitted by `steiner21_dihedral.py`. The checker used here is
`Std.Tactic.BVDecide.LRAT.check`, whose soundness is proved in Std.
-/

open Std.Sat Std.Tactic.BVDecide

def loadDimacs (path : System.FilePath) : IO (CNF Nat) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let ["p", "cnf", variables, clauses] := lines.head!.splitOn " "
    | throw (IO.userError "invalid DIMACS header")
  let some variables := variables.toNat? | throw (IO.userError "invalid variable count")
  let some clauses := clauses.toNat? | throw (IO.userError "invalid clause count")
  let mut formula := CNF.emptyWithCapacity clauses
  for line in lines.tail do
    if line.isEmpty then continue
    let tokens := line.splitOn " "
    if tokens.getLast? != some "0" then
      throw (IO.userError "expected one zero-terminated clause per line")
    let mut literals := #[]
    for token in tokens.dropLast do
      let some value := token.toInt? | throw (IO.userError "invalid DIMACS literal")
      if value == 0 || value.natAbs > variables then
        throw (IO.userError "literal outside bounds")
      literals := literals.push (value.natAbs - 1, decide (value > 0))
    formula := formula.add (.ofLiterals literals.toList)
  if formula.clauses.size != clauses then throw (IO.userError "clause count mismatch")
  return formula

def main : List String → IO Unit
  | [input, trace] => do
    let cnf ← loadDimacs input
    IO.println s!"Read {cnf.clauses.size} clauses"
    let proof ← LRAT.loadLRATProof trace
    IO.println s!"Read {proof.size} proof actions"
    unless LRAT.check proof cnf do
      throw (IO.userError "LRAT checker rejected certificate")
    IO.println "Lean standard library LRAT checker accepted the certificate"
  | _ => throw (IO.userError "expected CNF and LRAT paths")
