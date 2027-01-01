import Lean.Data.Json
import Philosophy.Agency.Continuations
import Philosophy.Epistemology.Knowledge.Choices

/-!
Emit the finite choices used in the two interactive studies.

Run `lake env lean --run Tools/StudyTables.lean` after building the library.
For the four verdicts see Choices.Correct. For the paths see
Continuations.mem_physical, mem_agential and endpoint_irrelevant.
-/

open Lean
open Philosophy.Epistemology.Knowledge.Choices
open Philosophy.Agency.List Philosophy.Agency.Continuations

private def switches (answer : Bool → Bool → Bool → Bool → Answers) : Json :=
  let bits := [false, true]
  toJson <| bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map fun d =>
      let v := answer a b c d
      Json.mkObj [("inputs", toJson [a,b,c,d]), ("checks", toJson [v.jtb,v.all,v.some,v.connected])]

private def number : Track → Nat
  | .h1 => 1 | .h2 => 2 | .h3 => 3 | .h4 => 4 | .h5 => 5 | .h6 => 6

private def cellNumber : Option Column → Option Nat
  | some .c1 => some 1 | some .c2 => some 2 | some .c3 => some 3
  | some .c4 => some 4 | some .c5 => some 5 | none => none

private def paths (f : Time → Track → List Track) : Json :=
  toJson <| [t1,t2,t3,t4,t5].map fun t => tracks.map fun h => (f t h).map number

def main : IO Unit := do
  let rows := tracks.map fun h => (recorded h).toArray.toList.map cellNumber
  let data := Json.mkObj [
    ("letter", switches letter), ("office", switches office),
    ("recorded", toJson rows), ("physical", paths physicalAt),
    ("agential", paths (agentialAt none))]
  IO.println data.compress
