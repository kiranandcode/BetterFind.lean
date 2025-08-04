import Lean
import Lean.HeadIndex
import Lean.Elab.Command
open Lean.Parser


syntax "bfind" term ( ":" lineEq term)?  : tactic
/-
   `bfind t:term` operates like lean's `#find t:term`

   `bfind t:term : ops*` operates as Rocq's `Search`.

    In Rocq, the first pattern matches the head of the theorem, the
    remaining are patterns that should match subterms.

-/
