import Lean
import Lean.Elab.Command
open Lean Meta

instance : KVMap.Value (Array Name) where
   toDataValue := fun v => v.toList |>.toJson |>.pretty
   ofDataValue? := fun v => Lean.Json.parse v.str |>.toOption |>.bind (fun v => FromJson.fromJson? v |>.toOption)

/-
    Option to specify a list of names to hide from `#find` results.
    Usage: `set_option betterFind.hiddenNames ["Nat.add", "Nat.mul"]`
-/
register_option betterFind.hiddenNames : Array Name :=  {
    defValue := #[]
    descr := "Names to hide from bfind results."
}


register_option betterFind.maxResults : Nat :=  {
    defValue := 10
    descr := "Maximum number of results to return from bfind."
}

