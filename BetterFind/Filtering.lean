import Lean
import BetterFind.Constraints
import BetterFind.Database

open Std

private def Lean.Expr.identifiers (e : Expr) (acc: HashSet Name) : HashSet Name :=
  e.foldConsts (init := acc) (fun name acc => acc.insert name)

namespace BetterFind

def exprMatchesIdentAndStringPatterns (spats: List String) (ipats : List Lean.Name) (n: Lean.Name) (e: Lean.Expr) := Id.run $ do
  let eIdents := e.identifiers .emptyWithCapacity
  if not $ ipats.all (fun name => eIdents.contains name) then
     return false
  spats.isEmpty || spats.any (fun name => Lean.FuzzyMatching.fuzzyMatch name n.toString)

end BetterFind
