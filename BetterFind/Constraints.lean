import Lean


namespace BetterFind

inductive Constraint where
| str (s: String)
| ident (n: Lean.Name)
| pat (e: Lean.Expr)
deriving BEq, Hashable, Repr

instance : ToString Constraint where
  toString : Constraint -> String
  | .str s => s!"\"{s}\""
  | .ident i => s!".ident {i}"
  | .pat p => s!".pat {p}"


def extractConstraints : Lean.TSyntax `term -> Lean.Elab.Tactic.TacticM (List Constraint)
| `(term| $hd:term $args:term*) => do
   let args := args.toList.cons hd
   args.mapM extractConstraint
| t =>  ([·]) <$> extractConstraint t 
where extractConstraint : Lean.TSyntax `term -> Lean.Elab.Tactic.TacticM Constraint := fun stx => match stx with
| `(term| $s:str) => pure (.str s.getString) 
| `(term| $n:name) => pure (.ident n.getName)
| `(term| $id:ident) => do
  let id := id.getId
  let tys <- Lean.resolveGlobalName id
  if let (id, _) :: _ := tys then
    pure (.ident id)
  else
    Lean.logWarningAt stx s!"{id} did not resolve to a known ident, treating as a search pattern"
    pure (.str id.toString)
| `(term| $t:term ) => do
   let t <- Lean.Elab.Term.elabTerm t none
   pure (.pat t)

def splitConstraints : List Constraint -> (List Lean.Name × List String × List Lean.Expr) := fun ls => Id.run $ do
  let mut idents := #[]
  let mut strings := #[]
  let mut pats := #[]
  for pat in ls do
    match pat with
    | .str s => strings := strings.push s 
    | .pat p => pats := pats.push p
    | .ident i => idents := idents.push i
  return (idents.toList, strings.toList, pats.toList)

end BetterFind
