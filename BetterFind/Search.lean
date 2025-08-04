import Lean.HeadIndex
import Lean.Elab.Command

import BetterFind.Options
import BetterFind.Database
import BetterFind.Constraints
import BetterFind.Expr

open Lean Meta Elab

private def Lean.Expr.identifiers (e : Expr) (acc: Std.HashSet Name) : Std.HashSet Name :=
  e.foldConsts (init := acc) (fun name acc => acc.insert name)

namespace BetterFind

abbrev SearchAlgorithm :=
  forall
    (_maxResults: Nat)
    (_display: Name -> Expr -> TermElabM Bool),
    TermElabM Unit


/-
  Taken from `#find` implementation. Copyright to the lean devs I guess.

  `matchHyps patHyps _ hyps`

  Given the list of hypothesis of `patHyps` from a pattern and `hyps`
  from a theorem determines if each of the pattern hypotheses match at
  least one of the hyps of the theorem.
  
-/

private partial def matchHyps : List Expr → List Expr → List Expr → MetaM Bool
  | p::ps, oldHyps, h::newHyps => do
    let pt ← inferType p
    let t ← inferType h
    if (← isDefEq pt t) then
      matchHyps ps [] (oldHyps ++ newHyps)
    else
      matchHyps (p::ps) (h::oldHyps) newHyps
  | [], _, _    => pure true
  | _::_, _, [] => pure false


def isPatEq (pat: Lean.Expr) (expr: Lean.Expr) : TermElabM Bool := do
   let ety <- inferType expr
   return if <- isDefEq pat ety
        then true
        else false

def patMatchesExpr (pat: Lean.Expr) (expr: Lean.Expr) : TermElabM Bool := do
   if <- isPatEq pat expr then
     return true
   for subterm in expr.subterms do
      if <- isPatEq pat subterm then
         return true
   return false

def exprMatchesPatterns (pats: List Lean.Expr) (expr : Lean.Expr) : TermElabM Bool := do
  let pats <- pats.mapM instantiateMVars
  let pats <- pats.mapM fun ty => abstractMVars ty
  forallTelescopeReducing expr fun cParams cTy' => do
     for pat in pats do
        let pat := pat.expr.instantiateLevelParamsArray pat.paramNames (<- mkFreshLevelMVars pat.numMVars).toArray
        if let .some _ <- cParams.findM? (patMatchesExpr pat) then
           continue
        if <- patMatchesExpr pat cTy' then
           continue

        return false
     return true


-- Copied from Lean #find implementation
-- head terms must match and hypotheses in pattern must match in some order
--
-- i.e (_ + _ = _ -> _ = _) would find theorems whose conclusion is an
-- equality, and that at least one hypothesis is of the form `_ + _ =
-- _`
def findTypeBase (t : Expr) : SearchAlgorithm := fun maxResults display => withReducible do
  -- instantiate mvars; not sure exactly why
  let t ← instantiateMVars t
  -- extract head index
  let head := (← forallMetaTelescopeReducing t).2.2.toHeadIndex
  -- convert (?m1 + ?m2) into (fun (m1 m2 : Nat) => m1 + m2)
  let pat ← abstractMVars t

  let env ← getEnv
  let mut numFound := 0

  -- find names that match the head of this search pattern
  for n in (← Database.findDeclsPerHead.get).getD head #[] do
    -- for each name, look it up in the env
    let c := env.find? n |>.get!
    -- instantiate the type-level parameters
    let cTy := c.instantiateTypeLevelParams (← mkFreshLevelMVars c.numLevelParams)
    --
    let found ← forallTelescopeReducing cTy fun cParams cTy' ↦ do
      -- instantiate the pattern
      let pat := pat.expr.instantiateLevelParamsArray pat.paramNames
        (← mkFreshLevelMVars pat.numMVars).toArray
      let (_, _, pat) ← lambdaMetaTelescope pat
      let (patParams, _, pat) ← forallMetaTelescopeReducing pat
      -- check the pattern can be def equal to the ty

      isDefEq cTy' pat <&&> matchHyps patParams.toList [] cParams.toList
    if found then
      if numFound > maxResults then
        logInfo m!"maximum number of search results reached"
        break
      if (<- display n cTy) then
         numFound := numFound + 1


def collectMatchingTheoremsFromIdents (pats: List Lean.Name) : Lean.Elab.Tactic.TacticM (List Lean.Name) := do
   let mut result := Option.none
   let db <- BetterFind.Database.findDeclsPerIdents.get
   for pat in pats do
     let matchingIdents := db.get? pat
     if matchingIdents.isNone then
       logWarning s!"search referenced ident {pat} unused in all theorems in the database"
       continue
     let matchingIdents := matchingIdents.get!
     if let .some oldResult := result then
       result := .some $ matchingIdents.fold (init:=.empty) (fun acc ident => if oldResult.contains ident then acc.insert ident else acc)
     else
       result := .some matchingIdents
   return result.map Lean.SSet.toList |>.getD []

/-
  Given a list of strings, returns all theorems that contain idents fuzzily matching the list of strings
-/
def collectMatchingTheoremsFromSearchPatterns (pats: List String) : Lean.Elab.Tactic.TacticM (List Lean.Name) := do
   let mut result := #[]
   let env <- getEnv
   for (name, _) in env.constants do
     let nameStr := name.toString  
     if pats.any (fun pat => Lean.FuzzyMatching.fuzzyMatch pat nameStr) then
        result := result.push name
   return result.toList


/- in the case where the user has only provided patterns, we collect
 all idents that occur in them, find theorems that use them, and
 take the union -/
def collectMatchingTheoremsFromPats (pats: List Lean.Expr) : Lean.Elab.Tactic.TacticM (List Lean.Name) := do
   let pats := pats.foldl (init:=Std.HashSet.emptyWithCapacity) (fun acc pat => pat.identifiers acc)
   let mut result := Std.HashSet.emptyWithCapacity
   let db <- BetterFind.Database.findDeclsPerIdents.get
   for pat in pats do
      result := result.insertMany (db.get? pat |>.map (·.toList) |>.getD [])
   pure result.toList

   -- let env <- getEnv
   -- for (name, _) in env.constants do
   --   let nameStr := name.toString  
   --   if pats.any (fun pat => Lean.FuzzyMatching.fuzzyMatch pat nameStr) then
   --      result := result.push name
   -- return result.toList

