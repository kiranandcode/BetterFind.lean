import Lean
import Lean.Elab.Command
import Batteries.Util.Cache

import BetterFind.Denylist

open Lean Std Lean.Meta Lean.Elab


private def Lean.Expr.identifiers (e : Expr) (acc: HashSet Name) : HashSet Name :=
  e.foldConsts (init := acc) (fun name acc => acc.insert name)

namespace BetterFind.Database
open Batteries.Tactic

initialize findDeclsPerIdents : DeclCache (Std.HashMap Name (SSet Name)) ←
  DeclCache.mk "#bfind: init decl cache" failure {} fun _ c headMap ↦ do
    if (← BetterFind.Denylist.isHidden c.name) then
      return headMap
    let (_, _, ty) ← forallMetaTelescopeReducing c.type
    let idents := ty.identifiers Std.HashSet.emptyWithCapacity
    pure <|
       idents.fold (init:=headMap) fun headMap name =>
          headMap.insert name (headMap.getD name Inhabited.default |>.insert c.name)

initialize findDeclsPerHead : DeclCache (Std.HashMap HeadIndex (Array Name)) ←
  DeclCache.mk "#bfind: init cache" failure {} fun _ c headMap ↦ do
    if (← BetterFind.Denylist.isHidden c.name) then
      return headMap
    -- TODO: this should perhaps use `forallTelescopeReducing` instead,
    -- to avoid leaking metavariables.
    let (_, _, ty) ← forallMetaTelescopeReducing c.type
    let head := ty.toHeadIndex
    pure <| headMap.insert head (headMap.getD head #[] |>.push c.name)

end BetterFind.Database
