import Lean

namespace BetterFind.Expr

open Lean
open Lean.Meta

partial def forIn {M B} [Monad M] [MonadControlT MetaM M] [MonadLiftT MetaM M] (e : Expr) (acc : B) (f : Expr → B → M (ForInStep B)) : M B := do
  let acc ← f e acc
  match acc with
  | .done acc => return acc
  | .yield acc =>
    match e with
    | .app fExp argExp =>
      let acc ← forIn fExp acc f
      forIn argExp acc f
    | .letE _ ty v body _ =>
      let acc ← forIn ty acc f
      -- let acc ← forIn v acc f
      let body := body.instantiate1 v
      let acc ← forIn body acc f
      return acc
    | .mdata _ expr =>  
       forIn expr acc f
    | .proj _ _ expr =>
       forIn expr acc f
    | .lam _ ty _ _ =>
      let acc ← forIn ty acc f
      let (_cParams, _, cTy) <- lambdaMetaTelescope e
      let mut macc := acc
      -- for param in cParams do
      --    let nacc <- forIn param macc f
      --    macc := nacc
      let nacc ← forIn cTy macc f
      macc := nacc
      return macc
    | .forallE _ ty _ _ =>
      let acc <- forIn ty acc f
      let (cParams, _, cTy) <- forallMetaTelescopeReducing e
      let mut macc := acc
      for param in cParams do
         let nacc <- forIn param macc f
         macc := nacc
      let nacc ← forIn cTy macc f
      macc := nacc
      return macc
    | .const _ _ => return acc
    | .sort _ => return acc
    | .fvar _ => return acc
    | .bvar _ => return acc
    | .mvar _ => return acc
    | .lit _ => return acc

structure Subterms where expr : Lean.Expr 

end BetterFind.Expr

instance [Monad M] [MonadControlT Lean.MetaM M] [MonadLiftT Lean.MetaM M] : ForIn M BetterFind.Expr.Subterms Lean.Expr where
  forIn := fun e acc f => BetterFind.Expr.forIn e.expr acc f
def Lean.Expr.subterms: Lean.Expr -> BetterFind.Expr.Subterms := fun e => .mk e

-- open Lean Elab
-- syntax  "#subterms" term : command
-- elab "#subterms " t:term  : command => do
--   let t <- Command.liftTermElabM $ Term.elabTerm t .none
--   Command.liftTermElabM $
--     for subterm in t.subterms do
--        logInfo s!"subterm {subterm}"
--   pure ()
-- #subterms (forall x, x + 1 = x)

