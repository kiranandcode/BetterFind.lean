import Lean
import BetterFind.Options

open Lean Meta


namespace BetterFind.Denylist

private def isHiddenByUser (declName : Name) : MetaM Bool := do
    let opts ← getOptions
    let hidden := betterFind.hiddenNames.get opts
    pure <| hidden.contains declName

-- from Lean.Server.Completion
def isHidden (declName : Name) : MetaM Bool := do
  let env ← getEnv
  pure <| declName.isInternal
   || isAuxRecursor env declName
   || isNoConfusion env declName
  <||> isRec declName
  <||> isMatcher declName
  <||> isHiddenByUser declName

namespace BetterFind.Denylist
