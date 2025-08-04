import Lean
import BetterFind.Syntax
import BetterFind.Options
import BetterFind.Constraints
import BetterFind.Database
import BetterFind.Search
import BetterFind.Filtering




elab "bfind " t:term  : tactic => open Lean.Elab in do
    -- vanilla search
    let t ← Term.elabTerm t none
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    BetterFind.findTypeBase t 30 (fun n cty => do Lean.logInfo s!"{n}: {cty}";  pure .true)



elab "bfind " t:term ":" constraints:term : tactic => open Lean.Elab in do
   let t <- Term.elabTerm t none
   let constraints <- BetterFind.extractConstraints constraints
   let opts ← Lean.MonadOptions.getOptions
   let maxResults := betterFind.maxResults.get opts
   dbg_trace "searching for {constraints}"
   let (idents, strs, pats) := BetterFind.splitConstraints constraints
      match t.isMVar with
   | .false =>
     -- t is not an MVar, do the default search but filter results
     Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
     BetterFind.findTypeBase t maxResults fun n cty => do
        -- check if strings and idents match 
        if not $ BetterFind.exprMatchesIdentAndStringPatterns strs idents n cty then
          -- dbg_trace "{cty} did not match {strs}"
          return .false
        -- check if pats match
        if not pats.isEmpty && (not $ <- BetterFind.exprMatchesPatterns (t :: pats) cty) then
           return .false
        -- if both match, baby we're hot 2 go!!
        Lean.logInfo s!"{n}: {cty}"
        pure .true
   | .true =>
     -- if t is an MVar, then our head pattern was _; now we're going
     -- use user provided strings to search and then filter by pats
     let thmIdents <-
        if not idents.isEmpty
        then BetterFind.collectMatchingTheoremsFromIdents idents
        else if not strs.isEmpty
        then BetterFind.collectMatchingTheoremsFromSearchPatterns strs
        else BetterFind.collectMatchingTheoremsFromPats pats
     dbg_trace "found {thmIdents.length} thms"
     let env <- Lean.MonadEnv.getEnv
     let mut numFound := 0
     for ident in thmIdents do
        let thm := env.find? ident
        if thm.isNone then continue
        let thm := thm.get!
        let thmTy := thm.instantiateTypeLevelParams (<- Lean.Meta.mkFreshLevelMVars thm.numLevelParams)
        -- check if idents matches
        if not $ BetterFind.exprMatchesIdentAndStringPatterns [] idents ident thmTy then
           continue
        if not pats.isEmpty && (not $ <- BetterFind.exprMatchesPatterns pats thmTy) then
           continue

        numFound := numFound + 1
        if numFound > maxResults then
          Lean.logInfo "maximum search results exceeded"
          break

        -- check if pats match
        Lean.logInfo s!"{ident}: {thm.type}"
       
     pure ()


theorem ex x: 1 + x = x + 1 := by
      bfind (?x + _ = _)  : "assoc" Nat 
