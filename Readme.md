# BetterFind.lean -  a better find tactic for lean

This is a work in progress tactic for Lean, based on mathlib's find tactic that provides more functionalities closer to Rocq.

## Features

1. Recreates `#find` -- Running `bfind <pattern>` does the same thing as the `#find` you're used to.

```lean
theorem myThm x: 1 + x = x + 1 := by
      bfind (?x + _ = _)  
/--
Messages here:
Std.HashMap.getElem_insertManyIfNewUnit_list: ...
Nat.add_comm: ...
String.set_next_add.foo: ..
...
--/
```

2. Adds support for filtering results, by Ident -- `bfind <pattern> : <ident>` filters generated results to only those that contain the ident

```lean
theorem myThm x: 1 + x = x + 1 := by
      bfind (?x + _ = _) : Nat -- only those involving Nats
/--
Messages here:
Std.HashMap.getElem_insertManyIfNewUnit_list: ...
Nat.add_comm: ...
String.set_next_add.foo: ..
...
--/
```

3. Adds support for filtering results, by fuzzy match

```lean
searching for [.ident Nat]
theorem myThm x: 1 + x = x + 1 := by
      bfind (?x + _ = _) : "comm" -- only lemmas whose name fuzzy matches comm (commutativity?)
/--
searching for ["comm"]
Nat.add_comm: ...
Lean.Grind.AddCommMonoid.add_comm: ...
Int.add_right_comm: ...
Lean.Grind.Fin.add_comm: ...
Lean.Grind.AddCommMonoid.add_left_comm: ...
--/
```

4. Combining constraints -- these constraints can be arbitrarily combined

```lean
theorem myThm x: 1 + x = x + 1 := by
      bfind (?x + _ = _) : "comm" Nat -- only lemmas whose name fuzzy matches comm and involve Nats (commutativity?)
/--
Nat.add_comm: ...
Lean.Grind.Fin.add_comm:  ...
Nat.add_right_comm: ...
Nat.add_left_comm:  ...
BitVec.sub_add_comm: ...
--/
```



5. No mathlib dependency


## Todo

I'm still working on the pattern matching so that we can have the same kind of patterns applying to subterms.
