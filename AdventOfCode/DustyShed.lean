module

import Std.Data.HashMap
import Init.System.IO

open Std

def counter [BEq α] [Hashable α] (xs : List α) : HashMap α Nat :=
  xs.foldl
    (fun m x => m.alter x (fun y => Option.map (· + 1) y <|> some 1))
    ∅

def mostCommon [BEq α] [Hashable α] (c : HashMap α Nat) : List (α × Nat) :=
  c.toList.mergeSort (le := fun x y => x.snd ≥ y.snd)

def parse {s : String} (p : s.Pos) :
    Option (List Nat × {p' : s.Pos // p ≤ p'}) :=
  let alt0 := do
    let (n, p') ← parseNat p
    let p'' ← parseNewline p'
    let (ns, p''') ← parse p''.val
    return (n :: ns, ⟨ p'''.val, by grind ⟩)
  let alt1 := some ([], ⟨ p, le_refl p ⟩)
  alt0 <|> alt1
  termination_by p
  decreasing_by grind
  where
    parseChar {s : String} (p : s.Pos) : Option (Char × {p' : s.Pos // p < p'}) :=
      if h : p.IsAtEnd then
        none
      else
        let p' := p.next h
        some (p.get h, ⟨ p', String.Pos.lt_next ⟩)
    parseDigits' {s : String} (p : s.Pos) (ds : String) :
        String × {p' : s.Pos // p ≤ p'} :=
      match _ : parseChar p with
      | .some (c, p') =>
        if c.isDigit then
          let (ds', p'') := parseDigits' p' (ds.push c)
          have hp' : p < p' := by grind
          (ds', ⟨ p''.val, by grind ⟩)
        else
          (ds, ⟨ p, le_refl p ⟩)
      | .none => (ds, ⟨ p, le_refl p ⟩)
      termination_by p
      decreasing_by
        grind
    parseDigits {s : String} (p : s.Pos) :
        Option (String × {p' : s.Pos // p < p'}) := do
      let (c, p') ← parseChar p
      let (ds, p'') := parseDigits' p' ""
      have hp' : p < p' := by grind
      return (String.singleton c ++ ds, ⟨ p''.val, by grind ⟩)
    parseNat {s : String} (p : s.Pos) : Option (Nat × {p' : s.Pos // p < p'}) := do
      let (ds, p') ← parseDigits p
      let n ← ds.toNat?
      return (n, p')
    parseNewline (p : s.Pos) : Option {p' : s.Pos // p < p'} := do
      let (c, p') ← parseChar p
      if c == '\n' then
        return p'
      else
        none

namespace DustyShed

open IO.FS in
public def run (filename : System.FilePath) : IO Unit := do
  let contents ← readFile filename
  match parse contents.startPos with
  | .some (ns, _) =>
    let ids := List.map (·.1) <| mostCommon <| counter ns
    let part1 := List.prod <| List.take 3 ids
    let part2 := List.prod <| List.take 3 ids.reverse
    IO.println s!"the product of 3 most common ids is {part1}"
    IO.println s!"the product of 3 least common ids is {part2}"
  | .none =>
    IO.println s!"failed to parse {contents}"

end DustyShed
