module

import Std.Data.TreeSet
import Std.Data.HashSet

open Std

inductive Instruction where
  | append (n : Nat)
  | mul (n : Nat)
  | div (n : Nat)
  | subst (m n : Nat)
  | oct
  | bksp
deriving Repr, DecidableEq, Ord

def step (i : Instruction) (s : Nat) : Nat :=
  match i with
  | .append n =>
    let a := n.repr.length
    (10 ^ a) * s + n
  | .mul n => s * n
  | .div n => s / n
  | .subst m n =>
    let s' := s.repr
    let m' := m.repr
    let n' := n.repr
    s'.replace m' n' |>.toNat!
  | .oct => toOctal s
  | .bksp => s / 10
  where
    toOctal (n : Nat) : Nat :=
      if _ : n = 0 then
        0
      else
        let d := n % 8
        let n' := n / 8
        10 * toOctal n' + d

def step' (i : Instruction) (s : Nat) : Nat :=
  let s' := step i s
  if s'.repr.length ≤ 4 then s' else s

def accessibleFrom (is : List Instruction) (k : Nat) (s : Nat) : TreeSet Nat :=
  match k with
  | 0 => {s}
  | k + 1 =>
    is
      |>.map (fun i => accessibleFrom is k (step i s))
      |>.foldl TreeSet.union {s}

partial def accessibleFrom' (is : List Instruction) (s : Nat) : Nat :=
  helper is s |>.run ∅ |>.run |>.snd |>.toArray |>.sum
  where
    helper (is : List Instruction) (s : Nat) : StateM (HashSet Nat) Unit := do
      for i in is do
        let table ← get
        let s' := step' i s
        if ¬table.contains s' then
          set <| table.insert s'
          helper is s'

open Instruction in
def parse (s : String) : Option (List Instruction) := do
  let (is, _) ← parseIList s.startPos
  return is
  where
    lookahead {s : String} (p : s.Pos) (k : Nat) : Option String :=
      let rec helper (p : s.Pos) (k : Nat) (acc : String) : Option String :=
        match k with
        | 0 => some acc
        | k + 1 => do
          let c ← p.get?
          let p ← p.next?
          helper p k (acc.push c)
      helper p k ""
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
    parseChar' {s : String} (p : s.Pos) (c : Char) : Option {p' : s.Pos // p < p'} := do
      let (c', p') ← parseChar p
      if c' == c then
        return p'
      else
        none
    parseNewline {s : String} (p : s.Pos) : Option {p' : s.Pos // p < p'} := do
      let (c, p') ← parseChar p
      if c == '\n' then
        return p'
      else
        none
    parseMul {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      let p ← parseChar' p '['
      let p ← parseChar' p.val '*'
      let (n, p) ← parseNat p.val
      let p ← parseChar' p.val ']'
      return (mul n, ⟨ p, by grind ⟩)
    parseDiv {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      let p ← parseChar' p '['
      let p ← parseChar' p.val '/'
      let (n, p) ← parseNat p.val
      let p ← parseChar' p.val ']'
      return (div n, ⟨ p, by grind ⟩)
    parseOct {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      let p ← parseChar' p '['
      let p ← parseChar' p.val 'o'
      let p ← parseChar' p.val 'c'
      let p ← parseChar' p.val 't'
      let p ← parseChar' p.val ']'
      return (oct, ⟨ p, by grind ⟩)
    parseBksp {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      let p ← parseChar' p '['
      let p ← parseChar' p.val 'b'
      let p ← parseChar' p.val 'k'
      let p ← parseChar' p.val 's'
      let p ← parseChar' p.val 'p'
      let p ← parseChar' p.val ']'
      return (bksp, ⟨ p, by grind ⟩)
    parseAppend {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      let p ← parseChar' p '['
      let (n, p) ← parseNat p.val
      let p ← parseChar' p.val ']'
      return (append n, ⟨ p, by grind ⟩)
    parseSubst {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      let p ← parseChar' p '['
      let (m, p) ← parseNat p.val
      let p ← parseChar' p.val '-'
      let p ← parseChar' p.val '>'
      let (n, p) ← parseNat p.val
      let p ← parseChar' p.val ']'
      return (subst m n, ⟨ p, by grind ⟩)
    parseInstruction {s : String} (p : s.Pos) :
        Option (Instruction × {p' : s.Pos // p < p'}) := do
      match (← lookahead p 2).toList with
      | ['[', '*'] => parseMul p
      | ['[', '/'] => parseDiv p
      | ['[', 'o'] => parseOct p
      | ['[', 'b'] => parseBksp p
      | ['[', _] => parseAppend p <|> parseSubst p
      | _ => none
    parseIList' {s : String} (p : s.Pos) :
        Option (List Instruction × {p' : s.Pos // p ≤ p'}) := (do
      let p ← parseChar' p ' '
      let (i, p) ← parseInstruction p.val
      let (is, p) ← parseIList' p.val
      return (i :: is, ⟨ p, by grind ⟩)) <|> (return ([], ⟨ p, le_refl p ⟩))
      termination_by p
      decreasing_by grind
    parseIList {s : String} (p : s.Pos) :
        Option (List Instruction × {p' : s.Pos // p < p'}) := do
      let (i, p) ← parseInstruction p
      let (is, p) ← parseIList' p.val
      return (i :: is, ⟨ p, by grind ⟩)

namespace RhythmicFactory

open IO.FS in
public def run (filename : String) : IO Unit := do
  let contents ← readFile filename
  match parse contents with
  | some is =>
    let result := accessibleFrom is 3 0 |>.toList |>.sum
    IO.println s!"sum of all reachable values is {result}"
    let result' := accessibleFrom' is 0
    IO.println s!"sum of all reaachable values in any no of steps {result'}"
  | none => IO.println "failed to parse"

end RhythmicFactory
