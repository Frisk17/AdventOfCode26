module

inductive Color where
  | red
  | orange
  | yellow
  | green
  | blue
  | violet
deriving Repr, BEq, DecidableEq

inductive Value where
  | var (n : Nat)
  | const (c : Color)
deriving Repr

instance : ToString Value where
  toString v := reprPrec v 0 |>.pretty

abbrev Env := Array (Option Color)
abbrev EnvM := StateM Env

namespace EnvM

def run (x : EnvM α) (env : Env) : α := x |>.run' env |>.run

def lookup (n : Nat) : EnvM (Option Color) := do
  let env ← get
  return env[n]!

def assign (n : Nat) (c : Color) : EnvM Unit := do
  let env ← get
  set <| env.set! n c

def new : EnvM Value := do
  let env ← get
  let n := env.size
  set <| env.push none
  return Value.var n

def unify (x y : Value) : EnvM Bool :=
  match x, y with
  | .const c0, .const c1 => return c0 == c1
  | .const c, .var x => do
    match (← lookup x) with
    | .some c' =>
      return c == c'
    | .none =>
      assign x c
      return true
  | .var _, .const _ => return true
  | .var x, .var y => do
    let cx ← lookup x
    let cy ← lookup y
    match cx, cy with
    | none, none => return true
    | none, some _ => return true
    | some cx, none =>
      assign y cx
      return true
    | some cx, some cy => return cx == cy

def unifySubarray (xs ys : Subarray Value) : EnvM Bool :=
  if _ : ys.size = 0 then
    return xs.size = 0
  else
    let xss := split xs ys.size
    xss.allM (fun xs => helper xs ys)
  where
    helper (xs ys : Subarray Value) : EnvM Bool :=
      if _ : xs.size = 0 ∨ ys.size = 0 then
        return true
      else do
        let x := xs[0]
        let y := ys[0]
        if (← unify x y) then
          helper (xs.drop 1) (ys.drop 1)
        else
          return false
      termination_by xs.size
    split xs n (hn : n ≠ 0 := by grind) := split' xs n hn #[]
    split'
      (xs : Subarray Value)
      (n : Nat)
      (hn : n ≠ 0 := by grind)
      (acc : Array (Subarray Value)) :
        Array (Subarray Value) :=
      if _ : xs.size = 0 then
        acc
      else
        split' (xs.drop n) n hn (acc.push <| xs.take n)
      termination_by xs.size

end EnvM

namespace Value

open Color in
def fromChar (c : Char) : Option (EnvM Value) :=
  match c with
  | 'r' => some <| return const red
  | 'o' => some <| return const orange
  | 'y' => some <| return const yellow
  | 'g' => some <| return const green
  | 'b' => some <| return const blue
  | 'v' => some <| return const violet
  | '?' => some <| do
    let x ← EnvM.new
    return x
  | _ => none

end Value

def Subarray.prefixes (xs : Subarray α) : Array (Subarray α) :=
  if xs.size = 0 then
    #[]
  else
    let xss := Subarray.prefixes xs[0...xs.size - 1]
    xss.push xs
  termination_by xs.size

def shortestRepeating (xs : Subarray Value) : EnvM (Subarray Value) := do
  let xss := Subarray.prefixes xs
  let env ← get
  let zs := xss.find? (fun ys => EnvM.unifySubarray xs ys |>.run' env) |>.get!
  return zs

def parse (s : String) : Option (Array (EnvM (Array Value))) :=
  let ls := s.lines
  ls
    |>.mapM
      (fun l =>
        l.chars.mapM Value.fromChar
          |>.toArray
          |>.map Array.toSubarray
          |>.map sequence)
    |>.toArray
  where
    sequence {α m} [Monad m] (xs : Subarray (m α)) : m (Array α) :=
      if _ : xs.size == 0 then
        return #[]
      else do
        let xs' ← sequence xs[0...xs.size - 1]
        let x ← xs[xs.size - 1]'(by grind)
        return (xs'.push x)
      termination_by xs.size
      decreasing_by grind

namespace PerilousPier
open IO.FS in
public def run (filename : System.FilePath) : IO Unit := do
  let contents ← readFile filename
  let barcodes := parse contents |>.get!
  let contents' := contents.lines
                    |>.toList
                    |>.map String.Slice.toString
                    |> String.join
  let barcode := (parse contents' |>.get!)[0]!
  let results :=
    barcodes.map
      (fun barcode =>
        (barcode.map Array.toSubarray) >>= shortestRepeating |>.run #[] |>.size)
  let result' :=
    ((barcode |>.map Array.toSubarray) >>= shortestRepeating)
      |> flip EnvM.run #[]
  IO.println s!"The total number of instructions required is {results.sum}"
  IO.println s!"The number of instructions required for the big one is {result'.size}"

end PerilousPier
