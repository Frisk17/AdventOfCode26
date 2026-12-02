module

inductive Color where
  | red
  | orange
  | yellow
  | green
  | blue
  | violet
deriving Repr, DecidableEq

namespace Color

def fromChar (c : Char) : Option Color :=
  match c with
  | 'r' => some red
  | 'o' => some orange
  | 'y' => some yellow
  | 'g' => some green
  | 'b' => some blue
  | 'v' => some violet
  | _ => none

def toIdx (c : Color) : Fin 6 :=
  match c with
  | red => 0
  | orange => 1
  | yellow => 2
  | green => 3
  | blue => 4
  | violet => 5

def value c :=
  match c with
  | red => 0
  | violet => 1
  | blue => 2
  | green => 3
  | yellow => 4
  | orange => 5

instance instLE : LE Color where
  le c0 c1 := value c0 ≤ value c1

instance (c0 c1 : Color) : Decidable (c0 ≤ c1) :=
  ⟨ value c0 ≤ value c1, by exact Decidable.reflects_decide (c0.value ≤ c1.value) ⟩

end Color

abbrev Program := List Color

def step (pos : Nat) (c : Color) : Nat :=
  let x := ⟨ pos % 6, by grind ⟩
  let y := c.toIdx
  let distance : Nat := if x = y then 6 else (y - x : Fin 6)
  pos + distance

def eval (p : Program) : Nat :=
  evalAux 0 p
  where
    evalAux (pos : Nat) (p : Program) :=
      match p with
      | [] => pos
      | c :: p' =>
        let pos' := step pos c
        evalAux pos' p'

def parse (s : String) : Option Program :=
  s |>.toList
    |>.filter Char.isAlpha
    |>.mapM Color.fromChar

namespace FulminatingFarmland

open IO.FS in
public def run (filename : System.FilePath) : IO Unit := do
  let contents ← readFile filename
  match parse contents with
  | .some p =>
    let total := eval p
    IO.println s!"travelled {total} units"
    let maxTotal := eval <| List.mergeSort p
    IO.println s!"maximum possible {maxTotal} units"
  | .none =>
    IO.println "failed to parse file"

end FulminatingFarmland
