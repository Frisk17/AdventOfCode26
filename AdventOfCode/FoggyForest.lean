module

import Std.Data.HashMap
import Std.Data.HashSet

open Std

structure Matrix α (w : Nat) (h : Nat) where
  inner : Vector (Vector α w) h
deriving Repr

namespace Matrix

def get (mat : Matrix α w h) (x : Fin w) (y : Fin h) : α :=
  mat.inner[y][x]

def getRow (mat : Matrix α w h) (y : Fin h) : Vector α w :=
  mat.inner[y]

def getCol (mat : Matrix α w h) (x : Fin w) : Vector α h :=
  mat.inner.map (·[x])

def mapFinIdx (mat : Matrix α w h) (f :  Fin w → Fin h → α → β) : Matrix β w h :=
  {
    inner :=
      mat.inner.mapFinIdx
        (fun y row hy => row.mapFinIdx (fun x v hx => f ⟨ x, hx ⟩ ⟨ y, hy ⟩ v))
  }

def sum [Add α] [Zero α] (mat : Matrix α w h) : α := mat.inner.sum.sum

end Matrix

inductive Node where
  | ground
  | tree
deriving Repr, DecidableEq

def countSquaresAt (mat : Matrix Node w h) (x : Fin w) (y : Fin h) : Nat :=
  let row := mat.getRow y
  let indices := Array.finRange x |>.filter (fun i => row[i] == Node.tree)
  let gaps : Array (Fin (min (x + 1) (y + 1))) :=
    indices.filterMap
      (fun i : Fin x =>
        let g := (x : Nat) - (i : Nat)
        if _ : g ≤ y then
          some ⟨ g, by grind ⟩
        else
          none)
  let valid (g : Fin (min (x + 1) (y + 1))) : Bool :=
    let br := mat.get x y
    let tr := mat.get x ⟨ y - g, by grind ⟩
    let bl := mat.get ⟨ x - g, by grind ⟩ y
    let tl := mat.get ⟨ x - g, by grind ⟩ ⟨ y - g, by grind ⟩
    br == Node.tree ∧ tr == Node.tree ∧ bl == Node.tree ∧ tl == Node.tree
  gaps
    |>.filter valid
    |>.size

def countSquares (mat : Matrix Node w h) : Nat :=
  mat.mapFinIdx (fun x y _ => countSquaresAt mat x y) |>.sum

def Array.cprod (as : Array α) (bs : Array β) : Array (α × β) :=
  as.flatMap (fun a => bs.map (a, ·))

def dist (p0 p1 : Fin w × Fin h) : Nat :=
  ((p0.1 : Int) - (p1.1 : Int)) ^ 2 + ((p0.2 : Int) - (p1.2 : Int)) ^ 2 |>.toNat

def distanceTable (m : Matrix Node w h) :
    HashMap ((Fin w × Fin h) × Nat) (HashSet (Fin w × Fin h)) :=
  let coords :=
    Array.cprod (Array.finRange w) (Array.finRange h)
      |>.filter (fun (x, y) => m.get x y == Node.tree)
  let pairs := Array.cprod coords coords
  let table : HashMap ((Fin w × Fin h) × Nat) (HashSet (Fin w × Fin h)) :=
    Array.foldl
      (fun table (p0, p1) =>
        let d := dist p0 p1
        let ins {β : Type} [BEq β] [Hashable β] (p : β) (v : Option (HashSet β)) :
            Option (HashSet β) :=
          match v with
          | some v => some <| v.insert p
          | none => some {p}
        table
          |>.alter (p0, d) (ins p1)
          |>.alter (p1, d) (ins p0))
      ∅
      pairs
  table

def isSquare (p0 p1 p2 p3 : (Fin w × Fin h)) : Bool :=
  let d := dist p0 p1
  let a : Int × Int := ((p1.1 : Int) - (p0.1 : Int), (p1.2 : Int) - (p0.2 : Int))
  let b : Int × Int := ((p2.1 : Int) - (p0.1 : Int), (p2.2 : Int) - (p0.2 : Int))
  dist p2 p3 == d ∧
  dot a b = 0
  where
    dot (v w : Int × Int) :=
      v.1 * w.1 + v.2 * w.2

def Array.dedup [Hashable α] [BEq α] (xs : Array α) : Array α :=
  HashSet.ofArray xs |>.toArray

def countRotatedSquares (mat : Matrix Node w h) :=
  let coords :=
    Array.cprod (Array.finRange w) (Array.finRange h)
      |>.filter (fun (x, y) => mat.get x y == Node.tree)
  let pairs := Array.cprod coords coords |>.filter (fun (p, p') => p ≠ p')
  let table := distanceTable mat
  let candidates :=
    pairs
      |>.filterMap
        (fun (p0, p1) => do
          let d := dist p0 p1
          let p2s ← HashSet.toArray <$> table[(p0, d)]?
          let p3s ← HashSet.toArray <$> table[(p1, d)]?
          let p23s := Array.dedup <| Array.cprod p2s p3s
          return p23s.filterMap
            (fun (p2, p3) =>
              if p0 ≠ p3 ∧ p1 ≠ p2 ∧ isSquare p0 p1 p2 p3 then
                some <| (p0, p1, p2, p3)
              else
                none))
      |>.flatten
  candidates.size / 8

def parse (s : String) : Option (Σ w h, Matrix Node w h) :=
  let ls := s.lines.toArray
  if _ : ls.isEmpty then
    some ⟨ 0, 0, Matrix.mk #v[] ⟩
  else do
    let l := ls[0]'(by grind)
    let w := l.positions.length
    let xs : Array (Vector Node w) ← ls
      |>.mapM
        (fun line => do
          let ns ← line.chars.toArray |>.mapM fromChar
          if hns : ns.size = w then
            some <| Vector.mk ns hns
          else
            none)
    return ⟨ w, xs.size, { inner := xs.toVector } ⟩
  where
    fromChar (c : Char) : Option Node :=
      match c with
      | '#' => some Node.tree
      | '.' => some Node.ground
      | _ => none

namespace FoggyForest

open IO.FS in
public def run (filename : System.FilePath) : IO Unit := do
  let contents ← readFile filename
  match parse contents with
  | some ⟨ _, _, map ⟩ =>
    let n := countSquares map
    IO.println s!"there are {n} squares"
    IO.println s!"there are {countRotatedSquares map} rotated squares"
  | none =>
    IO.println "failed to parse"

end FoggyForest
