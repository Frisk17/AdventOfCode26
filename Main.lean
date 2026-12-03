import AdventOfCode
import AdventOfCode.DustyShed
import AdventOfCode.FulminatingFarmland
import AdventOfCode.FoggyForest

def main : IO Unit := do
  DustyShed.run "input1.txt"
  FulminatingFarmland.run "input2.txt"
  FoggyForest.run "test.txt"
