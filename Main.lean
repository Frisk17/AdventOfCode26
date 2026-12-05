import AdventOfCode
import AdventOfCode.DustyShed
import AdventOfCode.FulminatingFarmland
import AdventOfCode.FoggyForest
import AdventOfCode.PerilousPier

def main : IO Unit := do
  DustyShed.run "input1.txt"
  FulminatingFarmland.run "input2.txt"
  FoggyForest.run "input3.txt"
  PerilousPier.run "input4.txt"
  RhythmicFactory.run "input5.txt"
