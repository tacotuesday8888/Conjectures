module

public import Init.Data.Nat.Bitwise.Basic
public meta import Lean.Elab.Term

/-! Certificate data for the nine periods beginning with five. The elaborator reads
little-endian records consisting of an eight-byte state and five four-byte destinations.
It returns an ordinary tree of natural-number literals. All facts about the records
are proved separately by reducing Lean definitions on this tree. -/

@[expose] public section

namespace Conjectures.Pinwheel.FiveObstruction

namespace Blocks

def leaf (bits : Nat) (_ : Nat) : Nat := bits

def split (firstRight : Nat) (left right : Nat → Nat) (index : Nat) : Nat :=
  bif Nat.ble firstRight index then right index else left index

end Blocks

open Lean Elab Term in
private meta def readLittle (bytes : ByteArray) (off length : Nat) : Nat := Id.run do
  let mut value := 0
  for k in [:length] do
    value := Nat.lor value (Nat.shiftLeft (bytes.get! (off + k)).toNat (8 * k))
  return value

structure Certificate where
  rows : Nat
  blocks : Nat → Nat

open Lean Elab Term in
private meta def makeTree (leaves : Array Expr) (start length : Nat) : Expr := Id.run do
  if _h : length ≤ 1 then
    return leaves[start]!
  else
    let half := length / 2
    let l := makeTree leaves start half
    let r := makeTree leaves (start + half) (length - half)
    return mkApp3 (mkConst ``Blocks.split) (mkRawNatLit (start + half)) l r
termination_by length
decreasing_by all_goals omega

open Lean Elab Term in
local elab "pinwheel_five_certificate%" : term => do
  let source := System.FilePath.mk (← readThe Core.Context).fileName
  let some dir := source.parent | throwError "cannot find the certificate directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "certificates" / "pinwheel-five.bin")
  let rows := bytes.size / 28
  unless rows > 0 && bytes.size % 28 == 0 && rows < 2^20 do
    throwError "invalid certificate length"
  let mut leaves := #[]
  for block in [:(rows + 63) / 64] do
    let start := block * 64
    let mut bits := 0
    for k in [:min 64 (rows - start)] do
      let off := 28 * (start + k)
      let state := readLittle bytes off 8
      unless state < 2^36 do throwError "non-36-bit state in row {start + k}"
      let mut row := state
      for c in [:5] do
        let dest := readLittle bytes (off + 8 + 4 * c) 4
        unless dest ≤ rows do throwError "destination outside table in row {start + k}"
        row := Nat.lor row (Nat.shiftLeft dest (36 + 20 * c))
      bits := Nat.lor bits (Nat.shiftLeft row (136 * k))
    leaves := leaves.push (mkApp (mkConst ``Blocks.leaf) (mkRawNatLit bits))
  return mkApp2 (mkConst ``Certificate.mk) (mkRawNatLit rows) (makeTree leaves 0 leaves.size)

noncomputable section

def certificate : Certificate := pinwheel_five_certificate%

def tableSize : Nat := certificate.rows

/-- Each packed row has a 36-bit state followed by five 20-bit destinations. -/
def rowAt (i : Nat) : Nat :=
  Nat.land
    (Nat.shiftRight (certificate.blocks (i / 64)) (136 * (i % 64)))
    (2^136 - 1)

def stateFromRow (row : Nat) : Nat := Nat.land row (2^36 - 1)

def destFromRow (row c : Nat) : Nat :=
  Nat.land (Nat.shiftRight row (36 + 20 * c)) (2^20 - 1)

def stateAt (i : Nat) : Nat := stateFromRow (rowAt i)

def destAt (i c : Nat) : Nat := destFromRow (rowAt i) c

end

end Conjectures.Pinwheel.FiveObstruction
