/-
The vocabulary of the specs of `encoding/csv`'s writer (`Spec/encoding/csv/`), for what pflag's `writeAsCSV` runs of it: one record of at
most one field. `csv.ownWriter w wi J Ew sent pend err`: a `*csv.Writer` as `NewWriter` makes it (fields separated by `,`, lines ended by
`\n`), over the writer `wi` (`io.streamWriterOk`); `sent` has gone to `wi`, `pend` is buffered, `err` is the error kept by its
`*bufio.Writer` (`nil` while healthy).
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.encoding.csv.Base
public import Proof.bufio.Own

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **The scope of `Write`'s spec**: a record of at most one field, whose text fits in `room` bytes even if the field is quoted and each
of its bytes doubled (two quotes and the end of the line besides). -/
def csv.fits (record : List GoString) (room : Nat) : Prop :=
  record.length ≤ 1 ∧ ∀ field ∈ record, 2 * field.length + 3 ≤ room

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
def csv.ownWriter (w : Loc) (wi : GoInterfaceOk) (J : List w8 → IProp GF) (Ew : GoInterface → IProp GF) (sent pend : List w8)
    (err : GoInterface) : IProp GF :=
  iprop(∃ bw : Loc, w ↦ _root_.Perennial.encoding.csv.Writer.mk (W32 44) false bw ∗ bufio.ownBufWriter bw wi J (fun _ => iprop(True)) Ew 4096 sent pend err)

/-- What the writer has sent, given back when the writer is no longer used. -/
theorem csv.ownWriter_sent (w : Loc) (wi : GoInterfaceOk) (J : List w8 → IProp GF) (Ew : GoInterface → IProp GF) (sent pend : List w8)
    (err : GoInterface) : csv.ownWriter w wi J Ew sent pend err ⊢ J sent := by
  unfold csv.ownWriter bufio.ownBufWriter
  iintro ⟨%bw, -, -, -, HJ, -⟩
  iexact HJ

end defs

end EtcdGrove
end Perennial
