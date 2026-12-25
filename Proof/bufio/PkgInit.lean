/-
The package fact of `bufio` (`bufioInit`): `ErrBufferFull` holds its `errors.New("bufio: buffer full")` error, which
`ReadSlice` returns and `ReadLine` compares its error with (2026-12-25; until then `True`). No other variable's value is
needed: `Reader.Read`'s `panic(errNegativeRead)` is unreachable under the reader's contract. WAL leaf specs, 2026-11-13.
-/
module

public import GeneratedProof.bufio
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.io
public import Perennial.Proof.errors
public import Perennial.Proof.bytes
public import Perennial.Proof.strings
public import Proof.errors.NewVar

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace bufio

/-- The package's fact (see the file header). -/
def bufioInit : IProp GF :=
  EtcdGrove.errorsNewVar ErrBufferFull go!"bufio: buffer full"

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.bufio :=
  define_is_pkg_init bufioInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.bufio :=
  build_get_is_pkg_init_wf

theorem bufioInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.bufio ⊢ bufioInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.bufio

end bufio

end init

end Perennial
