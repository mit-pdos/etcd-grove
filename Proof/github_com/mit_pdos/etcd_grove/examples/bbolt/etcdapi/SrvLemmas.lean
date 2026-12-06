/-
Lean-first (no Rocq counterpart).

A defs module: the lemmas the proofs of `server.go`'s readers share (W3b). `wp_txStr`: Go's `string(s)`
of a slice the live transaction returned (`txBytes`, read through `txBytes_acc`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- `string(s)` of a slice the live transaction returned. -/
theorem wp_txStr [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (q : Qp) (T : bbolt.TxView) (s : GoSlice) (b : GoString) {from_ elem_type to : go.GoType}
    [from_ ↓u go.SliceType elem_type] [elem_type ↓u go.byte] [to ↓u go.string] :
    {{ bbolt.txBytes (GF := GF) tx γ s b ∗ bbolt.boltTx tx γ q T }}
      (App (Val (GoInstruction (Convert from_ to))) (Val #s))
    {{ RET #b; bbolt.boltTx tx γ q T }} := by
  iintro %Φ ⟨#Hb, Htx⟩ HΦ
  icases bbolt.txBytes_acc tx γ q T s b $$ [$Hb $Htx] with ⟨%dq, Hs, Hback⟩
  wp_apply wp_bytes_to_string s b dq $$ Hs as Hs
  iapply HΦ
  iapply Hback $$ Hs

end lemmas

end bbolt_etcdapi
end EtcdGrove
end Perennial
