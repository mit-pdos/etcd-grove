/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.EndDue

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnWrite__Changes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.storeTxnWrite.Changes.wp_proofDue (D : Option (IProp GF)) :
    mvcc.storeTxnWrite.Changes.specDue (GF := GF) (hG := hG) D := by
  intro trace tw s γ ilog pend crev Z ld
  wp_start as Htw
  iunfold mvcc.storeTxnWriteIsDue at Htw
  iNamed Htw
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hchs
  iapply HΦ
  iframe Hchs Hkvs
  isplitl []
  · ipureintro; exact Hps
  iunfold mvcc.storeTxnWriteCoreDue
  iexists ti, bt, Locked, ntok, Pw, fw, Dep
  simp only [named, mvcc.idxWriterB_false]
  iframe Htoks Htok Htw Hcap Hlocked Hw Hclog Hcur Hbv Hwv HY Htko Hmu HrevMu Hti Hrt Hcres Hlrd
  iframe #
  ipureintro; exact ⟨Hbudget, ⟨Hps, Hlen⟩, Hne, Hsh, Htrnn, Hcrev⟩

theorem mvcc.storeTxnWrite.Changes.wp_proof :
    mvcc.storeTxnWrite.Changes.spec (GF := GF) (hG := hG) :=
  mvcc.storeTxnWrite.Changes.wp_proofDue none
end proof

end EtcdGrove
end Perennial
