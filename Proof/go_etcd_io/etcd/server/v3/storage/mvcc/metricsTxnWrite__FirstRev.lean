/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.metricsTxnWrite__FirstRev
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnCommon__FirstRev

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

theorem mvcc.metricsTxnWrite.FirstRev.wp_proof
    (hRev : mvcc.storeTxnCommon.FirstRev.spec (GF := GF) (hG := hG)) :
    mvcc.metricsTxnWrite.FirstRev.spec (GF := GF) (hG := hG) := by
  intro trace mw s γ log rev crev Z Tr
  wp_start as Htx
  iunfold mvcc.isTxnReadT at Htx
  iNamed Htx
  ihave #HtrT := Htr
  iunfold mvcc.storeTxnReadIs at HtrT
  iNamedSuffix HtrT "T"
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType txnReadWrite.ty) (m := go!"FirstRev")]; wp_call
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType storeTxnRead.ty) (m := go!"FirstRev")]; wp_call
  (try wp_auto)
  wp_apply (hRev (mvcc.txCommon tr) _) $$ [$HfirstRevT]
  (try wp_auto)
  iapply HΦ
  iunfold mvcc.isTxnReadT
  iexists p, trw, tr, ti, rt, ranges
  iframe
  iframe #

theorem mvcc.metricsTxnWrite.FirstRev.wp_proofBare
    (hRev : mvcc.storeTxnCommon.FirstRev.spec (GF := GF) (hG := hG)) :
    mvcc.metricsTxnWrite.FirstRev.specBare (GF := GF) (hG := hG) := by
  intro trace mw s γ log rev crev
  wp_start as Htx
  iunfold mvcc.isTxnBare at Htx
  iNamed Htx
  ihave #HtrT := Htr
  iunfold mvcc.storeTxnReadIs at HtrT
  iNamedSuffix HtrT "T"
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType txnReadWrite.ty) (m := go!"FirstRev")]; wp_call
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType storeTxnRead.ty) (m := go!"FirstRev")]; wp_call
  (try wp_auto)
  wp_apply (hRev (mvcc.txCommon tr) _) $$ [$HfirstRevT]
  (try wp_auto)
  iapply HΦ
  iunfold mvcc.isTxnBare
  iexists p, trw, tr, ti, rt, ranges, H
  iframe
  iframe #

end proof

end EtcdGrove
end Perennial
