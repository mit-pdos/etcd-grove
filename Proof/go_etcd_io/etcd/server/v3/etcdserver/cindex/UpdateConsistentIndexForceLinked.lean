/- Reset a restored database's index and term under the batch lock. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.UnsafeUpdateConsistentIndexForceBatchLinked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

theorem cindex.UpdateConsistentIndexForce.wp_proof
    (hP : binary.bigEndian.PutUint64.spec (GF := GF) (hG := hG))
    (t : Loc) (index term : w64) (hindex : index ≠ W64 0) (hterm : term ≠ W64 0)
    (X R : IProp GF)
    (hLock : {{ X }}
      (App (Val (t @!! go.GoType.PointerType backend.batchTxBuffered.ty @!! go!"LockOutsideApply")) (Val #()))
      {{ RET #(); schema.forceReady t index term R }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗ X }}
      (App (App (App (Val (@! cindex.UpdateConsistentIndexForce))
        (Val #(interface.mkOk (go.GoType.PointerType backend.batchTxBuffered.ty) #t)))
        (Val #index)) (Val #term))
    {{ RET #(); R }} := by
  wp_start as HX
  ihave #Hschema : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply hLock $$ HX as Hrd
  iunfold schema.forceReady at Hrd
  icases Hrd with ⟨%T0, %T1, %T2, HT0, Hci, Hterm, HU⟩
  try wp_auto
  wp_apply (schema.UnsafeUpdateConsistentIndexForce.wp_proofBatch hP t index term hindex hterm T0 T1 T2)
    $$ [$Hschema $HT0 $Hci $Hterm] as HT2
  ihave Hu := HU $$ HT2
  try wp_auto
  wp_apply Hu as HR
  try wp_auto
  iapply HΦ $$ HR

end Perennial.EtcdGrove
