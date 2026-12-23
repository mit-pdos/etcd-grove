/- The public force operation passes true to the unchecked write path. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.schema.ForceIndex

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

variable [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.UnsafeUpdateConsistentIndexForce.wp_proofBatch
    (hP : binary.bigEndian.PutUint64.spec (GF := GF) (hG := hG))
    (t : Loc) (index term : w64) (hindex : index ≠ W64 0) (hterm : term ≠ W64 0)
    (T0 T1 T2 : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗ T0 ∗
       schema.forcePut t schema.ciKeyBytes index T0 T1 ∗ schema.forcePut t schema.termKeyBytes term T1 T2 }}
      (App (App (App (Val (@! schema.UnsafeUpdateConsistentIndexForce))
        (Val #(interface.mkOk (go.GoType.PointerType backend.batchTxBuffered.ty) #t)))
        (Val #index)) (Val #term))
    {{ RET #(); T2 }} := by
  wp_start as ⟨HT0, Hci, Hterm⟩
  wp_auto
  wp_apply (schema.unsafeUpdateConsistentIndex.wp_proofForce hP t index term hindex hterm T0 T1 T2)
    $$ [$Hpkg $HT0 $Hci $Hterm] as HT2
  iapply HΦ $$ HT2

end Perennial.EtcdGrove
