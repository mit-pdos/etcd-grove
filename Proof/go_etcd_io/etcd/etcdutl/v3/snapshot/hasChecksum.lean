/- Restore tests the signed length before removing the trailer. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.etcdutl.v3.snapshot

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]

theorem hasChecksum.wp_proof (n : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot }}
      (App (Val (@! hasChecksum)) (Val #n))
    {{ RET #(decide (BitVec.srem n (W64 512) = W64 32)); True }} := by
  wp_start
  wp_auto
  wp_end

end Perennial.EtcdGrove.restore
