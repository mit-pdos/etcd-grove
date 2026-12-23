/- NewV3 returns a fresh manager with only the logger set. -/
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

theorem NewV3.wp_proof (lg : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot }}
      (App (Val (@! NewV3)) (Val #lg))
    {{ (s : Loc), RET #(interface.mkOk (go.GoType.PointerType v3Manager.ty) #s);
        s ↦ ({ (zero_val v3Manager) with lg' := lg } : v3Manager) }} := by
  wp_start
  wp_auto
  wp_alloc s as Hs
  wp_auto
  iapply HΦ
  iexact Hs

end Perennial.EtcdGrove.restore
