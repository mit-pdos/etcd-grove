/- The backend option used by the restore path captures its map size
and writes only the MmapSize field of the configuration. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

def mmapSizeOption (f : GoFunc) (size : w64) : IProp GF :=
  iprop(□ ∀ (p : Loc) (old : w64),
    {{ p.[BackendConfig, go!"MmapSize"] ↦ old }}
      (App (Val #f) (Val #p))
    {{ RET #(); p.[BackendConfig, go!"MmapSize"] ↦ size }})

instance mmapSizeOption_persistent (f : GoFunc) (size : w64) :
    Persistent (mmapSizeOption (GF := GF) f size) := by
  unfold mmapSizeOption; infer_instance

theorem WithMmapSize.wp_proof (size : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend }}
      (App (Val (@! WithMmapSize)) (Val #size))
    {{ (f : GoFunc), RET #f; mmapSizeOption f size }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist size
  imodintro
  iapply HΦ
  iunfold mmapSizeOption
  iintro !> %p %old %Ψ !> Hp HΨ
  wp_auto
  iapply HΨ
  iexact Hp

end Perennial.EtcdGrove.backend
