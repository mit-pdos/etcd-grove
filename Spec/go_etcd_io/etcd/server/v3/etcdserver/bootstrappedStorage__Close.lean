/-
`(*bootstrappedStorage).Close()` (`bootstrap.go:168-170`): `s.backend.Close()`. Lean-first (no Rocq
counterpart); stage R-D1 (2026-11-04), for `bootstrappedServer.Close`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.Close()` (`bootstrap.go:168-170`: `s.backend.Close()`), with the record's pointer read-only and
the backend's whole open token: once (`bootstrappedServer.Close.spec`'s margin). -/
abbrev bootstrappedStorage.Close.spec : Prop :=
  ∀ (s : Loc) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      s ↦□ sto ∗ sto.backend' ↦□ bk ∗
      ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.isStopChans γ P W Pk be Pr ∗ backend.bOpen γ 1 }}
    (App (Val (s @!! go.GoType.PointerType bootstrappedStorage.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
