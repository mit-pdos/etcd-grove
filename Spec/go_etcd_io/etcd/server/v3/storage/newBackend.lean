/-
`newBackend(cfg, hooks)` (`server/storage/backend.go`): `backend.New` of the configuration's backend settings
(`DefaultBackendConfig(cfg.Logger)` with the path `cfg.BackendPath()`, `UnsafeNoFsync`, the batch limit and
interval when set, the free-list type, the logger, the feature gate's `NonBlockingDefrag`, the mmap size of a
quota, `MemoryMlock` and the hooks). Lean-first (no Rocq counterpart); KC-16, 2026-12-02, the body of
`OpenBackend`'s goroutine.

The pre is `OpenBackend.spec`'s and a thread token (`backend.New`'s, given back); the post is `OpenBackend.spec`'s,
with no panic: `New`'s panic arm needs `¬ dbOpenOk`, which is `False`, and `openMmapOk` makes the mmap size one
`New` takes and `Mlock` false.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Perennial.ProgramLogic.Bounds
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Image
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DbOpts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `newBackend(cfg, hooks)` of the file holding `D`: `OpenBackend.spec`'s triple, with the thread token
`backend.New` takes and gives back. -/
abbrev storage.newBackend.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the batch lock's `Pr` and the hooks' certificate `Hk`
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      openPreR cfg h P D W Pk K md Pr Hk ∗ threadTok }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKM γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗ threadTok }}

/-- (I-B, W06) `storage.newBackend.spec` preserving idle `rbOwnIn` (`newPostKMIn`). -/
abbrev storage.newBackend.specIn : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (md : BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      openPreR cfg h P D W Pk K md Pr Hk ∗ threadTok }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.newBackend)) (Val #cfg)) (Val #h))
  {{ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
      RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b);
      newPostKMIn γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b h ∗
      bFile γ (config.backendPathOf cfg.DataDir') ∗
      openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk ∗ threadTok }}

end spec

end EtcdGrove
end Perennial
