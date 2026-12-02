/-
`bootstrapStorage(cfg, be, wal, cl)`'s restart arm (`server/etcdserver/bootstrap.go`: `wal != nil`, the WAL
`bootstrapWALFromSnapshot` read). Lean-first; bootstrap restart S4-B (2026-12-02, GitHub #34's restart
plan): a second spec of `bootstrapStorage` (the first, `bootstrapStorage.spec`, is a first start's, where
`wal` is nil and `bootstrapNewWAL` creates it).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts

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

/-- **`bootstrapStorage(cfg, bkl, wl, c)` with a WAL record** (`wl ≠ nil`): a new record `s` holding the
backend record `bkl` and the WAL record `wl` (`bootOkR`'s `Hsto`; its `Hbk`/`Hbw` are the caller's
records, untouched).

Why it is true of Go: `&bootstrappedStorage{backend: be, wal: wal}`, then `if wal == nil` is false, so
`bootstrapNewWAL` is not called; neither `cfg` nor `cl` is read. -/
abbrev bootstrapStorage.specRestart : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl wl c : Loc),
  wl ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver }}
    (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #wl)) (Val #c))
  {{ (s : Loc), RET #s; s ↦ bootstrappedStorage.mk bkl wl }}

end spec

end EtcdGrove
end Perennial
