/-
`(*serverVersionAdapter).UpdateStorageVersion` (`server/etcdserver/adapters.go:76`): under `s.bemu`'s read lock and the backend's
batch lock, `schema.UnsafeMigrate` to the target version (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SvLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.StorageMigrate
public import Spec.go_uber_org.zap.Defs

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

/-- **`va.UpdateStorageVersion(target)`** on a `*serverVersionAdapter` whose embedded server is `s` (read-only), the target the
`major.minor.0` of a cluster version, `3.0` or this server's (`apply.clusterMMOk`): it returns some error. With a reader slot of
`s.bemu`, what the caller holds to use the backend (`Tok`, `srvBkLend`), both given back, and the write budget's pool, from which
the batch transaction's `Unlock` is paid. `s.r.storage`, the WAL `UnsafeMigrate` is handed, is any value: a downgrade of the stored
version, the one case that uses it, does not happen at such a target (`svDetects_not_above`). The pure premise bounds the
migration's writes in one session of the batch transaction. -/
abbrev serverVersionAdapter.UpdateStorageVersion.spec : Prop :=
  receiptBound GF ≤ 2 ^ 48 →
  ∀ (va s lg : Loc) (st : GoInterface) (E : apply.AEnv GF) (γp : WTNames) (Tok : IProp GF)
    (x : github_com.Masterminds.semver.v3.Version) (o : GoString), apply.clusterMMOk x →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗ srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      rnStorageAddr (srvRAddr s) ↦□ st ∗ srvBkLend E.γbe Tok ∗ srvWTPool E γp ∗
      srvBemuReaderAt s E.γbe E.γlv ∗ Tok }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"UpdateStorageVersion"))
      (Val #(github_com.Masterminds.semver.v3.Version.mk x.major' x.minor' (W64 0) go!"" go!"" o)))
  {{ (err : GoInterface), RET #err; srvBemuReaderAt s E.γbe E.γlv ∗ Tok }}

end spec

end EtcdGrove
end Perennial
