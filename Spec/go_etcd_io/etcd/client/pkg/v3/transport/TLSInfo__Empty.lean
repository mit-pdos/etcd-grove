/-
`(TLSInfo).Empty`'s spec (p2-su-tt, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.transport

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`info.Empty()`** (`listener.go`): whether `info` has neither certificate nor key file. -/
abbrev transport.TLSInfo.Empty.spec : Prop :=
  ∀ (info : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (Val (info @!! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo.ty @!! go!"Empty")) (Val #()))
  {{ RET #(decide (info.CertFile' = go!"") && decide (info.KeyFile' = go!"")); True }}

end spec

end EtcdGrove
end Perennial
