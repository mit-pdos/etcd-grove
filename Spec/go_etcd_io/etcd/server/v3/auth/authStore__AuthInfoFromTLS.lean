/-
`authStore.AuthInfoFromTLS` (`server/auth/store.go`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/auth/InvAuth.lean` (unit P2).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.context.LibKeys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `as.AuthInfoFromTLS(ctx)`: an auth info (`nil`, or a fresh one of the first verified chain's common name and the store's revision). Proved over its body since 2026-12-28 (until then the trust boundary; the peer's `credentials.TLSInfo` and its x509 chains are axiomatized types, which no execution of ours reaches). For a context whose peer and incoming metadata are the transport's (`peer.peerCtxOk`, `metadata.incomingCtxOk`; premise-fixes-8 S2: a context whose `Value` panics refuted the old text, `examples/premisefix/ctxvalue`): a peer whose `AuthInfo` is not a `TLSInfo` gets `nil` (the fork's checked assertion `tlsInfo, ok := peer.AuthInfo.(credentials.TLSInfo)`, D19l; at upstream's pin the one-result assertion panics, `nonissues/etcd-auth-tls-info-assert.md`). `peer.peerHeld` (#81 S2, 2026-12-02; until then the opaque `transportPeer`, which also admitted a `TLSInfo` whose verified chains hold no nil certificate) makes the peer non-nil, frozen, with `AuthInfo` `nil` or insecure's `info`, never a `TLSInfo`: grpc's server here has no transport credentials (`grpcSrvNew`), so the result is `nil` whenever a peer is present.

**The name's bound**, `2 ^ 19` bytes, is `authInfoRO`'s (`userNameMax`; landing B1 of #91, 2026-12-23; go1.27.3): `crypto/tls` refuses a certificate message over
262144 = `2 ^ 18` bytes (`common.go:72`, `conn.go:1099-1113`), and the name is the `Subject.CommonName` of the first verified
chain's leaf (`auth/store.go:1041`), which `crypto/x509`'s `parseASN1String` decodes (`parser.go:61`): a UTF8String or
PrintableString keeps its length, a T61String (an old string type, each byte a rune) at most doubles it, a BMPString grows by at
most half. In our deployments the result is always `nil` (transport credentials other than insecure are outside the model), so
the bound says nothing about them. -/

abbrev auth.authStore.AuthInfoFromTLS.spec : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      peer.peerCtxOk ctx ∗ metadata.incomingCtxOk ctx }}
    (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"AuthInfoFromTLS"))
      (Val #(GoInterface.ok ctx)))
  {{ (a : Loc), RET #a; authInfoRO a }}

end spec

end EtcdGrove
end Perennial
