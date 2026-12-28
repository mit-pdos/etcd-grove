/-
`transport.NewTimeoutListener(addr, scheme, tlsinfo, readTimeout, writeTimeout)` (`timeout_listener.go`), TLS off
(the scheme neither `"https"`, `"unix"` nor `"unixs"`): a listener at `addr`, whose protocols are set (`lisAddrProto`), or an
error and no listener. The timeouts are arbitrary. (`embed`'s peer port calls `NewListenerWithOpts` with `WithTimeout`.)
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.OptsDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.NewTimeoutListener.spec : Prop :=
  ∀ (la scheme : GoString) (t : Loc) (rd wt : w64) (dt : DFrac) (ti : transport.TLSInfo) (P Q : GoString → Proto GF),
  scheme ≠ go!"unix" → scheme ≠ go!"unixs" → scheme ≠ go!"https" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lisAddrProto la P Q ∗ transport.tlsAt t dt ti }}
    (App (App (App (App (App (Val (@! transport.NewTimeoutListener)) (Val #la)) (Val #scheme)) (Val #t)) (Val #rd)) (Val #wt))
  {{ (l : GoInterface) (err : GoInterface), RET (PairV #l #err); transport.tlsAt t dt ti ∗
      ((⌜err = interface.nil⌝ ∗ lisServe l (netAccepted la P Q)) ∨ (⌜l = interface.nil⌝ ∗ netErrOk err)) }}

end spec

end EtcdGrove
end Perennial
