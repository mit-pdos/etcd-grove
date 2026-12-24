/-
`transport.newListener(addr, scheme, opts...)` (`listener.go`), TLS off (the scheme neither `"https"`, `"unix"` nor
`"unixs"`), without a timeout and with the socket options off: a listener at `addr`, whose protocols are set
(`lisAddrProto`), its connections kept alive; or an error and no listener.

With a timeout (`WithTimeout`, `embed`'s peer port) `newListener` listens with `(*net.ListenConfig).Listen`, which the net
model does not have (`models/net`), so this spec asks that none is set; what the timeout listener itself does is proved
(`rwTimeoutListener.Accept`).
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
abbrev transport.newListener.spec : Prop :=
  ∀ (scheme : GoString) (sl : GoSlice) (dq : DFrac) (fs : List GoFunc)
    (us : List (transport.ListenerOptions → transport.ListenerOptions)) (ds dt : DFrac) (so : transport.SocketOpts)
    (ti : transport.TLSInfo) (la : GoString) (P Q : GoString → Proto GF),
  scheme ≠ go!"unix" → scheme ≠ go!"unixs" → scheme ≠ go!"https" →
  so.ReusePort' = false ∧ so.ReuseAddress' = false →
  (transport.optsOf us).readTimeout' = W64 0 ∧ (transport.optsOf us).writeTimeout' = W64 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lisAddrProto la P Q ∗
      sl ↦*{dq} fs ∗ ([∗list] f;u ∈ fs;us, transport.optOk f u) ∗
      transport.soptsAt (transport.optsOf us).socketOpts' ds so ∗ transport.tlsAt (transport.optsOf us).tlsInfo' dt ti }}
    (App (App (App (Val (@! transport.newListener)) (Val #la)) (Val #scheme)) (Val #sl))
  {{ (l : GoInterface) (err : GoInterface), RET (PairV #l #err);
      sl ↦*{dq} fs ∗
      transport.soptsAt (transport.optsOf us).socketOpts' ds so ∗ transport.tlsAt (transport.optsOf us).tlsInfo' dt ti ∗
      ((⌜err = interface.nil⌝ ∗ lisServe l (netAccepted la P Q)) ∨ (⌜l = interface.nil⌝ ∗ netErrOk err)) }}

end spec

end EtcdGrove
end Perennial
