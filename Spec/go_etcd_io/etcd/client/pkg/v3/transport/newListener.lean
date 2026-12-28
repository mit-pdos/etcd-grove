/-
`transport.newListener(addr, scheme, opts...)` (`listener.go`), TLS off (the scheme neither `"https"`, `"unix"` nor
`"unixs"`) and the socket options off: a listener at `addr`, whose protocols are set (`lisAddrProto`), its connections kept
alive; or an error that can be read (`errReadable`) and no listener. With or without a timeout (`WithTimeout`, `embed`'s peer port): with one, it listens with
`(*net.ListenConfig).Listen`, of the options' `ListenConfig` (none of the package's options sets it, so its `Control` is `nil`), and the connections are `*timeoutConn`s.
(With socket options `newListenConfig` sets a `Control` function, which the net model does not have.)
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
  ((transport.optsOf us).readTimeout' = W64 0 ∧ (transport.optsOf us).writeTimeout' = W64 0) ∨
    (transport.optsOf us).ListenConfig'.Control' = func.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lisAddrProto la P Q ∗
      sl ↦*{dq} fs ∗ ([∗list] f;u ∈ fs;us, transport.optOk f u) ∗
      transport.soptsAt (transport.optsOf us).socketOpts' ds so ∗ transport.tlsAt (transport.optsOf us).tlsInfo' dt ti }}
    (App (App (App (Val (@! transport.newListener)) (Val #la)) (Val #scheme)) (Val #sl))
  {{ (l : GoInterface) (err : GoInterface), RET (PairV #l #err);
      sl ↦*{dq} fs ∗
      transport.soptsAt (transport.optsOf us).socketOpts' ds so ∗ transport.tlsAt (transport.optsOf us).tlsInfo' dt ti ∗
      ((⌜err = interface.nil⌝ ∗ lisServe l (netAccepted la P Q)) ∨ (⌜l = interface.nil⌝ ∗ netErrOk err ∗ errReadable err)) }}

end spec

end EtcdGrove
end Perennial
