/-
`transport.newKeepAliveListener(cfg, addr)` (`listener.go`): listens at `addr`, a valid address or a wildcard whose protocols
are set (`lisAddrProto`), with `net.Listen` if `cfg` is `nil` and else with `cfg.Listen`, `cfg` without a `Control` function; the right
to serve the listener, whose connections have the keep-alive options set, or an error that can be read (`errReadable`) and no listener.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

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
abbrev transport.newKeepAliveListener.spec : Prop :=
  ∀ (cfg : Loc) (dc : DFrac) (lc : net.ListenConfig) (la : GoString) (P Q : GoString → Proto GF), lc.Control' = func.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lisAddrProto la P Q ∗ (⌜cfg = null⌝ ∨ cfg ↦{dc} lc) }}
    (App (App (Val (@! transport.newKeepAliveListener)) (Val #cfg)) (Val #la))
  {{ (l : GoInterface) (err : GoInterface), RET (PairV #l #err); (⌜cfg = null⌝ ∨ cfg ↦{dc} lc) ∗
      ((⌜err = interface.nil⌝ ∗ lisServe l (netAcceptedFinal la P Q)) ∨ (⌜l = interface.nil⌝ ∗ netErrOk err ∗ errReadable err)) }}

end spec

end EtcdGrove
end Perennial
