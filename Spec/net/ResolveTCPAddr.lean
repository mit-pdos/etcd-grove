/-
**The law of `net.ResolveTCPAddr`, for the network `tcp`** (`client/pkg/srv`, 2026-12-28; stated only: a hypothesis of the
callers' proofs, no axiom). It returns, with no error or with one that can be read. Which addresses resolve, and to what,
is arbitrary and may differ between calls.

* It returns without a panic: `internetAddrList`'s "result contains at least one address when error is nil"
  (`net/ipsock.go:245-248`), each a `*TCPAddr` for this network (`:272-276`), so `forResolve(...).(*TCPAddr)`
  (`net/tcpsock.go:97`) succeeds.
* An error is an `*AddrError` or a `*DNSError` (`net/ipsock.go:257-262`, `:292-295`, `net/tcpsock.go:93-96`): `Error()`,
  and for a `*DNSError` `Unwrap() error`.
* Nothing is said of the address, not even that it may be read: `srv` only calls its `String` method, whose model
  (`net.TCPAddr.String.spec`) asks for nothing.

The files are go1.27.3's.
-/
module

public import Net.Proof.net.Base
public import Spec.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [net_sem : _root_.Perennial.net.Assumptions]

/-- **`net.ResolveTCPAddr("tcp", addr)`**. See the file header. -/
abbrev net.ResolveTCPAddr.spec : Prop :=
  ∀ (addr : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net }}
    (App (App (Val (@! _root_.Perennial.net.ResolveTCPAddr)) (Val #(go!"tcp"))) (Val #addr))
  {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); errReadableOrNil err }}

end spec

end EtcdGrove
end Perennial
