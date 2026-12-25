/-
`(*timeoutConn).Read(b)` (`timeout_conn.go`), as the contract of a connection asks (`connReadOk`), with the wrapper's own count
and reader's state: after a `Read` that failed, no `Read` returns a byte until `SetReadDeadline` or `SetDeadline` is called.

**Not proved**: the fork's 886590a69 (`etc/goose.py`) does not meet it. `startRead` does not store the error of its own `SetReadDeadline`, so the
`Read` after that failure can return bytes. It is stated for the repair that stores it, which waits for approval.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.TimeoutDefs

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
abbrev transport.timeoutConn.Read.spec : Prop :=
  ∀ (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF)
    (k : Nat) (st : RdSt) (R : List w8) (p : GoSlice) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd ∗ ⌜0 < xs.length⌝ ∗ transport.tcS γ rt S k ∗
      transport.tcRd γ rt Rd st R ∗ p ↦* xs }}
    (App (Val (c @!! go.GoType.PointerType transport.timeoutConn.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      connReadPost (transport.tcS γ rt S) (transport.tcRd γ rt Rd) k st R p xs n err }}

end spec

end EtcdGrove
end Perennial
