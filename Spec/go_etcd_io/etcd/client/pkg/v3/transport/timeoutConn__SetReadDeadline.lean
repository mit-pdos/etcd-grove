/-
`(*timeoutConn).SetReadDeadline(t)` (`timeout_conn.go`): forgets the error of the last failed `Read` and sets the wrapped
connection's read deadline, as the contract of a connection asks (`rdlMethodOk`).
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
abbrev transport.timeoutConn.SetReadDeadline.spec : Prop :=
  ∀ (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF) (k : Nat) (tm : time.Time),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd ∗ transport.tcD γ rt D k }}
    (App (Val (c @!! go.GoType.PointerType transport.timeoutConn.ty @!! go!"SetReadDeadline")) (Val #tm))
  {{ (err : GoInterface), RET #err; transport.tcD γ rt D (k + 1) ∗ connErrOrNil err }}

end spec

end EtcdGrove
end Perennial
