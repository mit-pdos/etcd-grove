/-
`(*timeoutConn).Write(b)` (`timeout_conn.go`): sets the write deadline, if `writeTimeout` is positive, and then calls the
wrapped connection's `Write`: what that gives, as the contract of a connection asks (`connWriteOk`), or the error of
`SetWriteDeadline`, nothing written.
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
abbrev transport.timeoutConn.Write.spec : Prop :=
  ∀ (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF)
    (W : List w8) (p : GoSlice) (dq : DFrac) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd ∗ 
      sendTok (Gg := hG.goose_globalGS) cn true Q W ∗ p ↦*{dq} xs ∗
      (□ Q cn (W ++ xs) ∨ endClosedLb (Gg := hG.goose_globalGS) cn true) }}
    (App (Val (c @!! go.GoType.PointerType transport.timeoutConn.ty @!! go!"Write")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ w : List w8, sendTok (Gg := hG.goose_globalGS) cn true Q (W ++ w) ∗ p ↦*{dq} xs ∗
        ⌜w <+: xs ∧ n = W64 w.length ∧ (err = interface.nil → w = xs)⌝ ∗ connErrOrNil err }}

end spec

end EtcdGrove
end Perennial
