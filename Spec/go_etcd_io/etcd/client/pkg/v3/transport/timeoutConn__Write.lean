/-
`timeoutConn.Write(b)` (`timeout_conn.go`): sets the write deadline, if `writeTimeout` is positive, and then calls the
wrapped connection's `Write`: what that gives (`connWriteOk`), or the error of `SetWriteDeadline`, nothing done.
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
abbrev transport.timeoutConn.Write.spec : Prop :=
  ∀ (cii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (Q : Proto GF) (W : List w8) (p : GoSlice)
    (dq : DFrac) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ connWriteOk cii cn Q ∗ deadlineMethodOk cii go!"SetWriteDeadline" ∗
      sendTok (Gg := hG.goose_globalGS) cn true Q W ∗ p ↦*{dq} xs ∗
      (□ Q cn (W ++ xs) ∨ endClosedLb (Gg := hG.goose_globalGS) cn true) }}
    (App (Val (({ Conn' := GoInterface.ok cii, writeTimeout' := wt, readTimeout' := rt } : transport.timeoutConn)
      @!! transport.timeoutConn.ty @!! go!"Write")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ w : List w8, sendTok (Gg := hG.goose_globalGS) cn true Q (W ++ w) ∗ p ↦*{dq} xs ∗
        ⌜w <+: xs ∧ n = W64 w.length ∧ (err = interface.nil → w = xs)⌝ ∗ connErrOrNil err }}

end spec

end EtcdGrove
end Perennial
