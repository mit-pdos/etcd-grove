/- The server writes shared byte slices. Restore uses io.Copy, which also
inspects the concrete writer's method set. Both clients can use a single
constructor contract and the same abstract digest. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashLinked
public import Perennial.Proof.crypto.sha256.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable {state : GoInterfaceOk → List w8 → IProp GF} {digest : List w8 → List w8}

def hashFactory (state : GoInterfaceOk → List w8 → IProp GF) (digest : List w8 → List w8) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
    (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
  {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
      ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
        go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
      state h [] ∗ hashWriteFull h state ∗ hashSum h state digest }}

theorem hashFactory.server (hNew : hashFactory state digest) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
    (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
  {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
      state h [] ∗ hashWriteFull h state ∗ hashSum h state digest }} := by
  unfold hashFactory at hNew
  iintro %Φ Hp HΦ
  iapply hNew $$ Hp
  inext
  iintro %h ⟨-, Hs, Hw, Hsum⟩
  iapply HΦ
  iframe Hs Hw Hsum

theorem hashFactory.restore (hNew : hashFactory state digest) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
    (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
  {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
      ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false ∧
        go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ ∗
      state h [] ∗ hashWrite h state ∗ hashSum h state digest }} := by
  unfold hashFactory at hNew
  iintro %Φ Hp HΦ
  iapply hNew $$ Hp
  inext
  iintro %h ⟨Ht, Hs, Hw, Hsum⟩
  iapply HΦ
  iframe Ht Hs Hsum
  iapply hashWrite_of_full h state $$ Hw

end Perennial.EtcdGrove.backend.SnapshotPipe
