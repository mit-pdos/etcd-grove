/- The client's pipe holds a database followed by a checksum. The size
is ghost state and need not be recomputed by the Go client. -/
module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotSaveLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTransferLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode io.PipeExact EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- On success, the receiving end of the pipe holds the complete file.
A failed save can still have written the entire blob. Its error must be
propagated even in that case, so this lemma requires a nil result. -/
theorem saved_complete (D : Data) (txid size : Nat) (digest : List w8 → List w8)
    (γ : Names) (T : IProp GF) (E : GoInterface → IProp GF)
    (received : List SnapshotRespC) (last : SnapshotRespC) (file : List w8)
    (hl : (payload received ++ last.blob).length = size + 32) :
    maintenance.save.result γ T E (payload received) last.blob GoInterface.nil ∗
      reader γ T (size + 32) (RestoreInput D txid digest) file ⊢
    writer γ T true (payload received ++ last.blob) ∗
      reader γ T (size + 32) (RestoreInput D txid digest) file ∗
      ⌜file = payload (received ++ [last]) ∧ RestoreInput D txid digest file⌝ := by
  iintro H
  ihave ⟨Hw, Hr, %he⟩ := maintenance.save.reader_agree γ T (size + 32)
    (RestoreInput D txid digest) E (payload received) last.blob file $$ H
  iunfold reader at Hr
  icases Hr with ⟨Hc, Hr, %ho⟩
  iframe Hw
  isplitl
  · unfold reader
    iframe Hc Hr %ho
  ipureintro
  exact ⟨by simp [he, payload], ho.2 (he ▸ hl)⟩

/-- A non-nil result retains the exact prefix already consumed and the
evidence needed by the client's error path. The bound is inclusive. -/
theorem save_failed (γ : Names) (T : IProp GF) (E : GoInterface → IProp GF)
    (size : Nat) (image : List w8 → Prop) (bs blob file : List w8)
    (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    maintenance.save.result γ T E bs blob err ∗ reader γ T size image file ⊢
    fmtErrorOkOrNil err ∗ E err ∗ writer γ T true file ∗ reader γ T size image file ∗
      ⌜∃ k : Nat, k ≤ blob.length ∧ file = bs ++ blob.take k⌝ := by
  unfold maintenance.save.result reader writer cursor
  iintro ⟨(⟨%hn, -⟩ | ⟨-, Hfmt, He, %k, %hk, Hw, Hidle, Ht⟩), Hr, #Hi, %Hok⟩
  · exact absurd hn hne
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hr Hw
  subst file
  iframe Hfmt He Hw Hidle Ht Hr Hi
  ipureintro; exact ⟨Hok, k, hk, rfl⟩
