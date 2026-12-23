/- Closing a snapshot reader delegates to the same pipe that supplies its bytes. -/
module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotClientLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.client.v3 (snapshotReadCloser)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- The promoted Close method invokes the embedded ReadCloser. -/
theorem snapshotReadCloser_close (rc : Loc) (r : GoInterface) :
    rc.[snapshotReadCloser, go!"ReadCloser"] ↦□ r ∗ io.rcCloseOk (GF := GF) r ⊢
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType snapshotReadCloser.ty) #rc) := by
  iintro ⟨#Hfield, #Hclose⟩
  iunfold io.rcCloseOk at Hclose
  icases Hclose with ⟨%ri, %hr, #Hclose⟩
  subst r
  iunfold io.rcCloseOk
  iexists (⟨go.GoType.PointerType snapshotReadCloser.ty, #rc⟩ : GoInterfaceOk)
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  rw [method_unfold (t := go.GoType.PointerType snapshotReadCloser.ty) (m := go!"Close")]
  wp_auto
  iapply Hclose
  · itrivial
  inext
  iexact HΦ

/-- A deferred close uses a persistent permission. Reading still has the
entire pipe cursor and the receipt for a successful end of stream. -/
theorem clientPipe.close (rc : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (E : GoInterface → IProp GF) (finish : Completion GF := none) :
    clientPipe rc ci accept digest E finish ⊢ clientPipe rc ci accept digest E finish ∗
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType snapshotReadCloser.ty) #rc) := by
  iintro H
  iunfold clientPipe at H
  icases H with ⟨%pr, %π, %δ, #Hctx, #Hfield, Hbound, Hstream, Hreader, #Hclose⟩
  isplitl [Hbound Hstream Hreader]
  · iunfold clientPipe
    iexists pr, π, δ
    iframe Hctx Hfield Hbound Hstream Hreader Hclose
  iapply snapshotReadCloser_close $$ [$Hfield $Hclose]

end Perennial.EtcdGrove.backend.SnapshotPipe
