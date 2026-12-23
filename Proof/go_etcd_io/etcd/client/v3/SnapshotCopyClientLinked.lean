/- The reader returned by maintenance.Snapshot is the source passed to
io.Copy in the backup client. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotClientLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotCopyLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs
open _root_.Perennial.go_etcd_io.etcd.client.v3 (snapshotReadCloser)

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt] [os.Assumptions] [go.BasicIntoValInj]

theorem clientPipe.wp_copy (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd) (rc : Loc)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (E : GoInterface → IProp GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hfdd : 0 ≤ fdd.toInt) (hwr : dd.writable = true) (finish : Completion GF := none) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownOff bf (W64 0) ∗ trFile dd.ino True ∗
      isPkgInit pkg_id.go_etcd_io.etcd.client.v3 ∗ context.isContext ci cd ∗
      clientPipe rc ci accept digest E finish }}
    (App (App (Val (@! _root_.Perennial.io.Copy))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #bf)))
      (Val #(interface.mkOk (go.GoType.PointerType snapshotReadCloser.ty) #rc)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      copyResult bf dd.ino E accept digest n err finish }} := by
  iintro %Φ ⟨#Hinv, #Hos, Hbf, Hfd, Ho, Htr, #Hpkg, #Hctx, Hp⟩ HΦ
  ihave ⟨%π, %δ, #Hname, #Hread, Hr⟩ :=
    clientPipe.reader_stream rc ci cd accept digest E finish $$ [$Hpkg $Hctx $Hp]
  iapply (wp_copy_snapshot bf fdd nd dd rc E accept digest π δ hfdd hwr finish)
    $$ [$Hinv $Hos $Hbf $Hfd $Ho $Htr $Hname $Hread $Hr] HΦ

end Perennial.EtcdGrove.backend.SnapshotPipe
