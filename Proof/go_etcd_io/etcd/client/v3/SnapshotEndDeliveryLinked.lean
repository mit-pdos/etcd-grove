/- The completion rule for a physical Snapshot stream specializes the response
content at the dispatch chosen for this attempt. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotDirectLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- As in `stream_delivery`, each response supplies the metadata needed to
specialize `Dn`. EOF preserves the registered completion for the same history. -/
theorem end_delivery (cs : GoInterface) (γ : StreamNames)
    (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → SnapshotRespC → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (f : StreamNames → List SnapshotRespC → IProp GF)
    [∀ a md, Persistent (Md a md)] :
    cliRecvEndIs cs γ pbSnapshotResponseT.toStreamMsg Md Dn clientRes grpcErrShape f ∗
      (□ ∀ a md, Md a md -∗ ⌜Dn a md = delivery γ accept digest⌝) ⊢
    physicalEnd (some f) cs γ Md (fun _ _ => delivery γ accept digest) noRefine := by
  iintro ⟨Hs, #Hspec⟩
  iunfold cliRecvEndIs at Hs
  icases Hs with ⟨%si, %he, #Hrecv⟩
  simp only [physicalEnd, cliRecvEndIs]
  iexists si
  iframe %he
  iintro !> %xs %out %R %Φ !> ⟨%hne, %hok, HR, Htok, Hout⟩ HΦ
  iapply Hrecv $$ %xs %out %R [HR Htok Hout]
  · iframe %hne %hok HR Hout
    simp only [cliRecvTok]; iexact Htok
  iintro !> %err ⟨HR, Hres⟩
  iapply HΦ
  iframe HR
  icases Hres with (⟨%hn, %a, %md, %c, #Hmd, Hdisp, Hc, Hd, Htok⟩ | Heof | ⟨#Herr, Hout, #Hne⟩)
  · ihave %heq := Hspec $$ %a %md Hmd
    isimp only [heq] at Hd
    ileft
    iframe %hn
    iexists a, md, c
    iframe Hmd Hdisp Hc Hd
    simp only [cliRecvTok]; iexact Htok
  · iright; ileft
    isimp only [cliRecvTok, downClosed, pbSnapshotResponseT] at Heof
    simp only [cliRecvTok, downClosed]
    iexact Heof
  · iright; iright
    iframe Hout Hne
    iapply cliStreamErr_forget $$ Herr

end Perennial.EtcdGrove.backend.SnapshotPipe
