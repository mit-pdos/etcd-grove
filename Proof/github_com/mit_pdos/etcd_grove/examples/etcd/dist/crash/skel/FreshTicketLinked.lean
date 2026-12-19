/- I-B, I-S. The fresh backend's selected writer at the handover to the member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshPinLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandoverSel

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage atCtxD)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- The alarm observation returns the open's writer at γA. The fresh ticket retains
that writer and its closed boot stage. The boot WAL may still be empty here. -/
theorem dataHandoverAtSelected (hFl : bornStoreFloor.law (memberDataNU c d bl i))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (π : NetProtoGS) (hcore : crashCoreF.law (GF := etcdDistGF)) (γA : ApplyNames) (hrd : γA.rd = true) :
    ImgR.dataHandoverAt.spec (member c d bl i a)
      (fun L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA)
      (fun _ γd γf => bornPinD (GF := etcdDistGF) γd γf)
      (fun L γd bk Lk Ir cfg γB i0 =>
        backendHoBSel (memberDataNU c d bl i) (image c d bl) sameImage L γd bk Lk Ir cfg γA γB i0
          (walLbN (memberNr c d i L) L)) := by
  intro L E γd γf bk Lk Ir cfg γw γB i0 RH WH RU FU γc γt γa
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, FDB]
  iintro #Hm #Hav #HP HO Hho Hpre
  ihave #Hmember : bornMember (memberDataNU c d bl i) L γd $$ []
  · iunfold bornMember
    iexists RH, WH, RU, FU, (memberIdD d i), γw, γc, γt, γa
    isplitr
    · iExactEq Hm; rfl
    iExactEq Hav; rfl
  imod dataBorn_handoverAt_sel (memberDataNU c d bl i) (image c d bl) sameImage L E hcore
      (memberNr c d i L) (memberNr c d i) γd γf bk Lk Ir cfg γA γB i0
      (fun γf j => Robust.SDK (GF := etcdDistGF) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) j)
      (fun _ _ => .rfl) (fun L' => image_gen c d bl L L')
      (fun L' => by unfold image sameImage; exact srvImageM_hDet (hG := ⟨G, atCtx L'⟩) (memberClD c d bl).γ)
      (fun _ _ _ _ => by dsimp only [nrBOf, memberNr]; iintro !> ⟨%w0, -, #Hn⟩; isplitr <;> iexact Hn)
      $$ HP Hmember HO Hho Hpre with ⟨%DS, %tokD, %hDS, HDS, Htok, Hcode, #Hclosed, ⟨Hpend, -⟩, Hwb⟩
  imodintro
  iexists DS, tokD
  isplitr
  · ipureintro; exact dataCrash_of_born c d bl i a hlb L γd γf DS tokD hDS
  icases Hwb with ⟨%w0, #Hb0, %hw0, %g, %WLb, #Hst⟩
  ihave #Hfm := hFl (image c d bl) sameImage L g γd γf WLb $$ Hst
  iframe HDS Htok
  isplitl [Hcode]
  · iunfold freshTicket
    iintro %cfg' %srv %c0 %J %hc #Hdd
    have heq : cfg'.DataDir' = (memberDataNU c d bl i).dd := hc.1
    isimp only [memberSelectedSeam, memberSelectedTk]
    iframe Hcode Hclosed
    isplitr
    · ipureintro; exact hrd
    iExactEq Hdd; rw [heq]
  isplitl [Hpend]
  · isplitl [Hpend]
    · iexact Hpend
    · iExactEq Hfm; rfl
  iexists w0
  iframe Hb0
  ipureintro; exact hw0

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
