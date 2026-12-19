/- Preserve the selected apply names and writer through the directory receipt
   and the server ticket. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketDefsLinked

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Iris.Std Fs backend storage

/-- The selected writer stays tied to the recovered index through the next replacement. -/
def memberRestartTk (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γA : ApplyNames) (ρw : GName)
    (γB : BNames) (i0 _J : Ino) (idx : w64) (key : Option GName := none) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(selectedRestartActiveAt (memberDataNU c d bl i) (image c d bl) sameImage L γd γf
      (seamLbStar c d i L γf) γB i0 idx γA ρw key ∗
    ⌜γA.rd = true⌝ ∗ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb)

/-- I-S. Only the receipt and the tickets depend on the names chosen by open. -/
def memberRestartSeam (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) (ρw : GName) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let tk := fun B i0 J a => memberRestartTk c d bl i L γd γf γA ρw B i0 J a none
  { (seams G π bl c d i L γw γd γf) with
    Qb := seamQb c d bl i L γw γd γf (memberSelectedRestartQd c d bl i a L ρw γA γd γf)
    Tk := tk
    TkS := fun s _ γB i0 J idx =>
      iprop(tk γB i0 J idx ∗ srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd) }

/-- I-S, I-W. The bootstrap adapter's success row is exactly the input to the
facts law at the same apply names, including the actual member directory. -/
theorem memberRestart_walk (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf r : GName) (γA : ApplyNames) (ρw : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir') :
    (memberRestartSeam c d bl i π a L γw γd γf γA ρw).Qb =
      (KSwalk (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
        (fun L => { (seamDM c d bl i L) with Qd := memberSelectedRestartQd c d bl i a L ρw γA })
        (fun L γw => seamPr c d bl i L γw γf) (fun L γw => seamQo L γw γf) (seamQs d i)
        (fun L γf => letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf)
        (fun _ γf => floorNz γf) cfg { c.γ with reg := r } (memberIdD d i) L γw γd γf).Qb := by
  rw [KSwalk_member _ _ _ _ _ _ _ _ cfg (memberCfgD d i) c.γ _ r hc]
  rfl

/-- I-B, I-S. The directory receiver takes only persistent evidence. The same
pin and guard pass to the server ticket at the index actually recovered. -/
theorem memberRestart_facts (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf r : GName) (x : DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : cfg.DataDir' = (memberCfgD d i).DataDir') :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (member c d bl i (pinInputs a)).CodeR L γw (.image x) ∗ codeW c d bl i L γw γf ∗
      memberReceipt (member c d bl i (pinInputs a)) L γw γd ⊢
      codeW c d bl i L γw γf ∗
      ∀ γA : ApplyNames, ∀ ρw : GName, restartFactsLaw (memberRestartSeam c d bl i π a L γw γd γf γA ρw)
        cfg { c.γ with reg := r } (memberIdD d i) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let Qd := fun z : ApplyNames × GName => memberSelectedRestartQd c d bl i a L z.2 z.1 γd γf
  let Tk := fun (z : ApplyNames × GName) B i0 J a => memberRestartTk c d bl i L γd γf z.1 z.2 B i0 J a none
  have takeTicket : ∀ (z : ApplyNames × GName) γB i0 J D, (∃ γs, c.γ.snapLoc (memberIdD d i) = some γs) →
      memberReceipt (member c d bl i (pinInputs a)) L γw γd ∗ Qd z γB i0 D ⊢
        Tk z γB i0 J (metaIdx D) ∗ seamRecv c d bl i L γf := by
    intro z γB i0 J D hloc
    simp only [Qd, Tk, memberSelectedRestartQd, selectedRestartQd, selectedRestartActiveAt, memberRestartTk]
    iintro ⟨Hm, ⟨⟨%g, %u, %pin, %hg, #Hst, Hv, #Hbk⟩, Hmem⟩, Hrd, -, Hcl, -, #Hd⟩
    ihave Hrecv := seam_receive_store c d bl i (pinInputs a) L γw γd γf g hloc $$ Hm [] []
    · iExactEq Hst; rfl
    · iExactEq Hd; rfl
    iframe Hrecv Hmem Hrd Hcl
    iexists g, u, pin
    iframe Hv Hbk
    isplitr; · ipureintro; exact hg
    iExactEq Hst; rfl
  iintro H
  icases seams_facts_at c d bl i π (pinInputs a) L γw γd γf r x cfg hc Qd Tk takeTicket $$ H with ⟨Hw, Hfacts⟩
  iframe Hw
  iintro %γA %ρw
  ispecialize Hfacts $$ %(γA, ρw)
  iExactEq Hfacts; rfl

/-- I-S. Binding the field leaves the apply names and writer unchanged. -/
theorem memberRestart_bind (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) (ρw : GName) (dd : GoString)
    (hdd : dd = (memberDataNU c d bl i).dd) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    RestartSeam.bind.law (memberRestartSeam c d bl i π a L γw γd γf γA ρw) dd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s c0 γB I J idx
  subst dd
  simp only [memberRestartSeam]
  iintro ⟨Hdd, Htk⟩
  imodintro
  iframe Hdd Htk

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
