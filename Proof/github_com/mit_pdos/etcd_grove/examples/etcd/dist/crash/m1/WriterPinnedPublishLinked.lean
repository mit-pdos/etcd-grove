/- Publish the initial directory, permit and backend atomically at server handover. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornActivate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragCell
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStoreDir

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



open Iris.Std Fs backend storage
open Perennial.EtcdGrove.Robust (atCtxD)

theorem memberPinned_publish (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (p : GName) (b : mvcc.KBReal) (I J : Ino) (a : w64)
    (s : Loc) (γbe γlv : GName) (md : BMode .hasLC etcdDistGF) (hmd : md.tagOf.isSome) (qd : Qp) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let dd := (memberDataNU c d bl i).dd;
    ⊢ memberPinnedTk c d bl i L γd γf δ p b.γB I J a ∗ runPermitB γf ∗
        dghostVar γbe (.own qd) (bkKey b) ∗ srvBeDfAt b (config.backendPathOf dd) md ∗
        bPathQ b.γB.db (config.backendPathOf dd) (1 : Qp).half J ∗ tmpCell (atCtxD L) (config.snapDirOf dd) -∗
      |NC={⊤}=> ∃ key γs : GName,
        memberPinnedTk c d bl i L γd γf δ p b.γB I J a (some key) ∗
        □ SrvStore.snapDirPin dd J ∗ srvDfReady s γbe γlv ∗
        srvDfCellQ s γbe γlv γs (config.backendPathOf dd) (tmpCell (atCtxD L) (config.snapDirOf dd))
          (runDefragPermitB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf key (seamLbStar c d i L γf)) true qd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro dd
  simp only [memberPinnedTk, memberSelectedStoreAt, selectedActiveAt]
  iintro ⟨Ht, Hpermit, Hg, #Hbe, Hpath, HT⟩ Hnc
  icases Ht with ⟨%φ, %ρ, Hp, #Hreg, ⟨⟨%g, %u, %r, %hg, #Hs, Hv, #Hw, #Hm⟩, Hmem⟩, HB⟩
  ihave #Hwr := selectedWriterB_forget (memberDataNU c d bl i) L γf g.γb r b.γB ρ (δ.withPh φ) $$ Hw
  imod SrvStore.snapDirPin_of_path dd b.γB J $$ [Hpath] with ⟨Hpath, #Hdir⟩
  · iExactEq Hpath; rfl
  imod dataStoreB_activate (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf)
    r ρ (image c d bl) u $$ [$Hs $Hv $Hpermit] Hnc with ⟨Hnc, %key, #Hstore, Hv, Hfree⟩
  isimp only [srvRowShare, dd] at Hpath HT Hbe
  imod bornDefrag_cell_alloc (memberDataNU c d bl i) (image c d bl) sameImage L g γd γf key
    (seamLbStar c d i L γf) r ρ J s γbe γlv b md hmd ⊤ qd
    $$ [$Hg $Hbe $Hpath $HT $Hstore $Hwr $Hm $Hfree] with ⟨%γs, #Hcell⟩
  haveI : FsNoErrAll := etcdFsNoErr
  ihave #Hread := srvDfCellQ_forget s γbe γlv γs _ _ _ true qd $$ Hcell
  ihave #Hready := bornDefrag_cell_ready (memberDataNU c d bl i) (image c d bl) sameImage L γd γf key
    (seamLbStar c d i L γf) s γbe γlv γs $$ Hread
  imodintro; iframe Hnc; iexists key, γs; iframe Hdir Hready Hcell
  iexists φ, ρ
  iframe Hp Hreg HB Hmem
  iexists g, u, r
  iframe Hstore Hv Hw Hm
  ipureintro; exact hg

theorem memberRestartPinned_publish (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ρw p : GName) (b : mvcc.KBReal) (I J : Ino) (a : w64)
    (s : Loc) (γbe γlv : GName) (md : BMode .hasLC etcdDistGF) (hmd : md.tagOf.isSome) (qd : Qp) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let dd := (memberDataNU c d bl i).dd;
    ⊢ memberRestartPinnedTk c d bl i L γd γf δ ρw p b.γB I J a ∗ runPermitB γf ∗
        dghostVar γbe (.own qd) (bkKey b) ∗ srvBeDfAt b (config.backendPathOf dd) md ∗
        bPathQ b.γB.db (config.backendPathOf dd) (1 : Qp).half J ∗ tmpCell (atCtxD L) (config.snapDirOf dd) -∗
      |NC={⊤}=> ∃ key γs : GName,
        memberRestartPinnedTk c d bl i L γd γf δ ρw p b.γB I J a (some key) ∗
        □ SrvStore.snapDirPin dd J ∗ srvDfReady s γbe γlv ∗
        srvDfCellQ s γbe γlv γs (config.backendPathOf dd) (tmpCell (atCtxD L) (config.snapDirOf dd))
          (runDefragPermitB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf key (seamLbStar c d i L γf)) true qd := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro dd
  simp only [memberRestartPinnedTk, memberRestartTk, selectedRestartActiveAt]
  iintro ⟨Ht, Hpermit, Hg, #Hbe, Hpath, HT⟩ Hnc
  icases Ht with (⟨Hp, #Hreg, ⟨⟨%g, %u, %r, %hg, #Hs, Hv, #Hw, #Hm⟩, Hmem⟩, HB⟩ | Htk)
  rotate_left
  · imod memberPinned_publish c d bl i L γd γf δ p b I J a s γbe γlv md hmd qd
      $$ [$Htk $Hpermit $Hg $Hbe $Hpath $HT] Hnc with ⟨Hnc, %key, %γs, Htk, #Hdir, #Hready, #Hcell⟩
    imodintro; iframe Hnc; iexists key, γs; iframe Hdir Hready Hcell
    iright; iexact Htk
  ihave #Hwr := selectedRestartWriterB_forget (memberDataNU c d bl i) L γf g.γb r b.γB ρw δ $$ Hw
  imod SrvStore.snapDirPin_of_path dd b.γB J $$ [Hpath] with ⟨Hpath, #Hdir⟩
  · iExactEq Hpath; rfl
  imod dataStoreB_activate (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf)
    r ρw (image c d bl) u $$ [$Hs $Hv $Hpermit] Hnc with ⟨Hnc, %key, #Hstore, Hv, Hfree⟩
  isimp only [srvRowShare, dd] at Hpath HT Hbe
  imod bornDefrag_cell_alloc (memberDataNU c d bl i) (image c d bl) sameImage L g γd γf key
    (seamLbStar c d i L γf) r ρw J s γbe γlv b md hmd ⊤ qd
    $$ [$Hg $Hbe $Hpath $HT $Hstore $Hwr $Hm $Hfree] with ⟨%γs, #Hcell⟩
  haveI : FsNoErrAll := etcdFsNoErr
  ihave #Hread := srvDfCellQ_forget s γbe γlv γs _ _ _ true qd $$ Hcell
  ihave #Hready := bornDefrag_cell_ready (memberDataNU c d bl i) (image c d bl) sameImage L γd γf key
    (seamLbStar c d i L γf) s γbe γlv γs $$ Hread
  imodintro; iframe Hnc; iexists key, γs; iframe Hdir Hready Hcell
  ileft
  iframe Hp Hreg HB Hmem
  iexists g, u, r
  iframe Hstore Hv Hw Hm
  ipureintro; exact hg

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
