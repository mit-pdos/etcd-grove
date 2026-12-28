/- A restart installs one writer from the recovered backend. After the first
   replacement the same store holds the ordinary pinned snapshot ticket. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseGeneration
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketUseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseSpender
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedInstallLinked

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

def memberRestartPinnedTk (L : GooseLocalGS etcdDistGF) (γd γf : GName) (δ : ApplyNames) (ρw p : GName)
    (γB : BNames) (I J : Ino) (idx : w64) (key : Option GName := none) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((ghostVar p (1 : Qp).half ρw ∗ applyRegd δ ∗ memberRestartTk c d bl i L γd γf δ ρw γB I J idx key) ∨
    memberPinnedTk c d bl i L γd γf δ p γB I J idx key)

def memberRestartPinnedStore (L : GooseLocalGS etcdDistGF) (γd γf : GName) (δ : ApplyNames)
    (ρw : GName) (ic : Cluster → Prop) (p : GName) (key : Option GName := none) : SrvStore etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  { memberRestartStore c d bl i L γd γf δ ρw ic key with
    Tk := fun B I J a => memberRestartPinnedTk c d bl i L γd γf δ ρw p B I J a key
    Tkn := fun I J j D =>
      iprop((ghostVar p (1 : Qp).half ρw ∗ applyRegd δ ∗
          (memberRestartStore c d bl i L γd γf δ ρw ic key).Tkn I J j D) ∨
        (memberPinnedStore c d bl i L γd γf δ ic p key).Tkn I J j D) }

def memberRestartPinnedSeam (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let tk := fun B I J a => memberRestartPinnedTk c d bl i L γd γf δ ρw p B I J a none
  { memberRestartSeam c d bl i π a L γw γd γf δ ρw with
    rowOk := spenderRowOk (memberDataNU c d bl i).γr
    leaseWal := true
    Tk := tk
    TkS := fun s _ γB I J idx =>
      iprop(tk γB I J idx ∗ srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd) }

/-- Use the ticket half of the pin allocated for the timer at publication. -/
theorem memberRestartPinned_seed (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (s : Loc) (c0 : Nat)
    (γB : BNames) (I J : Ino) (idx : w64) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ghostVar p (1 : Qp).half ρw ∗ applyRegd δ ∗
      (memberRestartSeam c d bl i π a L γw γd γf δ ρw).TkS s c0 γB I J idx ⊢
      (memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).TkS s c0 γB I J idx := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [memberRestartPinnedSeam, memberRestartPinnedTk, memberRestartSeam]
  iintro ⟨Hp, #Hreg, Ht, Hdd⟩
  iframe Hdd
  ileft; iframe Hp Hreg Ht

theorem memberRestartPinned_take (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ρw : GName) (ic : Cluster → Prop) (p : GName) (c0 : Nat) (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    takePinned L (memberRestartPinnedStore c d bl i L γd γf δ ρw ic p key) c0 := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γB I J ai j hij hj
  simp only [memberRestartPinnedStore, memberRestartPinnedTk, memberRestartStore, memberPinnedStore,
    memberSelectedStore, selectedStore, bornSrvStore]
  iintro H1 H2 Htk Hsv Hp Hnc
  icases Htk with (⟨Hpin, #Hreg, Htk⟩ | Htk)
  · have h := memberRestart_take c d bl i L γd γf δ ρw ic c0 key γB I J ai j hij hj
    simp only [memberRestartStore, bornSrvStore] at h
    imod h $$ H1 H2 Htk Hsv Hp Hnc with ⟨Hnc, %D, %js, %src, Hout, Himg, Hheld⟩
    imodintro
    iframe Hnc
    iexists D, js, src
    iframe Himg Hheld
    ileft; iframe Hpin Hreg Hout
  · have h := memberPinned_take c d bl i L γd γf δ ic p c0 key γB I J ai j hij hj
    simp only [memberPinnedStore, memberSelectedStore, selectedStore, bornSrvStore] at h
    imod h $$ H1 H2 Htk Hsv Hp Hnc with ⟨Hnc, %D, %js, %src, Hout, Himg, Hheld⟩
    imodintro
    iframe Hnc
    iexists D, js, src
    iframe Himg Hheld
    iright; iexact Hout

/-- Read the image certificate without changing the ticket being renamed. -/
theorem memberRestartPinned_image (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (ρw : GName) (ic : Cluster → Prop) (p : GName) (γ : ApplyNames) (old J : Ino) (j : w64) (D : Data)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := memberRestartPinnedStore c d bl i L γd γf γ ρw ic p key
    T.Tkn old J j D ⊢ srvImageM (memberClD c d bl).γ j D ∗ T.Tkn old J j D := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [memberRestartPinnedStore]
  iintro (⟨Hpin, #Hreg, Htk⟩ | Htk)
  · isimp only [memberRestartStore, bornSrvStore, bornTakenAt] at Htk
    icases Htk with ⟨⟨%g, %u, %r, %γB, %h, Hstore, Hv, Hmember, Hwriter, Hip, Hmap, #Himg, Hrest⟩, HB⟩
    isplitr; · iExactEq Himg; rfl
    ileft
    iframe Hpin Hreg
    simp only [memberRestartStore, bornSrvStore, bornTakenAt]
    iframe HB
    iexists g, u, r, γB
    iframe Hstore Hv Hmember Hwriter Hip Hmap Himg Hrest
    ipureintro; exact h
  · icases memberPinned_image c d bl i L γd γf ic p γ old J j D key $$ Htk with ⟨Himg, Htk⟩
    iframe Himg
    iright; iexact Htk

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
