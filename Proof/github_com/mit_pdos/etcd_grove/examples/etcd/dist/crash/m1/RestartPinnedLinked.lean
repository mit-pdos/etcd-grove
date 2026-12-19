/- A restart installs one writer from the recovered backend. After the first
   replacement the same store holds the ordinary pinned snapshot ticket. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseGeneration
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketUseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedRmLinked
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

/-- The registration issued by SetBackend selects the replacement arm. -/
theorem memberRestartPinned_replace (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ρw p : GName) (γB : BNames) (I J : Ino) (idx : w64) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    memberPinnedTk c d bl i L γd γf δ p γB I J idx ⊢
      memberRestartPinnedTk c d bl i L γd γf δ ρw p γB I J idx := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  iunfold memberRestartPinnedTk
  iright; iexact H

theorem memberRestartPinned_mono (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (s : Loc) (c0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s c0).TkMono := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γB I J k k' hle
  simp only [memberRestartPinnedSeam, RestartSeam.modeAt, memberRestartPinnedTk]
  iintro ⟨Ht, Hdd⟩
  icases Ht with (⟨Hp, #Hreg, Ht⟩ | Ht)
  · have h := memberRestart_mono c d bl i π a L γw γd γf δ ρw s c0 γB I J k k' hle
    simp only [memberRestartSeam, RestartSeam.modeAt] at h
    icases h $$ [$Ht $Hdd] with ⟨Ht, Hdd⟩
    iframe Hdd
    ileft; iframe Hp Hreg Ht
  · iframe Hdd
    iright
    iapply memberPinned_mono_ticket c d bl i L γd γf δ p γB I J k k' hle $$ Ht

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

theorem memberRestartPinned_eq (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (ic : Cluster → Prop) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat),
      let M := (memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s c0
      M.Mem s γr nid c0 →
      SrvLentAtEq M.Tk M.Rm M.Cb s γr nid (memberRestartPinnedStore c d bl i L γd γf δ ρw ic p) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s γr nid c0 M hM
  obtain ⟨-, hrm, hcb, hloc, himg, hidx⟩ :=
    memberRestart_eq c d bl i π a L γw γd γf δ ρw ic s γr nid c0 hM
  exact ⟨fun _ _ _ _ => rfl, hrm, hcb, hloc, himg, hidx⟩

abbrev memberRestartPinInst (p : GName) : ApplyNames → GName → SelInstG (GF := etcdDistGF) :=
  fun δ ρw L _ γd γf S => ∃ ic : Cluster → Prop, S = memberRestartPinnedStore c d bl i L γd γf δ ρw ic p

theorem memberRestartPinned_memOkSI (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (s : Loc) (j : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s j).memOkSI
      (memberRestartPinInst c d bl i p δ ρw L γw γd γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s' γr nid c0 hM
  have hM' := hM
  obtain ⟨rfl, rfl, ⟨r, hr⟩, -⟩ := hM'
  refine ⟨memberRestartPinnedStore c d bl i L γd γf δ ρw (fun cl => cl = c.γ.cl) p,
    ⟨memberRestartPinned_eq c d bl i π a L γw γd γf δ ρw p _ s' γr nid c0 hM,
      take_of_pinned L _ c0 (memberRestartPinned_take c d bl i L γd γf δ ρw _ p c0), _, rfl⟩, ?_, rfl⟩
  show γr.raft.raft.cl = c.γ.cl
  rw [hr]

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

/-- SaveSnap preserves both the generation and its pin. -/
theorem memberRestartPinned_floorT (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (s0 : Loc) (c0 : Nat)
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s0 c0
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (idx ai : w64),
      uint.Z ai ≤ uint.Z idx →
      ⊢ srvRmSup E ai M.Rm (srvSnapResL (some M) s E γA cl idx (TMf cl) (TMfh cl))
        (fun n => iprop(floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat n))) M.Cb M.Hn := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl idx ai hle
  unfold M
  simp only [srvRmSup, srvSnapResL, SrvLent.pathAt, SrvLent.offAt, memberRestartPinnedSeam, memberRestartSeam, memberRestartPinnedTk, RestartSeam.modeAt]
  iintro !> Hsync Hnz Hres Hnc
  icases Hres with ⟨%I, %J, %b, %al, %dd, %hbk, #Hst, Hbo, #Hal, #Hdd, Hp, #HdfOff, #Hbf, Htk, #Hpx⟩
  icases Htk with (⟨Hpin, #Hreg, Htk⟩ | Htk)
  · have h := memberRestart_floorT c d bl i π a L γw γd γf δ ρw s0 c0 TMf TMfh s E γA cl idx ai hle
    simp only [srvRmSup, srvSnapResL, SrvLent.pathAt, SrvLent.offAt, memberRestartSeam, RestartSeam.modeAt] at h
    imod h $$ Hsync Hnz [Hbo Hp Htk] Hnc with ⟨Hnc, Hres, Hown, Hrm⟩
    · iexists I, J, b, al, dd
      iframe Hst Hbo Hal Hdd Hp HdfOff Hbf Htk Hpx
      ipureintro; exact hbk
    imodintro
    iframe Hnc Hown Hrm
    icases Hres with ⟨%I', %J', %b', %al', %dd', %hbk', #Hst', Hbo', #Hal', #Hdd', Hp', #HdfOff', #Hbf', Htk', #Hpx'⟩
    iexists I', J', b', al', dd'
    iframe Hst' Hbo' Hal' Hdd' Hp' HdfOff' Hbf' Hpx'
    isplitr; · ipureintro; exact hbk'
    ileft; iframe Hpin Hreg Htk'
  · have h := memberPinned_floorT c d bl i π a L γw γd γf δ p s0 c0 TMf TMfh s E γA cl idx ai hle
    simp only [srvRmSup, srvSnapResL, SrvLent.pathAt, SrvLent.offAt, memberPinnedSeam, memberSelectedSeam, RestartSeam.modeAt] at h
    imod h $$ Hsync Hnz [Hbo Hp Htk] Hnc with ⟨Hnc, Hres, Hown, Hrm⟩
    · iexists I, J, b, al, dd
      iframe Hst Hbo Hal Hdd Hp HdfOff Hbf Htk Hpx
      ipureintro; exact hbk
    imodintro
    iframe Hnc Hown Hrm
    icases Hres with ⟨%I', %J', %b', %al', %dd', %hbk', #Hst', Hbo', #Hal', #Hdd', Hp', #HdfOff', #Hbf', Htk', #Hpx'⟩
    iexists I', J', b', al', dd'
    iframe Hst' Hbo' Hal' Hdd' Hp' HdfOff' Hbf' Hpx'
    isplitr; · ipureintro; exact hbk'
    iright; iexact Htk'

/-- A claim consumes the database bound, without issuing a snapshot receipt. -/
theorem memberRestartPinned_primary (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (ρw p : GName) (s0 : Loc) (c0 : Nat)
    -- (ledger "Amendment D1 item 6") at any batch-lock family: the sync reads only the stop channels' tag
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s0 c0
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (ai : w64) (Rest : IProp etcdDistGF),
      let T := srvSnapResL (some M) s E γA cl ai (TMf cl) (TMfh cl)
      floorNz γf ⊢ srvKVSyncedAt E ai -∗ (Rest ∗ T) -∗ |NC={⊤}=> (Rest ∗ T) ∗
        ∃ cap : GName, floorMem (memberDataNU c d bl i).γr cap ∗ monoNatLbOwn cap (uint.nat ai) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl ai Rest T
  iintro #Hnz #Hsync ⟨HR, HT⟩ Hnc
  ihave #Hrm := memberRestartPinned_floorT c d bl i π a L γw γd γf δ ρw p s0 c0 TMf TMfh s E γA cl ai ai (Int.le_refl _)
  iunfold srvRmSup at Hrm
  ihave Hn : M.Hn $$ []
  · iExactEq Hnz; rfl
  imod Hrm $$ Hsync Hn HT Hnc with ⟨Hnc, HT, #Hcap, -⟩
  imodintro; iframe Hnc HR
  isplitl [HT]
  · iexact HT
  iexists γf; iexact Hcap

theorem memberRestartPinned_rmT (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (ρw p : GName) (s0 : Loc) (c0 : Nat)
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvLent.rmOptTH TMf TMfh (some ((memberRestartPinnedSeam c d bl i π a L γw γd γf δ ρw p).modeAt s0 c0)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s E γA cl idx ai hle
  ihave #Hrm := memberRestartPinned_floorT c d bl i π a L γw γd γf δ ρw p s0 c0 TMf TMfh s E γA cl idx ai hle
  iunfold srvRmSup at Hrm
  iunfold srvRmSup
  iintro !> #Hsync Hn Hres Hnc
  imod Hrm $$ Hsync Hn Hres Hnc with ⟨Hnc, Hres, #Hcap, #Hsup⟩
  imodintro; iframe Hnc Hres Hsup
  iintro !>
  icases Hcap with ⟨-, #Hf⟩
  ihave Hsd : bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf ai $$ []
  · unfold bkImage.srvSnapSd; iright; iexact Hf
  iExactEq Hsd; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
