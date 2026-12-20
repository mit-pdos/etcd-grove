/- The snapshot walk uses the same directory, index and image store for both
   startup paths. Only the tickets depend on the recovered writer. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedInstallLinked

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

def memberPinStore (L : GooseLocalGS etcdDistGF) (γd γf : GName) (owner : Option GName)
    (δ : ApplyNames) (ic : Cluster → Prop) (p : GName) (key : Option GName := none) : SrvStore etcdDistGF :=
  let live := memberPinnedStore c d bl i L γd γf δ ic p key
  let tickets := match owner with
    | none => live
    | some ρw => memberRestartPinnedStore c d bl i L γd γf δ ρw ic p key
  { live with Tk := tickets.Tk, Tkn := tickets.Tkn }

theorem memberPinStore_none (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ic : Cluster → Prop) (p : GName) (key : Option GName := none) :
    memberPinStore c d bl i L γd γf none δ ic p key = memberPinnedStore c d bl i L γd γf δ ic p key := rfl

theorem memberPinStore_some (L : GooseLocalGS etcdDistGF) (γd γf ρw : GName)
    (δ : ApplyNames) (ic : Cluster → Prop) (p : GName) (key : Option GName := none) :
    memberPinStore c d bl i L γd γf (some ρw) δ ic p key =
      memberRestartPinnedStore c d bl i L γd γf δ ρw ic p key := rfl

/-- The read flag is unchanged when the physical backend is replaced. -/
theorem memberPin_read (L : GooseLocalGS etcdDistGF) (γd γf : GName) (owner : Option GName)
    (ic : Cluster → Prop) (p : GName) (δ : ApplyNames) (old J : Ino) (j : w64) (D : Data) (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := memberPinStore c d bl i L γd γf owner δ ic p key
    T.Tkn old J j D ⊢ ⌜δ.rd = true⌝ ∗ T.Tkn old J j D := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let S := memberPinnedStore c d bl i L γd γf δ ic p key
  have hread : S.Tkn old J j D ⊢ ⌜δ.rd = true⌝ ∗ S.Tkn old J j D := by
    simp only [S, memberPinnedStore, memberSelectedStoreAt]
    iintro ⟨%φ, %r, Hpin, #Hreg, Htk, %h, HB⟩
    isplitr; · ipureintro; exact h
    iexists φ, r
    iframe Hpin Hreg Htk HB
    ipureintro; exact h
  cases owner with
  | none => exact hread
  | some ρw =>
    simp only [memberPinStore_some, memberRestartPinnedStore]
    iintro (⟨Hp, #Hreg, Htk⟩ | Htk)
    · isimp only [memberRestartStore, bornSrvStore] at Htk
      icases Htk with ⟨Ht, %h, HB⟩
      isplitr; · ipureintro; exact h
      ileft
      iframe Hp Hreg
      simp only [memberRestartStore, bornSrvStore]
      iframe Ht HB
      ipureintro; exact h
    · icases hread $$ Htk with ⟨%h, Htk⟩
      isplitr; · ipureintro; exact h
      iright; iexact Htk

theorem memberPin_image (L : GooseLocalGS etcdDistGF) (γd γf : GName) (owner : Option GName)
    (ic : Cluster → Prop) (p : GName) (γ : ApplyNames) (old J : Ino) (j : w64) (D : Data) (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := memberPinStore c d bl i L γd γf owner γ ic p key
    T.Tkn old J j D ⊢ srvImageM (memberClD c d bl).γ j D ∗ T.Tkn old J j D := by
  cases owner with
  | none => exact memberPinned_image c d bl i L γd γf ic p γ old J j D key
  | some ρw => exact memberRestartPinned_image c d bl i L γd γf ρw ic p γ old J j D key

theorem memberPin_install (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (owner : Option GName) (ic : Cluster → Prop) (p : GName)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp etcdDistGF) (hlive : Robust.dbLive D)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let T := memberPinStore c d bl i L γd γf owner γ ic p key
    let Wlb := seamLbStar c d i L γf
    let path := config.backendPathOf C.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ dghostVar π.wr (DFrac.own 1) false -∗
      □ Wlb (uint.nat j) -∗ □ floorNz γf -∗
      (∃ m : Membership, confAt C.γ.cl (uint.nat j) m ∗ confRowW C.γ.cl j D m) -∗
      withBornWriteB γf key (T.Tkn old J j D) -∗
      |==> ∃ (g : DataGB) (ρ0 γt γc ρ gic gout : GName) (Qr : Ino → IProp etcdDistGF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp etcdDistGF),
        ⌜gnAtB g γf⌝ ∗ bootClosed g.γb ∗
        ghostVar p (1 : Qp).half ρ0 ∗ ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf C.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp etcdDistGF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp etcdDistGF)
            (Pr : BNames → GMap GoString BktData → IProp etcdDistGF) (Hk : BNames → Data → IProp etcdDistGF)
            (ψ : ApplyPhys) (Lk : TLink etcdDistGF) (s : ApplyState),
          inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh (futPhys π γB)) ∗ ghostVar p (1 : Qp).half ρ) -∗ withBornWriteB γf key (T.Tk γB i J j)) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf Wlb k))) := by
  cases owner with
  | none => exact memberPinned_install c d bl i L γd γf ic p γ π j J old D γo F hlive key
  | some ρw => exact memberRestartPinned_install c d bl i L γd γf ρw ic p γ π j J old D γo F hlive key

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
