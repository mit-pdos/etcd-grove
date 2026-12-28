/- Guarded selected fresh bootstrap. The initial bucket predicate takes
one of the two cold halves. The caller retains the other half until the
initial rest image is complete. -/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistSelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISavedGH
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshInitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshHooksLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section proofFirstExistSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

private theorem firstGH_openOutMH_congrR {path : GoString} {γ γ' : BNames} {P P' : BParams}
    {W W' Pk Pk' Pkh Pkh' : BNames → IProp GF} {nf : Bool}
    {Qo Qo' : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr Pr' : BNames → GMap GoString BktData → IProp GF} {Hk Hk' : BNames → Data → IProp GF}
    (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ') (hPk : Pk γ = Pk' γ') (hPkh : Pkh γ = Pkh' γ')
    (hQo : Qo = Qo') (hPr : Pr γ = Pr' γ') (hHk : Hk γ = Hk' γ') :
    ⊢ storage.openOutMH path γ P W Pk Pkh nf Qo i0 md Pr Hk -∗
      storage.openOutMH path γ' P' W' Pk' Pkh' nf Qo' i0 md Pr' Hk' := by
  subst hγ hP hQo
  cases md with
  | plain => simp only [storage.openOutMH]; iintro H; iexact H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutMH]; rw [hW, hPk, hPkh, hPr, hHk]; iintro H; iexact H

open Fs in
private theorem firstGH_wp_syncBackendDir_outH (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk Pkh : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qo i0 md Pr Hk }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qo i0 md Pr Hk }} := by
  iintro %Φ ⟨#Hpkg, Hout⟩ HΦ
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · cases md with
    | plain =>
      isimp only [storage.openOutMH, backend.bPath, onFs_none hfs] at Hout
      icases Hout with ⟨Hf, -⟩; iexfalso; iexact Hf
    | crash KB IC Out gic gout γt gq hc1 hc2 =>
      isimp only [storage.openOutMH, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
  have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
  imod osLogLb_0 with #Hlb
  cases md with
  | plain =>
    isimp only [storage.openOutMH, backend.bPath, onFs_some hfs, backend.nameAtF] at Hout
    icases Hout with ⟨⟨%i, Hbi, %R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hopt⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutMH, backend.bPath, onFs_some hfs, backend.nameAtF]
    iframe Hopt; iexists i; iframe Hbi
    iexists R, config.snapDirOf cfg.DataDir', b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn; ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, Hqo, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF]
    iframe Hck Hqo Hino
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

open Fs in
private theorem firstGH_wp_syncBackendDir_outLH (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk Pkh : BNames → IProp GF} {nf : Bool}
    {Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qo i0 md Pr Hk ∗ bootSyncLaw md Qo Qs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutMH (config.backendPathOf cfg.DataDir') γ P W Pk Pkh nf Qs i0 md Pr Hk }} := by
  cases md with
  | plain =>
    iintro %Φ ⟨#Hpkg, Hout, -⟩ HΦ
    wp_apply (firstGH_wp_syncBackendDir_outH hSBD cfg hdd (Qo := Qo)) $$ [$Hpkg $Hout] as Hout
    iapply HΦ; simp only [storage.openOutMH]; iexact Hout
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    iintro %Φ ⟨#Hpkg, Hout, Hlaw⟩ HΦ
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · isimp only [storage.openOutMH, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
    obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
    isimp only [bootSyncLaw, hfs] at Hlaw
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, ⟨%oc, Hqo⟩, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    imod Hlaw $$ Hqo with ⟨%n, #Hlb, Hw⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc n hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, #Hcm⟩
    iapply HΦ
    isimp only [storage.openOutMH, onFs_some hfs, backend.nameDirF]
    iframe Hck Hino
    isplitl [Hw]
    · iexists oc; iapply Hw $$ Hcm
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

/-- Generic `SetBackend.specNC` boot-swap combinator (local copy to keep Proof tier disjoint from `BootstrapBackendVseSel`). -/
private theorem firstSel_wp_ci_swapBoot_au (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (CP : w64 → w64 → w64 → IProp GF)
    (γ : ApplyNames) (ci : Loc) (s s' : ApplyState) (π' : ApplyPhys) (j : Nat) (γc : GName)
    (b be : GoInterface) (rt x : w64)
    (hk' : s'.k = W64 0) (hps' : s'.pending = false) (hok : stOk (γ.withPh π') s')
    (hle : uint.Z (ciEff γ s.k) ≤ uint.Z π'.m0.1) (hp' : s'.p = π'.m0.1) (Lk : TLink GF := TLink.triv)
    (P_in P_out : IProp GF) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI ci γ.ci CP ∗ inv applyN (consInv γ TRow.triv Lk) ∗ bootTok γ ∗ ghostVar γ.mt (1 : Qp).half x ∗
        ciOwner ci b ∗ ciRaftTerm γ.ci rt ∗
        ghostVar π'.mt (1 : Qp).half π'.m0.1 ∗ lsOwn π' ∗ token γc ∗
        monoListIdxOwn γ.fut j (π', γc) ∗ P_in ∗
        (P_in -∗ |NC={⊤ \ ↑ciN, E_swap}=>
          applyThread γ s ∗ dghostVar π'.wr (DFrac.own 1) false ∗
          (ghostVar γ.cur (1 : Qp).half.half π' ={E_swap, ⊤ \ ↑ciN}=∗ P_out))) -∗
      (applyThreadQ (γ.withPh π') (1 : Qp).half.half s' ∗ applyRegd (γ.withPh π') ∗ futStash π' ∗
        bootTok γ ∗ ciOwner ci be ∗ ciRaftTerm γ.ci rt ∗ P_out -∗ Φ #()) -∗
      WP (App (Val (ci @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty @!! go!"SetBackend"))
        (Val #be)) {{ Φ }} := by
  iintro %Φ ⟨#Hpkg, #Hci, #Hinv, Htok, Hx, Hown, Hrt, Hmt, Hls, Htc, #Hidx, Hpin, Hswap⟩ HΦ
  iapply (hSBNC ci γ.ci CP b be rt) $$ [Hown Hrt] [HΦ Htok Hx Hmt Hls Htc Hpin Hswap]
  · iframe Hpkg Hci Hown Hrt
  iintro Hnc
  imod Hswap $$ Hpin Hnc with ⟨Hnc, Hst, Hwr', Hclose⟩
  imod (ci_swap_bootR_E E_swap hE_swap γ s s' π' j γc
      iprop(|={E_swap, ⊤ \ ↑ciN}=> ciOwner ci be -∗ ciRaftTerm γ.ci rt -∗ Φ #())
      x hk' hps' hok hle hp' Lk)
    $$ Hinv Htok Hx Hst Hmt Hwr' Hls Htc Hidx [HΦ Hclose] with ⟨%k0, Hk, Hkback⟩
  · iintro Hst' #Hreg' Hfs' Htok
    icases (applyThread_splitQ (γ.withPh π') s').1 $$ Hst' with ⟨HstQ, HcurQ⟩
    imod Hclose $$ HcurQ with Hpout
    imodintro
    iintro Hown Hrt
    iapply HΦ
    iframe HstQ Hreg' Hfs' Htok Hown Hrt Hpout
  imodintro
  iframe Hnc
  iexists k0
  iframe Hk
  iintro Hk0
  imod Hkback $$ Hk0 with Hres
  imod Hres with Hres
  imodintro; iexact Hres

set_option maxHeartbeats 16000000
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

open etcd_dist.Skel srvApi

namespace etcd_dist.Skel
open mvcc.api

/-- The unconsumed part of the image split. The storage client can finish
the open once it has the image proof, reader pool and hook registration. -/
def freshStorageReserve (bk : mvcc.KBReal) (Pk : IProp GF) (D : Data)
    (Pr : GMap GoString BktData → IProp GF) : IProp GF :=
  iprop(∀ (L : mvcc.Log) (c : Int) (u : Bool), □ (∀ γ b', mvcc.keySized γ bk.P b') ∗ mvccImage D L c u ∗
    backend.isBackend bk.γB bk.P (mvccW bk.gx) Pk bk.be Pr ∗ rdPool bk.γB bk.P bk.be ∗
    rdStock bk.γB bk.P bk.be ∗ dlInit bk.γB ∗ srSlot bk.γB bk.be ∗
    mvccWReg bk.gx ∗ mvcc.rbUpdAllFor bk.γB Pr ∗ wbTok bk.γB ∗ wbTok bk.γB ∗
    □ (⧗ 1 ={⊤}=∗ wbTok bk.γB) ∗ storageRest (etcdStorage bk) ={⊤}=∗
    mvcc.prStamp bk.gx Pr ∗ mvccStorageForPre bk Pk L c u D ∗ rdTok bk.γB bk.P bk.be ∗ rdTok bk.γB bk.P bk.be)

/-- The observer reads only the physical names and parameters. Turning on
compaction for New leaves the previously allocated phase invariant intact. -/
private theorem freshPhaseState_cm (g : GName) (γr : ReadNames) (π : ApplyPhys)
    (d : mvcc.KBReal) (D : Data) (γs : KVSNames) (lw gr ρ : GName) :
    freshPhaseState (GF := GF) incomingN g (freshPhaseShares π d D γs lw)
      (freshPhasePermission γr d ρ γs lw gr) =
    freshPhaseState incomingN g (freshPhaseShares π {d with cm := true} D γs lw)
      (freshPhasePermission γr {d with cm := true} ρ γs lw gr) := by
  have hL : freshPhaseShares (GF := GF) π d D γs lw =
      freshPhaseShares π {d with cm := true} D γs lw := by funext i; cases i <;> rfl
  have hF : freshPhasePermission (GF := GF) γr d ρ γs lw gr =
      freshPhasePermission γr {d with cm := true} ρ γs lw gr := by funext i; cases i <;> rfl
  rw [hL, hF]

/-- After the open the backend view can replace the spare mirror half.
SetBackend needs this mirror to update the apply invariant. -/
theorem freshPhase_install (γr : ReadNames) (π : ApplyPhys) (γB : BNames) (gx : GName)
    (lim : w64) (D : Data) (γs : KVSNames) (lw gr ρ : GName) (b : Loc)
    (Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (h0 : 0 < sint.Z lim) (h1 : sint.Z lim ≤ 2 ^ 57) :
    let d := {bootKB γB b gx lim with cm := true}
    freshPhaseTicket γr π (bootKB γB null gx lim) D γs lw gr ρ .unopened ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      bViewC γB 1 (vData (bootP lim) (D, ⟨∅, W64 0⟩)) true ∗ fkCl γB (bootP lim) D ={⊤}=∗
    ghostVar π.mt (1 : Qp).half π.m0.1 ∗ freshPhaseTicket γr (futPhys π γB) d D γs lw gr ρ .installed ∗
      freshStorageReserve d Pk D Pr ∗ hvV γB (hvWInit (bootP lim) D) := by
  intro d
  let L := freshPhaseShares (GF := GF) (futPhys π γB) d D γs lw
  let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
  haveI : ∀ g, Persistent (freshPhaseState incomingN g L F) := by
    intro g; unfold freshPhaseState; infer_instance
  obtain ⟨hbr, _, _, _, _, hlp, _⟩ := bootKB_P γB b gx lim h0 h1
  iintro ⟨Hticket,Hun,Hv,Hfk⟩
  icases fkCl_hvV_keep γB (bootP lim) D $$ Hfk with ⟨Hfk,#Hhv⟩
  icases etcdStorage_openM.reserve_preForStamped d Pk D Pr hbr hlp rfl $$ [Hv Hfk] with ⟨Hw,Hopen⟩
  · isplitl [Hv]; · iExactEq Hv; rfl
    iExactEq Hfk; rfl
  iunfold freshPhaseTicket at Hticket
  icases Hticket with ⟨%gp,Hi,Hg⟩
  ihave #Hi : freshPhaseState incomingN gp L F $$ [Hi]
  · isimp only [freshPhaseState_bootKB gp γr π γB gx lim D γs lw gr ρ b,
        freshPhaseState_cm gp γr (futPhys π γB) (bootKB γB b gx lim) D γs lw gr ρ] at Hi
    iExactEq Hi; rfl
  imod freshPhaseState_exchange incomingN ⊤ CoPset.subseteq_top gp L F .unopened .installed
    $$ [$Hi $Hg] with ⟨Hmt,Hback⟩
  imod Hback $$ [Hun Hw] with Hg
  · simp only [L, F, freshPhaseShares, freshPhasePermission]; iframe Hun Hw
  imodintro
  iframe Hhv
  isplitl [Hmt]; · iExactEq Hmt; rfl
  isplitl [Hg]
  · iunfold freshPhaseTicket; iexists gp; iframe Hi Hg
  iExactEq Hopen; rfl

/-- Guarded backend output after the timer has taken its share of the
initial view. The hook flag and the storage continuation remain available. -/
def freshBootBackendNew (G : BNames → Data → IProp GF)
    (TM TMh : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
    (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : Data) (t : Option Fs.Ino)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) : IProp GF :=
  let Pk := batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (Q d.γB))
  let Pkh := batchLockInv γA (TMh γA.ph d.γB d.P (Ir d.γB) (Q d.γB))
  iprop(isBackendSG (G d.γB) d.γB d.P (mvccW d.gx) Pk Pkh iprop(True) d.be Pr Hk ∗
    isStopChansMG (G d.γB) d.γB d.P (mvccW d.gx) Pk d.be t Pr ∗ bootLeft N d.γB ∗
    freshStorageReserve {d with cm := true} Pk D Pr ∗ plHook d.γB func.nil ∗
    rbOwnIn d.γB (fun _ => True) (rbData d.P D) ∗ backendReaderTokens rdSlotsN d.γB d.P d.be ∗
    dlInit d.γB ∗ hvV d.γB (hvWInit d.P D) ∗ srSlot d.γB d.be ∗ rbClaimToks d.γB d.P (fun _ => True) ∗
    okCl d.γB d.P D ∗ dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (claimOfP d.P D))

end etcd_dist.Skel

/-- The opener establishes the timer's commit law from the spare mirror
half. Its return value includes the storage reserve and installed phase. -/
abbrev bootstrapBackend.specFirstFreshWriter (E_swap : CoPset) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (c : DataNU) (γr : ReadNames) (γs : KVSNames) (k0 : Nat) (lw g γl γc γb ρ gic gout γt : GName) (r : Option Nat)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Fx : IProp GF)
    (D0 : backend.Data)
    (Qc0 Qo0 Qs0 Qo0Out Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop),
  γr.raft = ⟨c.γ, [], W64 0⟩ → kvPin c.γ γr.kv →
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  let cl := c.cl
  let R := monoNatLbOwn (GF := GF) γb 2
  let G_f := fun (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) =>
    openingGate (GF := GF) 2 γb (γ.withPh (futPhys π γB))
  let CP := fun gb => ciSavedFreshAt (GF := GF) gb lw cl
  let Lk := writerLink (GF := GF) (gatedLink 2 γb (writeLink (revisionLink γr lw))) γr k0 γl
  let TM := freshClaimRow cl none lw Ir Q
  let TMh := heldClaimRow (freshRtMeta cl none lw) lw Ir Q
  let Pr := fun γ : ApplyNames => freshRestPr (GF := GF) γr k0 γ.ph.ls lw g
  let hook := fun (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (S : Data) =>
    iprop(openedHk (GF := GF) 2 γb γr k0 γ π (bootP (storage.openLimit cfg)) γB S ∗
      applyRegd (γ.withPh (futPhys π γB)))
  let mf := fun (γ : ApplyNames) (π : ApplyPhys) =>
    freshPendingMd (GF := GF) g c γc γb ρ r γ π (1 : Qp).half.half gic gout γt
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ∗ freshRestCold g ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
          dghostVar π0.wr (DFrac.own 1) false -∗
          ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0
              (Qc0 γ0 π0) (Qo0 γ0 π0) P W Pk (mf γ0 π0)) ∗
        dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        (∀ γ0 π0, bootSyncLaw (mf γ0 π0) (Qo0 γ0 π0) (Qs0 γ0 π0)) ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (io : Fs.Ino) (gx : GName)
            (Hk : backend.BNames → backend.Data → IProp GF) (b : Bool),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
            (fun _ => mvcc.api.mvccW gx)
            (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
            cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
            (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk -∗
          ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
          |NC={⊤ \ ↑ciN, E_swap}=>
            applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
            (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
              storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
                (fun _ => mvcc.api.mvccW gx)
                (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                  (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
                (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
                cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
                (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (gBoot : GName) (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (γA : ApplyNames)
          (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          lastWriteHalf π0.q π0.m0.1 ∗
          bootSeal gBoot (W64 0) ∗
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ γA = γ0.withPh (futPhys π0 d.γB) ∧
            d.P = bootP (storage.openLimit cfg) ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜Hk = hook γ0 π0⌝ ∗
          bootBackendRowsQGTM cfg bk γA (1 : Qp).half.half cil d cl R (CP gBoot) (Lk := Lk) (rd := true)
            (Hp := storage.openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB)))
              (fun γB => batchLockInv γA (TMh γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0)) i0 (mf γ0 π0)
              (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          (freshPhaseTicket γr γA.ph {d with cm := true} D γs lw g ρ .installed ∗
            freshSnapshot γr {d with cm := true}
              (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (Q d.γB))) (Pr γA)) ∗
          freshBootBackendNew (G_f γ0 π0) TM (TMh γA) N γA d D ((mf γ0 π0).at i0).tagOf
            (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 ∗ £ 1 }}

/-- `specFirstFreshWriter` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec`, up to the shape of the arm (p2-su-err). -/
abbrev bootstrapBackend.specFirstFreshWriterErr (Er : GoInterface → IProp GF) (E_swap : CoPset) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (c : DataNU) (γr : ReadNames) (γs : KVSNames) (k0 : Nat) (lw g γl γc γb ρ gic gout γt : GName) (r : Option Nat)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (Fx : IProp GF)
    (D0 : backend.Data)
    (Qc0 Qo0 Qs0 Qo0Out Qs0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (xb : Prop),
  γr.raft = ⟨c.γ, [], W64 0⟩ → kvPin c.γ γr.kv →
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  bootQMono Q →
  ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
  let cl := c.cl
  let R := monoNatLbOwn (GF := GF) γb 2
  let G_f := fun (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) =>
    openingGate (GF := GF) 2 γb (γ.withPh (futPhys π γB))
  let CP := fun gb => ciSavedFreshAt (GF := GF) gb lw cl
  let Lk := writerLink (GF := GF) (gatedLink 2 γb (writeLink (revisionLink γr lw))) γr k0 γl
  let TM := freshClaimRow cl none lw Ir Q
  let TMh := heldClaimRow (freshRtMeta cl none lw) lw Ir Q
  let Pr := fun γ : ApplyNames => freshRestPr (GF := GF) γr k0 γ.ph.ls lw g
  let hook := fun (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (S : Data) =>
    iprop(openedHk (GF := GF) 2 γb γr k0 γ π (bootP (storage.openLimit cfg)) γB S ∗
      applyRegd (γ.withPh (futPhys π γB)))
  let mf := fun (γ : ApplyNames) (π : ApplyPhys) =>
    freshPendingMd (GF := GF) g c γc γb ρ r γ π (1 : Qp).half.half gic gout γt
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ∗ freshRestCold g ∗
      (⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
          dghostVar π0.wr (DFrac.own 1) false -∗
          ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0
              (Qc0 γ0 π0) (Qo0 γ0 π0) P W Pk (mf γ0 π0)) ∗
        dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        (∀ γB : backend.BNames, Q γB (W64 0)) ∗
        (∀ γ0 π0, bootSyncLaw (mf γ0 π0) (Qo0 γ0 π0) (Qs0 γ0 π0)) ∗
        □ (∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (io : Fs.Ino) (gx : GName)
            (Hk : backend.BNames → backend.Data → IProp GF) (b : Bool),
          inv applyN (consInv γ0 TRow.triv Lk) -∗
          storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
            (fun _ => mvcc.api.mvccW gx)
            (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
              (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
            (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
            cfg.UnsafeNoFsync' (bootQoS b (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
            (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk -∗
          ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState) -∗
          |NC={⊤ \ ↑ciN, E_swap}=>
            applyThread γ0 ⟨W64 0, W64 0, W64 0, false⟩ ∗ dghostVar π0.wr (DFrac.own 1) false ∗
            (ghostVar γ0.cur (1 : Qp).half.half (futPhys π0 γB) ={E_swap, ⊤ \ ↑ciN}=∗
              storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
                (fun _ => mvcc.api.mvccW gx)
                (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
                  (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
                (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
                cfg.UnsafeNoFsync' (bootQoS b (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
                (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (Er err ∗ ⌜xb⌝) ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (gBoot : GName) (bk : bootstrappedBackend) (γ0 : ApplyNames) (π0 : ApplyPhys) (γA : ApplyNames)
          (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
          (Hk : backend.BNames → backend.Data → IProp GF),
          lastWriteHalf π0.q π0.m0.1 ∗
          bootSeal gBoot (W64 0) ∗
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ γA = γ0.withPh (futPhys π0 d.γB) ∧
            d.P = bootP (storage.openLimit cfg) ∧ bootBackendData γA d D
            ∧ (bk.beExist' = false → D0 = ∅) ∧ (bk.beExist' = true → xb)⌝ ∗ ⌜Hk = hook γ0 π0⌝ ∗
          bootBackendRowsQGTM cfg bk γA (1 : Qp).half.half cil d cl R (CP gBoot) (Lk := Lk) (rd := true)
            (Hp := storage.openOutMH (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (TM γA.ph γB d.P (Ir γB) (Q γB)))
              (fun γB => batchLockInv γA (TMh γA γA.ph γB d.P (Ir γB) (Q γB))) cfg.UnsafeNoFsync'
              (bootQoS bk.beExist' (Qo0Out γ0 π0) (Qs0Out γ0 π0)) i0 (mf γ0 π0)
              (fun _ => Pr γA) (fun _ => Hk d.γB)) ∗
          (freshPhaseTicket γr γA.ph {d with cm := true} D γs lw g ρ .installed ∗
            freshSnapshot γr {d with cm := true}
              (batchLockInv γA (TM γA.ph d.γB d.P (Ir d.γB) (Q d.γB))) (Pr γA)) ∗
          freshBootBackendNew (G_f γ0 π0) TM (TMh γA) N γA d D ((mf γ0 π0).at i0).tagOf
            (Ir := Ir) (Q := Q) (Pr := Pr γA) (Hk := Hk d.γB) ∗
            backend.wbTok d.γB ∗ £ 1 ∗ £ 1 }}

/-- At `errNe`: from the older statement. -/
theorem bootstrapBackend.specFirstFreshWriterErr_errNe (E_swap : CoPset)
    (h : bootstrapBackend.specFirstFreshWriter (GF := GF) (hG := hG) E_swap) :
    bootstrapBackend.specFirstFreshWriterErr errNe (GF := GF) (hG := hG) E_swap := by
  intro _ _ c γr γs k0 lw g γl γc γb ρ gic gout γt r cfg N Ir Q Fx D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hra hpin hdd hcfg hN hdbo hQm hEx
  iintro %Φ Hpre HΦ
  wp_apply (h c γr γs k0 lw g γl γc γb ρ gic gout γt r cfg N Ir Q Fx D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hra hpin hdd hcfg hN hdbo hQm hEx) $$ Hpre as %bkl %err Hr
  iapply HΦ
  icases Hr with (%h1 | Hr)
  · ileft
    isplitr
    · ipureintro; exact h1.1
    · ipureintro; exact h1.2
  · iright
    iexact Hr

/-- And back. -/
theorem bootstrapBackend.specFirstFreshWriter_of_err (E_swap : CoPset)
    (h : bootstrapBackend.specFirstFreshWriterErr errNe (GF := GF) (hG := hG) E_swap) :
    bootstrapBackend.specFirstFreshWriter (GF := GF) (hG := hG) E_swap := by
  intro _ _ c γr γs k0 lw g γl γc γb ρ gic gout γt r cfg N Ir Q Fx D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hra hpin hdd hcfg hN hdbo hQm hEx
  iintro %Φ Hpre HΦ
  wp_apply (h c γr γs k0 lw g γl γc γb ρ gic gout γt r cfg N Ir Q Fx D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb hra hpin hdd hcfg hN hdbo hQm hEx) $$ Hpre as %bkl %err Hr
  iapply HΦ
  icases Hr with (⟨%h1, %h2⟩ | Hr)
  · ileft
    ipureintro; exact ⟨h1, h2⟩
  · iright
    iexact Hr


set_option maxRecDepth 100000 in
/-- `bootstrapBackend.wp_proofFirstFreshWriter` for any predicate of the error (p2-su-err). -/
theorem bootstrapBackend.wp_proofFirstFreshWriterErr (Er : GoInterface → IProp GF) [HasExt reflectExt]
    (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hcommit : mvcc.api.mvccImage_commit.law (GF := GF))
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInGHWith (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) true)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.specErr Er (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstFreshWriterErr Er (GF := GF) (hG := hG) E_swap := by
  intro _ _ c γr γs k0 lw g γl γc γb ρ gic gout γt r cfg N Ir Q Fx D0 Qc0 Qo0 Qs0 Qo0Out Qs0Out xb
    hra hpin hdd hcfg hN hdbo hQm hEx cl R G_f CP Lk TM TMh Pr hook mf
  wp_start as ⟨#Hzlg, Hfg, #Hvoff, #Htp, #Hlog, #Hlb, Hcold,
    ⟨%hpre, Hfx, HnewF, Hun, HQ, Hlaw, #Hswap0⟩, HLB, HIr⟩
  wp_auto
  wp_apply (lc := 3) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hEx $$ [$Hfupkg $Hfx] as %beE ⟨Hfx, %hbeE⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (begin_cursor (GF := GF)) with ⟨%gBoot, Hcur⟩
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (CP gBoot greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH R cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D0)) with ⟨%γck0, Hck0⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat (W64 0))) with ⟨%γls0, Hls0, HlsP⟩
  imod incomingWrites_alloc (GF := GF) lw (W64 0) with ⟨%γq0,Hwrites⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := true) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (W64 0, W64 0), γmt0, γmt0, γmt0, none, γck0, γls0, γq0, γmt0, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HesPkg4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  have hMS0 := bootstrapBackend.metaSnap.lawAt_TM_of_lawAtG_TM hMS
  ihave #HmSAll : iprop(□ ∀ TM' : ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF,
      srvMetaSnap cl γ0 TM') $$ []
  · iintro !> %TM'
    iunfold srvMetaSnap
    iapply (bootstrapBackend.metaSnap.rowsAt_TM (bootstrapBackend.metaSnap.lawAt_TM_of_lawAtG_TM hMS) TM' γ0 hγrd Lk)
    iframe Hinv HesPkg4
  have hm0 : metaIs D0 π0.m0 := bkPreImage_metaIsSel hpre
  have hr0 : metaRaftTermOf D0 = π0.rk0 := bkPreImage_rkSel hpre
  have hclaim : (bootP (storage.openLimit cfg)).hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    dsimp only [backend.BParams.hk, bootP]
    decide
  have hrs0 : π0.rs = γ0.ci.rs := by rw [hγci]
  ihave ⟨Hlwh0,Hinit⟩ := freshRest_openInit Hp Hr hfresh γr k0 lw g γl γ0 π0 γs
    (storage.openLimit cfg) D0 gx Ir Q c γc γb ρ gic gout γt r
    hMS0 hγrd hm0 hr0 hrs0 hciK hclaim hpre hlim0 hlim1 hra hpin
    $$ Hcold Hlb HlsP HesPkg4 Hinv Hpd0 Hmt0a Hck0 HlateW HIr HQ Hwrites Hlog Hmt0b
  ihave #HisCI0 : isCI cil γ0.ci (CP gBoot γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  let Hk := hook γ0 π0
  icases openingGate_preCreate 2 γb γ0 π0 D0 hm0 hpre with ⟨#Hidx0,-⟩
  ihave #HhkR := openSeed_hooksGuarded_freshHeld 2 gBoot γb cl γ0 π0 cil (bootP (storage.openLimit cfg))
    (mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP hclaim γr k0 lw γl g Ir Q hQm
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv $Hlog $Hidx0]
  iunfold applyThread at Hst
  icases Hst with ⟨Hs0, Hcu0⟩
  iunfold curOwn at Hcu0
  let K := fun γ : BNames => iprop(snapOpenKR_TM TM γ0 π0 (bootP (storage.openLimit cfg)) D0
          (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => freshRestPr γr k0 π0.ls lw g) γ ∗
        freshPhaseTicket γr π0 (bootKB γ null gx (storage.openLimit cfg)) D0 γs lw g ρ .unopened ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackendG (G_f γ0 π0 γ) γ (bootP (storage.openLimit cfg)) W
            (batchLockInv (γ0.withPh (futPhys π0 γ)) (TM (futPhys π0 γ) γ (bootP (storage.openLimit cfg)) Ir' Q'))
            b (Pr (γ0.withPh (futPhys π0 γ))) -∗
          metaSlot γ (bootP (storage.openLimit cfg)) b -∗
          applyMetaAt (γ0.withPh (futPhys π0 γ)) γ (bootP (storage.openLimit cfg)) b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b))
  let Pk := incomingPk γ0 π0 (bootP (storage.openLimit cfg)) TM
  let Pkh := incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q
  obtain ⟨Seed, hSeed, hPass⟩ := freshSnapshot_handoff hcommit gx (storage.openLimit cfg) γr
    k0 π0.ls lw g hpin.1 Pk Pkh K Hk D0 (freshPendingKB g c γc γb ρ r γ0 π0 (1 : Qp).half.half)
    (kbStageIC c γb) (pendingOut ρ γc) gic gout γt (gqOf γt) (fun _ _ => inferInstance)
  wp_apply (hOB (G_f γ0 π0) cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D0
      (fun _ => mvcc.api.mvccW gx) Pk Pkh
      (fun γ => iprop(K γ ∗ freshSnapshot γr {bootKB γ null gx (storage.openLimit cfg) with cm := true}
        (Pk γ) (freshRestPr γr k0 π0.ls lw g)))
      (mf γ0 π0) (Qc0 γ0 π0) (Qo0 γ0 π0)
      (fun _ => freshRestPr γr k0 π0.ls lw g) Hk
      (incomingHeld_release true cl none γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
      (fun γ => iprop(K γ ∗ Seed γ)) hPass)
      $$ [Hfx Hlc1 HnewF Hcu0 Hwr0 Hinit Hfg]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfx Hlc1 HnewF Hcu0 Hwr0]
    · iapply HnewF $$ Hfx Hlc1 %γ0 %π0 Hinv Hcu0 Hwr0
    iunfold storage.openPreRGH
    iframe Hfg Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 (bkImage.svKeyOk_of_preImage hpre), rfl, hdd⟩
    isplitr; · iExactEq HhkR; rfl
    iintro %i0 %γ ⟨Hhk, Hhkc, Hbf⟩
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAtG_TM hMS TM γ0 hγrd Lk
      (Pr (γ0.withPh (futPhys π0 γ))) $$ [$Hinv $HesPkg4]
    icases HmSP $$ %(futPhys π0 γ) %γ %(bootP (storage.openLimit cfg)) %D0 [] Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
    · ipureintro; exact ⟨hciK, hm0, hr0, rfl, rfl, rfl⟩
    imod Hinit $$ %i0 %γ [Hhk Hhkc Hbf] with ⟨HW, HPk, HK, Hphase, Hic, HPr, HG, Hhl⟩
    · iframe Hhk Hhkc Hbf
    imod hSeed γ $$ [$Hlog $HPr] with ⟨HPr, Hseed⟩
    imodintro
    dsimp only [K, Pk, Pkh]
    iframe HW HPk Hic HPr HG Hhl Hseed
    iframe HK Hphase
    iintro %Ir' %Q' %W %b' Hb Hsl
    iapply HmW $$ %(G_f γ0 π0 γ) %Ir' %Q' %W %b' Hb Hsl
  (try wp_auto)
  iunfold backend.newPostKMGInH at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnBS : backend.isBackendSG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (batchLockInv (γ0.withPh (futPhys π0 γB)) (TMh (γ0.withPh (futPhys π0 γB)) (futPhys π0 γB) γB
        (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b (Pr (γ0.withPh (futPhys π0 γB))) (Hk γB) $$ []
  · iExactEq HnBS; rfl
  ihave #HnSC : backend.isStopChansMG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh (futPhys π0 γB)) (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      b ((mf γ0 π0).at io).tagOf (Pr (γ0.withPh (futPhys π0 γB))) $$ []
  · iExactEq HnSC; rfl
  ihave #HnB := backend.isBackendSG_isBackendG (G_f γ0 π0 γB) _ _ _ _ _ _ _ _ $$ HnBS
  icases HnK with ⟨HnK, Hsnapshot⟩
  isimp only [K] at HnK
  icases HnK with ⟨HnK, Hphase, HmetaN⟩
  iunfold snapOpenKR_TM at HnK
  icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  ihave Hlaw0 := Hlaw $$ %γ0 %π0
  wp_join iprop("Hpath" ∷ storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
      cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath Hlaw0 err] as ⟨Hpath, err⟩
  · have hbe : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    iframe err
    have hq : bootQoS true (Qo0 γ0 π0) (Qs0 γ0 π0) = Qo0 γ0 π0 := by funext x; rfl
    rw [hq]
    iExactEq Hpath; rfl
  · have hbe : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
    subst hbe
    wp_apply (firstGH_wp_syncBackendDir_outLH hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw0] as Hpath
    (try wp_auto)
    wp_join_done
  let π' := futPhys π0 γB
  imod freshPhase_install γr π0 γB gx (storage.openLimit cfg) D0 γs lw g ρ b
    (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
    (Pr (γ0.withPh π')) hlim0 hlim1 $$ [$Hphase $Hun $HnV $HnFk]
    with ⟨Hmt0b,Hphase,Hreserve,#Hhv⟩
  ihave Hphase : iprop(freshPhaseTicket γr π' {bootKB γB b gx (storage.openLimit cfg) with cm := true}
      D0 γs lw g ρ .installed ∗ freshSnapshot γr {bootKB γB b gx (storage.openLimit cfg) with cm := true}
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (Pr (γ0.withPh π'))) $$ [Hphase Hsnapshot]
  · isplitl [Hphase]; · iExactEq Hphase; rfl
    iExactEq Hsnapshot; rfl
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (firstSel_wp_ci_swapBoot_au hSBNC E_swap hE_swap (CP gBoot γ0.reg γ0.dn) γ0 cil
      ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, W64 0, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl
      ⟨by simp [ciEff, π', π0], by simp [ciEff, π', π0]⟩ (by simp [ciEff, hγm0, π', π0])
      (by first | rfl | simp [π', π0]) Lk
      iprop(storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
          cfg.UnsafeNoFsync' (bootQoS beE (Qo0 γ0 π0) (Qs0 γ0 π0)) io (mf γ0 π0)
          (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
        ghostVar γ0.st (1 : Qp).half (⟨W64 0, W64 0, W64 0, false⟩ : ApplyState))
      (storage.openOutMH (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
        cfg.UnsafeNoFsync' (bootQoS beE (Qo0Out γ0 π0) (Qs0Out γ0 π0)) io (mf γ0 π0)
        (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk))
    $$ [Hown Hrt0 Hmt0b Hls' Htcf Hbtok HmtP Hpath Hs0] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0, Hpath⟩
  · iframe HisCI0 Hinv Hown Hrt0 Hls' Htcf Hidxf Hbtok HmtP Hpath Hs0
    isplitl [Hmt0b]; · iexact Hmt0b
    iintro ⟨Hp, Hs⟩
    iapply Hswap0 $$ %γ0 %π0 %γB %io %gx %Hk %beE Hinv Hp Hs
  (try wp_auto)
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) _ _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · isplitl [Hwb1]
    · iunfold backend.wbTok; iexact Hwb1
    · iintro !> %st Hg; iapply openingGate_createMeta 2 γb (γ0.withPh π') st $$ Hg
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  -- Actual zero/load case at `CP gBoot γ0.reg γ0.dn`: `π'.m0.1 = 0`, no `latePublished` or `srvRtCert` needed
  wp_apply (wp_ci_getAtQ (Rw := TRow.triv) hCIg (CP gBoot γ0.reg γ0.dn) (γ0.withPh π')
      (1 : Qp).half.half cil γB (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, W64 0, W64 0, false⟩
      rfl (Lk := Lk) (M := bootTok γ0) (hM := lkMoveK_boot (γ0.withPh π') Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ileft; ipureintro; intro _; simp [π', π0]
  -- Seal `bootCursor gBoot 0` at `boot_end`, producing `bootSeal gBoot (W64 0)`
  imod finish_cursor γ0 Lk gBoot $$ Hinv Hbtok [Hcur] with ⟨#HbtEnd, #Hseal⟩
  · rw [hγm0]; iexact Hcur
  ihave #Hseal0 : bootSeal (GF := GF) gBoot (W64 0) $$ []
  · iExactEq Hseal; rw [hγm0]
  ihave #HbtEnd : bootEnded (GF := GF) (γ0.withPh π') $$ []
  · rw [show bootEnded (GF := GF) (γ0.withPh π') = bootEnded γ0 from rfl]; iexact HbtEnd
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded (γ0.withPh π') ⟨W64 0, W64 0, W64 0, false⟩ =
      ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ := by
    simp [stLoaded, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  wp_if_destruct
  · (try wp_auto)
    iunfold metaSlot at Hsl
    icases Hsl with ⟨HrdM, HoM⟩
    ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
    · iframe HnRd HrdM
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
      bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iexists gBoot, _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
    iframe «$r0» Hseal0 Hlwh0
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
        ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
        mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
        bkPreImage_lookupSel hpre _⟩, hbeE⟩
    isplitr
    · ipureintro; rfl
    ihave Hpath := firstGH_openOutMH_congrR rfl rfl rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
      (W := fun _ => mvcc.api.mvccW gx)
      (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
      (Pkh := incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
      (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
      (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
      (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
      (Pk' := fun γB' => batchLockInv (γ0.withPh π')
        (TM (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
      (Pkh' := fun γB' => batchLockInv (γ0.withPh π')
        (TMh (γ0.withPh π') (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
      (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
    isplitl [Hst Happ Hown Hrt HwReg Hpath]
    · iunfold bootBackendRowsQGTM
      iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
      isplitr
      · ipureintro; rfl
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      isplitr
      · iexists cfg.Logger'; iexact Hbh
      isplitr
      · iintro Hsl
        iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
        iunfold applyMetaAt
        isplitr
        · ipureintro; exact Hbq
        isplitl [Hsl]
        · iExactEq Hsl; rfl
        iexact Hmeta
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
      isplitr
      · imodintro; iintro %TM'; iunfold srvMetaSnap; ihave #H := HmSAll $$ %TM'; iunfold srvMetaSnap at H; iExactEq H; rfl
      ipureintro
      exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
    isplitl [Hphase]; · iExactEq Hphase; rfl
    isplitl [Hreserve HnH HnRB HnRd HnDl HnSr HnTok HnOk HwbL HoAB HnCk]
    · iunfold freshBootBackendNew
      try dsimp only
      rw [bootKB_P_eq]
      iframe HnBS HnSC Hreserve HnH HnRB HnRd HnDl Hhv HnSr HnTok HnOk HnCk
      iunfold bootLeft
      iframe HwbL HoAB
    iunfold backend.wbTok
    iframe Hwb2 Hlc2 Hlc3
  · ihave #HmSz := backend.metricsInv_of_isBackendG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg))
      (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b (Pr (γ0.withPh π')) $$ HnB
    wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
    wp_apply (hSIU (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) (Pr (γ0.withPh π')) b) $$ [$Hbpkg $HnB] as %s2 -
    (try wp_auto)
    wp_apply hI64 as %f1 -
    wp_apply hHB as %str1 -
    wp_apply hStr as %f2 -
    wp_apply hI64 as %f3 -
    wp_apply hHB as %str2 -
    wp_apply hStr as %f4 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl2 -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    ihave #HinvA : inv applyN (consInv (GF := GF) (γ0.withPh π') TRow.triv Lk) $$ []
    · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
    ihave Hst : applyThreadQ (GF := GF) (γ0.withPh π') (1 : Qp).half.half
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ $$ [Hst]
    · iexact Hst
    ihave #HmV := bootMetaAt_gateQ (γ0.withPh π') (1 : Qp).half.half γB (bootP (storage.openLimit cfg)) b _
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
    · iunfold bootMetaAt
      isplitr
      · ipureintro; first | rfl | exact Hbq
      iexact Hmeta
    iunfold isMetaBackend at HmV
    icases HmV with ⟨%bi, %Hbi, #HRTx⟩
    cases Hbi
    wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
    wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γ0.withPh π').m0)
        iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
          applyThreadQ (γ0.withPh π') (1 : Qp).half.half ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩))
      $$ [$Hschpkg $Hzlg $Hrtx $Hsl $Hst] as %ev ⟨⟨Hsl, Hst⟩, Hev⟩
    · iapply pureMeta_viewOpen
    (try wp_auto)
    cases ev with
    | ok ei =>
      (try wp_auto)
      wp_apply hZE as %fe -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl3 -
      wp_auto
      wp_apply hErr
      · iexact Hzlg
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      ihave #Hcr2 := backend.commitReq_trueG (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg))
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (TMh (γ0.withPh π') π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
        (Pr := Pr (γ0.withPh π')) (Hk := Hk γB)
      wp_apply (hClose (G_f γ0 π0 γB) γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv (γ0.withPh π') (TM π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (batchLockInv (γ0.withPh π') (TMh (γ0.withPh π') π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        iprop(True) (Pr (γ0.withPh π')) (Hk γB) b iprop(True) iprop(True) ((mf γ0 π0).at io).tagOf) $$ [Hop1] as %ec2 -
      · iframe HnBS HnSC Hop1 Hcr2
      (try wp_auto)
      iapply HΦ
      ileft
      isplitl [Hev]
      · iapply errOrNil_ne Er _ (by simp) $$ Hev
      · ipureintro
        first | exact hbeE.2 rfl | exact hbeE.2 Hif | (cases beE <;> simp_all)
    | nil =>
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
        bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists gBoot, _, γ0, π0, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
      iframe «$r0» Hseal0 Hlwh0
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, bootKB_P_eq γB b gx (storage.openLimit cfg),
          ⟨bkPreImage_metaIsSel hpre, bkPreImage_rkSel hpre,
          mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dgetSel hpre]; rfl), fun n _ => bkPreImage_lookupSel hpre n,
          bkPreImage_lookupSel hpre _⟩, hbeE⟩
      isplitr
      · ipureintro; rfl
      ihave Hpath := firstGH_openOutMH_congrR rfl rfl rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (TM (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (Pkh := incomingHeld (freshRtMeta cl none lw) γ0 π0 (bootP (storage.openLimit cfg)) lw Ir Q)
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv (γ0.withPh π')
          (TM (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pkh' := fun γB' => batchLockInv (γ0.withPh π')
          (TMh (γ0.withPh π') (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRowsQGTM
        iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
        isplitr
        · ipureintro; rfl
        isplitr
        · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
        isplitr
        · iexists cfg.Logger'; iexact Hbh
        isplitr
        · iintro Hsl
          iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
          iunfold applyMetaAt
          isplitr
          · ipureintro; exact Hbq
          isplitl [Hsl]
          · iExactEq Hsl; rfl
          iexact Hmeta
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr
        · imodintro; iintro %TM'; iunfold srvMetaSnap; ihave #H := HmSAll $$ %TM'; iunfold srvMetaSnap at H; iExactEq H; rfl
        ipureintro
        exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩
      isplitl [Hphase]; · iExactEq Hphase; rfl
      isplitl [Hreserve HnH HnRB HnRd HnDl HnSr HnTok HnOk HwbL HoAB HnCk]
      · iunfold freshBootBackendNew
        try dsimp only
        rw [bootKB_P_eq]
        iframe HnBS HnSC Hreserve HnH HnRB HnRd HnDl Hhv HnSr HnTok HnOk HnCk
        iunfold bootLeft
        iframe HwbL HoAB
      iunfold backend.wbTok
      iframe Hwb2 Hlc2 Hlc3

theorem bootstrapBackend.wp_proofFirstFreshWriter [HasExt reflectExt]
    (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hcommit : mvcc.api.mvccImage_commit.law (GF := GF))
    (E_swap : CoPset) (hE_swap : (↑applyN : CoPset) ⊆ E_swap)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInGHWith (GF := GF) (hG := hG))
    (hSBNC : consistentIndex.SetBackend.specNC (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) true)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstFreshWriter (GF := GF) (hG := hG) E_swap :=
  bootstrapBackend.specFirstFreshWriter_of_err E_swap (bootstrapBackend.wp_proofFirstFreshWriterErr errNe Hp Hr hfresh hcommit E_swap hE_swap hBP hNCI hNBH hOB hSBNC hBT hCMB hCIg hInfo hU64 hWA hMS hSize hSIU hHB hI64 hStr (schema.Validate.specErr_errNe hVal) hErr hZE hClose hSBD)

end proofFirstExistSel

end EtcdGrove
end Perennial
