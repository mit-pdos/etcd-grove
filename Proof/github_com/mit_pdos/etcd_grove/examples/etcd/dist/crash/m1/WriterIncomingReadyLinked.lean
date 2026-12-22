/- I-L, I-B. The backend name only becomes available in the fresh-name
callback. Allocate the timer handoff there and send its other half back
in the opener's client result for SetBackend. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingReadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingImage
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
open storage

/-- Only the backend ghost names are needed during open. The timer's
read rule does not depend on the Go location returned by open. -/
def incomingTicket (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (lw : GName)
    (t : ApplyState) (γm : MvccName) (ρ : GName) (γB : BNames) : IProp GF :=
  let b := { d with γB := γB }
  iprop(∃ (A : List EntryModel) (u : Bool) (g : GName), srvRLogLb γr.raft A ∗
    ⌜uint.nat (metaIdx D) = A.length ∧ imageStOk (kvModel γr.kv A) (crevOf γr.kv A) ∧
      claimOfP d.P D = kvClaim γr.kv A⌝ ∗ mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u ∗
    incomingState incomingN g (incomingShares γ π b D γs γr A lw t)
    (incomingPermission γm b ρ) ∗ ghostVar g (1 : Qp).half IncomingPhase.unopened)

theorem incomingOpenReady (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : GoInterface)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (fresh : Bool) (k0 : Nat) (lw γil : GName) (γ : ApplyNames) (π : ApplyPhys)
    (d : mvcc.KBReal) (D : Data) (hm : metaIs D π.m0)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (c : DataNU) (γc γb ρ gic gout γt : GName)
    (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (hok : dbOpensOk ∧ openMmapOk cfg ∧ d.P.WfAt D ∧ d.P.limit = openLimit cfg ∧ cfg.DataDir'.length < 2 ^ 60)
    (hv : EtcdVerifyOff (GF := GF))
    (hP : ciKeys d.P) (hbp : mvcc.bridgeParams d.P)
    (hkey : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true)
    (t : ApplyState) (ht : t.k = W64 0) (hpos : 0 < uint.nat (metaIdx D)) :
    let cl := γr.raft.raft.cl
    let tag := some (uint.nat π.m0.1)
    let W := mvccW (GF := GF) d.gx
    let Lk := crLink (GF := GF) γr lw k0 γil
    let TM := if fresh then freshClaimRow cl tag lw Ir Q else rtClaimRow cl tag lw Ir Q
    let T := if fresh then freshRtMeta (GF := GF) cl tag lw else rtMeta cl tag
    let Pr := srvPrI (GF := GF) γr k0 π.ls
    let Pk := incomingPk γ π d.P TM
    let Pkh := incomingHeld T γ π d.P lw Ir Q
    let K := snapOpenKR_TM TM γ π d.P D (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => Pr)
    let J := incomingTicket (GF := GF) γ π d D nm.γs γr lw t γm ρ
    let md := pendingMd (GF := GF) c γc γb ρ tag γ π (1 : Qp).half.half gic gout γt
    let G := fun (_ : BNames) (_ : Data) => (iprop(True) : IProp GF)
    let Hk := incomingCert (GF := GF) γr k0 γ π d.P
    incomingCreate cl lw γ π d.P D W Lk Ir Q Pr TM ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
      (⌜π.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π.m0.1 π.m0.2) -∗
      inv applyN (consInv γ TRow.triv Lk) -∗ token π.pend -∗ ghostVar π.mt 1 π.m0.1 -∗
      dghostVar π.ck (DFrac.own 1) (claimOfP d.P D) -∗ W -∗
      (∀ γB : BNames, Ir γB) -∗ (∀ γB : BNames, Q γB π.m0.1) -∗
      incomingWrites lw π.q π.m0.1 -∗
      srvImageM γr.raft.raft π.m0.1 D -∗ srvRaftLogInv γr.raft -∗ kvInv γr.raft γr.kv -∗
      monoNatAuthOwn π.ls (1 : Qp).half (uint.nat π.m0.1) -∗
      zapLoggerOk cfg.Logger' -∗ (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') -∗
      hooksOkGH G d.P (fun _ => W) Pk Pkh h (fun _ => Pr) Hk -∗
      bootClosed γb -∗ kvStoreInv kv γm γr on nm.γs -∗ latePub lw nm -∗
      lastWriteHalf π.q π.m0.1 ∗
        openPreRGH G cfg h d.P D (fun _ => W) Pk Pkh (fun b => iprop(K b ∗ J b)) md (fun _ => Pr) Hk := by
  intro cl tag W Lk TM T Pr Pk Pkh K J md G Hk
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr on nm.γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  iintro Hcreate #Hpkg #Hpair #Hinv Hpd Hmt Hck HW HIr HQ Hin #Himg #Hlog #Hkv Hls Hlg Hfg #Hhooks
    #Hboot #Hstore #Hpub
  icases incomingRead_image γr π d D hm (by rw [hc]) (by rw [hc]) (by rw [hc]; exact hpin)
    $$ Himg with ⟨%A,%u,#HA,%hi,#Hmv⟩
  obtain ⟨hlen,hst,hclaim⟩ := hi
  icases (ghostVar_split_half π.mt 1 π.m0.1).1 $$ Hmt with ⟨Hmt,Hspare⟩
  ihave Hpr := srvPrI_recv γr k0 d D π.m0.1 π.ls (by rw [hc]) (by rw [hc])
    hpin.1 hpin.2.1 hpin.2.2.1 $$ [$Himg $Hlog $Hkv $Hls]
  iunfold incomingWrites at Hin
  icases Hin with ⟨Hq,Hbatch,Hlast⟩
  ihave ⟨Hq,#Hfloor⟩ := srvFloor_open π.q D π.m0 hm $$ Hq
  ihave ⟨Hin,Hcb⟩ := Hcreate $$ Hpkg Hpair Hinv Hpd Hmt Hck HW HIr HQ [Hq Hbatch Hlast]
  · iunfold incomingWrites; iframe Hq Hbatch Hlast
  iframe Hin
  iunfold openPreRGH
  iframe Hlg Hfg Hhooks
  isplitr; · ipureintro; exact hok
  isplitl
  · iintro %i %γB Hfresh
    imod Hcb $$ %γB Hfresh with ⟨HW, HPk, HK, Hhc⟩
    let b := { d with γB := γB }
    let L := incomingShares (GF := GF) γ π b D nm.γs γr A lw t
    let F := incomingPermission (GF := GF) γm b ρ
    imod incomingState_alloc incomingN ⊤ L F $$ [Hspare] with ⟨%g,Hstate,Hg⟩
    · isplitl; · iExactEq Hspare; rfl
      simp only [F, incomingPermission]; itrivial
    iunfold incomingState at Hstate
    ihave #Hi := Hstate
    ihave Hticket : J γB $$ [Hg]
    · unfold J incomingTicket; iexists A,u,g
      iframe HA Hmv Hg
      isplitr; · ipureintro; exact ⟨hlen,hst,hclaim⟩
      iExactEq Hi; rfl
    imodintro
    ihave HG : G γB D $$ []
    · unfold G; itrivial
    iframe HW HPk Hpr HG Hhc
    isplitl [HK Hticket]
    · isplitl [HK]; · iExactEq HK; rfl
      iexact Hticket
    isimp only [kbIcMRH, md, pendingMd, BModeF.at, kbIcMR]
    iexists savedLast π.q (uint.nat (metaIdx D))
    isplitr; · ipureintro; intro; infer_instance
    isplitr; · iunfold savedLast; iframe Hfloor; ipureintro; exact Nat.le_refl _
    iintro !> ⟨%path,%hns⟩
    ihave #Hread := incomingRead_of_state Hp Hr kv γm γr on nm hbase hkv fresh b ρ γ π Ir Q path hns hP hbp
      hkey lw γil g k0 (by rw [hc]) D A u t ht hm hlen hst hclaim hpos
      $$ [$Hstore $Hlog $Hpub $Hmv $HA]
    · iExactEq Hi; rfl
    ihave #Hlaw := incomingCommit fresh c γc γb ρ γr k0 lw γil γ π b D hm Ir Q path hns hP hp hc hpin
      $$ [$Hlog $Hboot $Hinv $Hread]
    iExactEq Hlaw; rfl
  ipureintro; exact hv

end Perennial.EtcdGrove.etcd_dist.Skel
