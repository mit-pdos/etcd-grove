/- I-L, I-B. Borrow the writer for the commit, then restore the full server row. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentPublish

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. Restore the quarter at the very same backend. This retains the
budget used by srvShare_lend at Restore, snapshot send, and shutdown. -/
theorem writer_rejoin (srv : Loc) (E : apply.AEnv GF) (lw : GName) (bk : mvcc.KBReal)
    (htie : E.BkTie = srvBkTie bk) :
    srvBeOwnLentFull srv E lw ∗ srvShareQ E.γ bk ⊢ srvBeOwn srv E lw := by
  iintro ⟨Hb, Hq⟩
  iunfold srvBeOwnLentFull at Hb
  icases Hb with ⟨%d, %hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, Hlh, Hub⟩
  have hb : d = bk := srvBkTie_inj d bk (hd.symm.trans htie)
  subst d
  iunfold srvBeOwn
  iexists bk
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hq Hlh Hub
  ipureintro; exact htie

open Classical in
/-- I-L, I-B, I-F. Perform the backend update with the writer present at
the applied prefix. The ordinary lock, full server row, view predicate,
applier and lease claim all come back at the backend's commit mask. -/
theorem writer_commit_applied (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb δ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF)
    (Dl Dn S : Data) (X : VData) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (ua kv : GoInterface) (on : Bool) (x : apply.ApplyKV) (B : List EntryModel)
    (hi : uint.nat (metaIdx S) = B.length) (hck : E.γck = π.ck)
    (srv : Loc) (lw : GName) (htie : E.BkTie = srvBkTie bk) :
    let I := iprop(Ir ∗ gatePin δ bk.γB γb)
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P I Q)
    let O := obsInX bk.γB bk.P (mvccW bk.gx) Pk S X
    let A := iprop(kvApplied γr.raft γr.kv B x ∗ srvApplyKVW E Ch ua x ∗ srvRest E γr k0 B ∗ srvBeOwn srv E lw);
    ⊢ srvRaftLogInv γr.raft -∗ □ kvStoreInv kv E.γ γr on E.γs -∗
      kbStageB c γc γb r Dl Dn -∗ srvFloorLast π.q Dn -∗ O -∗ Pr (rbData bk.P S) -∗ A -∗
      □ generationHk δ bk.γB γr k0 (uint.nat π.m0.1) bk.P S
      ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
      kbStageB c γc γb r (if S = Dn then Dl else Dn) S ∗ srvFloorLast π.q S ∗
      O ∗ Pr (rbData bk.P S) ∗ A := by
  intro I Pk O A
  iintro #HL #Hi HK Hlast Ho HPr Hw #Hhook
  icases obsInX_gatePin δ γb γr.raft.raft.cl γ π bk.γB bk.P (mvccW bk.gx) Ir Q S X $$ Ho with ⟨#Hpin, Ho⟩
  iunfold generationHk at Hhook
  icases Hhook with ⟨#Hk, #Hg, #Hrt, %hzero⟩
  ihave #Hgate := batchGate_at δ bk.γB γb S $$ [$Hpin $Hg]
  ihave #Hstage : stageHk γb γr k0 (uint.nat π.m0.1) bk.P S $$ []
  · iunfold stageHk; iframe Hk Hgate
  icases obsInX_floorLast γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) I Q Dn S X $$ [Ho Hlast] with
      ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  imod kbStageB_step_obs c γc γb r Dl Dn S _ iprop(O ∗ A) hle $$ HK [Ho Hw] []
    with ⟨HK, Ho, Hw⟩
  · iframe Ho Hw
  · iintro %n Ha ⟨Ho, Hw⟩
    imod srvHk_conf γr k0 (uint.nat π.m0.1) bk.P S hp hpin.1 bk.γB path hns
      $$ [$HL $Hk] with ⟨%m, Hm, Hrow⟩
    imod obsInX_saved γr k0 γb n γ π bk.γB bk.P (mvccW bk.gx) I Q S X m A _
      $$ Hstage Ha Ho Hw Hm Hrow Hrt [] with ⟨Ha, Ho, Hw, Hsv⟩
    · iintro - Ho Hw
      unfold A
      icases Hw with ⟨Hkv, Happly, Hrest, Hb⟩
      icases srvBeOwn_share srv E $$ Hb with ⟨Hb, %d, %hd, -, Hq⟩
      have hb : d = bk := srvBkTie_inj d bk (hd.symm.trans htie)
      subst d
      have hpre : γr.raft.pre = [] := by rw [hc]
      imod writer_read_applied Hp Hr Hc γr k0 γ π bk I Q path hns hP S X hzero E Ch ua kv on x B hi hck hpre
        $$ Hi Hkv Happly Hrest Hq Ho with ⟨Hkv, Happly, Hrest, Hq, Ho, Hrows⟩
      ihave Hb := writer_rejoin srv E lw bk htie $$ [$Hb $Hq]
      imodintro
      iframe Ho Hkv Happly Hrest Hb Hrows
    icases hkSaved_project c.γ γr k0 _ n bk.P S hp hc hpin $$ [$HL $Hsv] with ⟨Himg, Hconf, Hrt', %hpre⟩
    imodintro
    iframe Ha Ho Hw
    iunfold dbCertP
    iframe Himg Hconf Hrt'
    ipureintro; exact hpre
  imodintro
  iframe HK Hnew Ho HPr Hw

/-- I-L. After the commit mask has been closed, the returned server row
and the applier's own kvBk suffice to take the old backend whole for
Restore. The old share invariant keeps the lend token. -/
theorem writer_restore_take (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    (srv : Loc) (E : apply.AEnv GF) (lw : GName) (bk : mvcc.KBReal)
    (htie : E.BkTie = srvBkTie bk) :
    srvBeOwn srv E lw ∗ apply.kvBk E ⊢ |={⊤}=>
      srvBeOwnLentFull srv E lw ∗ mvcc.api.mvccBackend E.γ 1 (etcdStorage bk) (E.Pk bk) := by
  iintro ⟨Hb, Hkv⟩
  icases srvBeOwn_share srv E $$ Hb with ⟨Hb, %d, %hd, #Hsh, Hq⟩
  have hb : d = bk := srvBkTie_inj d bk (hd.symm.trans htie)
  subst d
  iunfold apply.kvBk at Hkv
  icases Hkv with ⟨%d, Hm, Htk, -, Htie⟩
  rw [htie]
  iunfold srvBkTie at Htie
  icases Htie with %hd
  subst d
  imod srvShare_lend hj E.γ bk E.γl (E.Pk bk) $$ Hsh Hm Hq Htk with Hm
  imodintro
  iframe Hb Hm

end Perennial.EtcdGrove.etcd_dist.Skel
