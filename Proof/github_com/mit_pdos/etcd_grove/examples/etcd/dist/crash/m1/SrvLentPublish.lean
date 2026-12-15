/- I-L, I-B. Read a saved image using the applier's actual rights at publication. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRow
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest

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

/-- I-L. At the exact applied prefix, borrow the writer's log and compaction
rights (the compaction right at the channel's `cmpShare Ch.loan`), the apply thread's ⅜ of the claim-key ghost, and the publishing quarter.
All four are returned unchanged at the commit mask. -/
theorem writer_read_applied (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (S : Data) (X : VData) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S)
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (ua kv : GoInterface) (on : Bool)
    (x : apply.ApplyKV) (B : List EntryModel) (hi : uint.nat (metaIdx S) = B.length)
    (hck : E.γck = π.ck) (hpre : γr.raft.pre = []) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P Ir Q)
    let O := obsInX bk.γB bk.P (mvccW bk.gx) Pk S X;
    ⊢ kvStoreInv kv E.γ γr on E.γs -∗ kvApplied γr.raft γr.kv B x -∗
      srvApplyKVW E Ch ua x -∗ srvRest E γr k0 B -∗ srvShareQ E.γ bk -∗ O
      ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
      kvApplied γr.raft γr.kv B x ∗ srvApplyKVW E Ch ua x ∗ srvRest E γr k0 B ∗
      srvShareQ E.γ bk ∗ O ∗ hkSavedRows γr k0 S := by
  intro Pk O
  iintro Hi Hkv Happly Hrest Hq Ho
  iunfold kvApplied at Hkv
  icases Hkv with ⟨Hkl, %hx⟩
  iunfold kvAppliedL at Hkl
  icases Hkl with ⟨#HB, Hlen, Hcert, %hlog⟩
  iunfold srvShareQ at Hq
  icases Hq with ⟨%Reg, Hbe⟩
  icases srvApplyKVW_open E ua x $$ Happly with ⟨%p, %c, -, Hub, Hws, Hkb, Hcmp, Hclose⟩
  iunfold apply.cmpOwn at Hcmp
  icases Hcmp with ⟨Hop, Hcr⟩
  -- (live289) the apply thread's compaction right at the channel's share (`cmpShare Ch.loan`)
  iunfold apply.cmpRight at Hcr
  iunfold wStQ at Hws
  icases Hws with ⟨Hl, Hc2⟩
  iunfold srvRest at Hrest
  icases Hrest with ⟨Hrb, Hch, Htag⟩
  iunfold apply.claimHalf at Hch
  icases Hch with ⟨Hcl, H38, Hok, Hle⟩
  -- the apply thread's ⅜ of the claim-key ghost (`claimHalf`), at the batch lock's names
  isimp only [hck, hpre, List.nil_append] at H38
  isimp only [hlog] at Hl
  isimp only [hx.2] at Hcr
  rw [hns]
  obtain ⟨hk, hm⟩ := srvLentKey_mask path
  imod obsInX_mvccImage Hp Hr Hc _ hk hm kv E.γ γr on E.γs bk Pk S X
    (1 : Qp).half.half E.stq (apply.cmpShare Ch.loan) (kvModel γr.kv B) none (crevOf γr.kv B) Reg
    $$ [Hi Hbe Hl Hcr Ho] with ⟨Hbe, Hl, Hcr, Ho, %hf, -, %u, #Himg⟩
  · iframe Hi Hbe Hl Hcr Ho
  ihave ⟨Ho, H38, %hmeta⟩ := obsInX_metaClaim γr.raft.raft.cl γ π bk hP Ir Q S X
    (kvClaim γr.kv B) apply.claimFrac38 $$ [Ho H38]
  · iframe Ho H38
  ihave ⟨Ho, Hpair⟩ := obsInX_ciPair γr.raft.raft.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q S X $$ Ho
  imodintro
  iframe Ho
  isplitl [Hlen Hcert]
  · iunfold kvApplied
    isplitl
    · iunfold kvAppliedL; iframe HB Hlen Hcert; ipureintro; exact hlog
    ipureintro; exact hx
  isplitl [Hub Hl Hc2 Hkb Hop Hcr Hclose]
  · iapply Hclose $$ %c Hub [Hl Hc2] Hkb [Hop Hcr]
    · iunfold wStQ; rw [hlog]; iframe Hl Hc2
    · iunfold apply.cmpOwn; iunfold apply.cmpRight; rw [hx.2]; iframe Hop Hcr
  isplitl [Hrb Hcl H38 Hok Hle Htag]
  · iunfold srvRest; iframe Hrb Htag
    iunfold apply.claimHalf; iframe Hcl Hok Hle
    rw [hck, hpre, List.nil_append]; iexact H38
  isplitl [Hbe]
  · iunfold srvShareQ; iexists Reg; iexact Hbe
  iunfold hkSavedRows
  isplitr
  · iexists B, u
    iframe HB Himg
    ipureintro
    exact ⟨hi, by intro he; subst B; exact hi0 hi, hmeta.1, hf.2, hmeta.2⟩
  icases Hpair with (%h | #Hpair)
  · ileft; ipureintro; exact h
  · iright; iexact Hpair

/-- I-L. Publish into the very batch lock used for observation. The
backend quarter comes from srvBeOwn at this backend. The applier keeps
its existing residual ownership while the lock holds the quarter. -/
theorem writer_publish_applied (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (S : Data) (X : VData) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S)
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (ua kv : GoInterface) (on : Bool)
    (x : apply.ApplyKV) (B : List EntryModel) (hi : uint.nat (metaIdx S) = B.length)
    (hck : E.γck = π.ck) (hpre : γr.raft.pre = [])
    (srv : Loc) (lw : GName) (p : mvcc.KBReal → GName) (nm : SrvLate)
    (htie : E.BkTie = srvBkTie bk) (hs : E.γs = nm.γs)
    (hn : γr.kv = nm.γk ∧ γr.raft.pre = nm.pre ∧ γr.raft.ai0 = nm.ai0) :
    let I := iprop(Ir ∗ srvRow γr.raft.raft lw E.γl p bk)
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P I Q)
    let O := obsInX bk.γB bk.P (mvccW bk.gx) Pk S X;
    ⊢ □ kvStoreInv kv E.γ γr on E.γs -∗ kvApplied γr.raft γr.kv B x -∗
      srvApplyKVW E Ch ua x -∗ srvRest E γr k0 B -∗ srvBeOwn srv E lw -∗
      latePub lw nm -∗ dghostVar (p bk) (DFrac.own (1 : Qp).half) false -∗ O
      ={(⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN}=∗
      kvApplied γr.raft γr.kv B x ∗ srvApplyKVW E Ch ua x ∗ srvRest E γr k0 B ∗
      srvBeOwnLentFull srv E lw ∗ dghostVar (p bk) DFrac.discard true ∗ O ∗ hkSavedRows γr k0 S := by
  intro I Pk O
  iintro #Hi Hkv Ha Hr Hb #Hpub Hflag Ho
  icases srvBeOwn_share srv E $$ Hb with ⟨Hb, %d, %hd, #Hsh, Hq⟩
  have hb : d = bk := srvBkTie_inj d bk (hd.symm.trans htie)
  subst d
  imod writer_read_applied Hp Hr Hc γr k0 γ π bk I Q path hns hP S X hi0 E Ch ua kv on x B hi hck hpre
    $$ Hi Hkv Ha Hr Hq Ho with ⟨Hkv, Ha, Hr, Hq, Ho, Hrows⟩
  unfold O Pk I
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, HR, Hf⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨Hkey, ⟨HIr, Hrow⟩, Hl, HQ⟩
  imod srvRow_publish ((⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN) γr.raft.raft lw E.γl p bk nm kv E.γ γr on rfl
    $$ [Hflag Hrow Hq] with ⟨Hrow, #Hflag⟩
  · iframe Hflag Hrow Hpub Hq
    imodintro
    iunfold srvImgIr
    rw [← hs]; iframe Hi Hsh
    ipureintro; exact hn
  imodintro
  iframe Hkv Ha Hr Hb Hflag Hrows
  iunfold obsInX
  iframe HW Hv Hd Hh HR Hf
  iunfold batchLockInv
  iexists mm
  rw [metaTMR_unfold]
  iframe Hmt Hkey HIr Hrow Hl HQ Htk Hreg Hterm

end Perennial.EtcdGrove.etcd_dist.Skel
