/- I-B, I-F. The alarm store's ForceCommit closes the first start's boot
window. The live transaction synchronizes both crash rows to its base. The
auth and rest owners together with the meta keys certify that actual datum. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CmtSyncOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)
section rows
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 2000000
/-- I-B. A fresh startup's real rest and auth observations, plus the two
well-formed meta keys, close the boot alternative at the locked datum. -/
theorem kbStageB.start_image (c : DataNU) (γc γb : GName) (r : Option Nat)
    (D : backend.Data) (γk : KVNames)
    (hfresh : mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hmeta : ∃ m, metaIs D m)
    (hrest : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → D.lookup n = restBootBk.lookup n)
    (hauth : authBucketsAt (auth.bump auth.bootState) D) :
    srvRLogLb (GF := GF) ⟨c.γ, [], W64 0⟩ [] -∗ kbStageB c γc γb r D D ==∗
      kbStageB c γc γb r D D ∗ srvImageOn c.γ (metaIdx D) D := by
  iintro #HL HK
  ihave #Hi : iprop(srvImageOn c.γ (metaIdx D) D ∨ ⌜bootWin D⌝) $$ [HK]
  · iunfold kbStageB at HK
    icases HK with ⟨%n, -, HK, -, -⟩
    iunfold dsKBP at HK
    icases HK with ⟨%C, -, -, #Hd, -⟩
    iunfold dbCertP at Hd
    icases Hd with ⟨(Hi | %hw), -, -⟩
    · ileft; iexact Hi
    · iright; ipureintro; exact hw.2
  icases Hi with (Hi | %hw)
  · imodintro; iframe HK Hi
  obtain ⟨hz, hc, hs, hf, _, hk, -, hsv⟩ := hw
  have hk' : ∀ k, backend.dget D mvcc.keyName k = none := by
    intro k
    rcases hk with h | h <;> simp [backend.dget, h]
  imod hfresh D hk' hs hf with Hm
  imodintro
  iframe HK
  iunfold srvImageOn
  isplitl
  · iexists γk
    isplitr; · ipureintro; exact hpin
    iunfold dbImageOn
    iexists ([] : List EntryModel), false
    iframe HL
    have hm : kvModel γk [] = mvcc.api.mvccStart.log := hpin.2.2.1
    have hcrev : crevOf γk [] = mvcc.api.mvccStart.crev := rfl
    rw [hm, hcrev]
    iframe Hm
    ipureintro
    simp only [List.nil_append, hz]
    refine ⟨rfl, ?_, ⟨mvcc.api.MvccReachable.start, by decide⟩, ?_⟩
    · obtain ⟨m, h⟩ := hmeta
      have he := (metaIdx_encMeta h.1).symm.trans hz
      refine ⟨he ▸ h.1, ⟨m.2, h.2⟩, ?_, hauth⟩
      refine ⟨id, ⟨leaseTTLsGeReq_nil _, leaseTTLsMt_nil _ _⟩, ?_⟩
      intro n hn hna
      rw [show (kvLeases γk []).ids = [] from rfl, apply.restLeasesWith_nil, restModel_nil]
      exact hrest n hn hna
    · exact ⟨by rw [hc]; rfl, hsv⟩
  · ileft; ipureintro; exact hz
/-- I-B. The auth constructor's actual pre-hook result lends its current
buckets to the lock and gets its writer and history back unchanged. -/
theorem authApplyResPre_read_boot (γa : auth.AuthNames) (stl : Loc) (d : mvcc.KBReal)
    (RD : IProp GF) (r : GMap GoString backend.BktData) :
    authApplyResPre (GF := GF) (.on γa) stl (auth.bump auth.bootState) d RD -∗
      backend.rbOwn d.γB r ={⊤}=∗
      authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗ backend.rbOwn d.γB r ∗
      ⌜authBucketsAt (auth.bump auth.bootState) r⌝ := by
  simp only [authApplyResPre]
  iintro ⟨%hs, %P, %f0, %T, %be, Hfu, Htie, Hwok, Hwh, Hlife, Hpub, Htp, %Hl,
    Hsteps, Hfresh, #Hins⟩ Hr
  ihave #Hins' := Hins
  iunfold authInstallPre at Hins'
  icases Hins' with ⟨-, -, -, #Hlend, -⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Hown, Hfuel⟩
  simp only [auth.authOwn]
  icases Hown with ⟨Hhh, Hcur⟩
  iunfold auth.authWHeld at Hwh
  icases Hwh with ⟨Hwt, Hbc⟩
  iunfold authBkLend at Hlend
  icases Hlend with ⟨#Hlend, -⟩
  have hrev : 1 ≤ (auth.bump auth.bootState).revision := by decide
  imod Hlend $$ %hs %(auth.bump auth.bootState) %Hl %hrev Hwt Hhh with ⟨%RL, HRL, #Hlaw, Hback⟩
  icases Hlaw $$ %r HRL Hr with ⟨%Hr, HRL, Hr⟩
  imod Hback $$ HRL with ⟨Hwt, Hhh⟩
  imodintro
  iframe Hr
  isplitl
  · iexists hs, P, f0, T, be
    iframe Htie Hwok Hlife Hpub Htp Hsteps Hfresh Hins
    isplitl [Hhh Hcur Hfuel]
    · iunfold auth.authOwnFu
      iframe Hfuel
      simp only [auth.authOwn]
      iframe Hhh Hcur
    isplitl [Hwt Hbc]
    · iunfold auth.authWHeld
      iframe Hwt Hbc
    ipureintro; exact Hl
  ipureintro; exact Hr

/-- I-B. Read initialized rest, auth and meta directly from the current
free writer, returning its tracked state, the batch lock's resource, the
constructor's auth authority and the idle non-auth part. -/
theorem batchGhostAt_read_boot (γa : auth.AuthNames) (stl : Loc) (d : mvcc.KBReal)
    (RD : IProp GF) (st : BSess) (cl : Cluster) (γA : ApplyNames) (Ir : IProp GF)
    (hci : ciKeys d.P) (hp : ∀ n ∈ mvcc.restBuckets, d.P.RB n = true) :
    batchGhostAt (GF := GF) d.γB d.P st true -∗
    batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir) -∗
    authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗
    rbOwnIn d.γB (kitSet (.on γa)) restBootBk ={⊤}=∗
    batchGhostAt d.γB d.P st true ∗ batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir) ∗
    authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗ rbOwnIn d.γB (kitSet (.on γa)) restBootBk ∗
    ⌜(∃ m, metaIs st.S m) ∧ (∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → st.S.lookup n = restBootBk.lookup n) ∧
      authBucketsAt (auth.bump auth.bootState) st.S⌝ := by
  iintro Hg HPk Hauth Hrb
  iunfold batchGhostAt at Hg
  icases Hg with ⟨Hv, %n, %w, %u, Hrvs, Hwb, Hwc, Hu, Hop, Htrk, Hfk, Hbuf, %hbg⟩
  iunfold trkSide at Htrk
  icases Htrk with ⟨Hhalf, Hreader⟩
  iunfold trkHalf at Hhalf
  icases Hhalf with ⟨Hk, Hside⟩
  icases rbSide_agree_in d.γB d.P _ _ _ $$ [$Hside $Hrb] with ⟨Hside, Hrb, %hr⟩
  icases rbSide_own_split d.γB d.P _ _ $$ Hside with ⟨Hown, Hback⟩
  imod authApplyResPre_read_boot γa stl d RD _ $$ Hauth Hown with ⟨Hauth, Hown, %ha⟩
  ihave Hside := Hback $$ Hown
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, Hmt, HTM, Htk, Hreg, Hterm⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨⟨%D, Hk', %Hm, Hck, #Hrk⟩, HIr, Hl, HQ⟩
  iunfold hkOwn at Hk'
  ihave %heq := ghostVar_agree d.γB.hkd _ _ _ _ $$ Hk Hk'
  have hmeta := metaIs_of_hkData hci heq.symm Hm
  have he : ∀ b ∈ mvcc.restBuckets, st.S.lookup b = (rbData d.P st.S).lookup b := by
    intro b hb
    rw [rbData_lookup, hp b hb, ite_eq_left rfl]
  have hdata : authDataOf st.S = authDataOf (rbData d.P st.S) := by
    unfold authDataOf
    rw [he go!"auth" (by decide), he go!"authUsers" (by decide), he go!"authRoles" (by decide)]
  imodintro
  iframe Hauth Hrb
  isplitl [Hv Hrvs Hwb Hwc Hu Hop Hk Hside Hreader Hfk Hbuf]
  · iunfold batchGhostAt
    iframe Hv
    iexists n, w, u
    iframe Hrvs Hwb Hwc Hu Hop Hfk Hbuf
    isplitl
    · iunfold trkSide
      iframe Hreader
      iunfold trkHalf
      iframe Hk Hside
    ipureintro; exact hbg
  isplitl
  · iunfold batchLockInv
    iexists mm
    iframe Hmt Htk Hreg Hterm
    rw [metaTMR_unfold]
    iframe HIr Hl
    iexists D
    iunfold hkOwn
    iframe Hk' Hck Hrk
    ipureintro; exact Hm
  ipureintro
  refine ⟨⟨mm, hmeta⟩, fun b hb hna => (he b hb).trans (hr b hna), ?_⟩
  unfold authBucketsAt
  rw [hdata]
  exact ha

/-- I-L. Creating the alarm bucket keeps the rest image. A strict view
already contains the bucket. In the boot window a missing bucket may be
created empty. -/
theorem srvPr_rbUpdS_alarm (γr : ReadNames) (k0 : Nat) (γls : GName)
    (S : GoString → Prop) (r : GMap GoString BktData) (hs : S go!"alarm") :
    ⊢ rbUpdS (GF := GF) (srvPr γr k0 γls) S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) := by
  iunfold rbUpdS
  iintro %v0 %v1 %h0 %h1 %hoff HP
  iunfold srvPr at HP
  icases HP with ⟨%A, Hlb, Hls, %hA⟩
  imodintro
  iunfold srvPr
  iexists A
  iframe Hlb Hls
  ipureintro
  have hother : ∀ n, go!"alarm" ≠ n → v1.lookup n = v0.lookup n := by
    intro n hn
    by_cases hs' : S n
    · rw [h1 n hs', h0 n hs', GMap.lookup_insert_ne _ _ hn]
    exact hoff n hs'
  have hpres : (v0.lookup go!"alarm").isSome → v1.lookup go!"alarm" = v0.lookup go!"alarm" := by
    intro h
    rw [h1 _ hs, GMap.lookup_insert, ← h0 _ hs]
    cases he : v0.lookup go!"alarm" with
    | none => rw [he] at h; simp at h
    | some x => rfl
  rcases hA with ⟨⟨f, hf, hD⟩, ha⟩ | ⟨hA0, hpre, hc0, hb⟩
  · refine restImg_congr (fun n _ => ?_) (Or.inl ⟨⟨f, hf, hD⟩, ha⟩)
    by_cases hn : go!"alarm" = n
    · subst n
      apply hpres
      rw [hD _ (by decide) (by simp [auth.authBkts]), restLeasesWith_lookup_other _ _ _ _ (by decide),
        restModelAt_eq_take]
      apply restModel_isSome
      simp [restBoot, restBootBk]
    exact hother n hn
  · refine Or.inr ⟨hA0, hpre, hc0, fun n hn => ?_⟩
    by_cases he : go!"alarm" = n
    · subst n
      cases he : v0.lookup go!"alarm" with
      | none =>
        rw [h1 _ hs, GMap.lookup_insert, ← h0 _ hs, he]
        exact bootBkOk_created _
      | some x =>
        rw [hpres (by simp [he])]
        exact hb _ hn
    rw [hother n he]
    exact hb n hn

end rows

section narrow
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
theorem dataBorn_narrow_synced (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc : GName) (g : DataGB) (u : Nat)
    (rp : GName × Ino × Option Nat × GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (tx db : Loc) (nm : DBNames) (D : backend.Data) (γk : KVNames)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hmeta : ∃ m, metaIs D m)
    (hrest : ∀ n ∈ mvcc.restBuckets, ¬ auth.authBkts n → D.lookup n = restBootBk.lookup n)
    (hauth : authBucketsAt (auth.bump auth.bootState) D) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) -∗
      monoNatLbOwn g.γb 2 -∗
      cmtInvKc γB P W Pk (kbStageB c γc g.γb r) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk Pr -∗
      bOpen γB q -∗ notCrashed (hC := (atCtxD L).goose_crashGS) -∗ ownDBN db γB.db nm D -∗ ownWTx tx nm D D -∗ srvRLogLb ⟨c.γ, [], W64 0⟩ [] ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u rp) ∗ bOpen γB q ∗
      notCrashed (hC := (atCtxD L).goose_crashGS) ∗ ownDBN db γB.db nm D ∗ ownWTx tx nm D D ∗ bootClosed g.γb := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hlb2 #Hci Ho Hnc Hdb Htx #Hi
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hge := monoNatLbOwn_valid g.γb _ n 2 $$ Hbit Hlb2
  rcases Nat.lt_or_ge n 3 with hlt | hge3
  · obtain rfl : n = 2 := by omega
    imod backend.cmtK_sync_updateW γB P W Pk i0 (kbStageB c γc g.γb r) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γt Hk Pr tx db nm D D q
        (⊤ \ ↑dataBN) hsubCmt
        iprop(monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ srvRLogLb ⟨c.γ, [], W64 0⟩ [])
        iprop(monoNatAuthOwn g.γb (1 : Qp).half 3 ∗ bootClosed g.γb)
        (by
          iintro HK ⟨Hbit, #Hi⟩
          imod kbStageB.start_image c γc g.γb r D γk hfresh hpin hmeta hrest hauth $$ Hi HK with ⟨HK, #Himg⟩
          imod kbStageB_narrow c γc g.γb r D D $$ Hbit HK Himg Himg with ⟨Hbit, HK, #Hcl⟩
          imodintro
          iframe HK Hbit Hcl)
        $$ Hci Ho Hdb Htx Hnc [Hbit] with ⟨Ho, Hdb, Htx, Hnc, Hbit, #Hcl⟩
    · iframe Hbit Hi
    -- `preFinB g.γpf g.γb 2` has `token g.γpf ∗ monoNatLbOwn g.γb 2` (since `¬ 2 < 2`), so it holds at `3` too
    ihave Hpf3 : preFinB g.γpf g.γb 3 $$ [Hpf]
    · iunfold preFinB at Hpf
      icases Hpf with (Ht | %h2)
      · iunfold preFinB; ileft; iexact Ht
      · exact absurd h2 (by omega)
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf3 Hv2 Htr Hbody] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists 3
      iframe Hbit Hpf3
      iexists BornPh.run u rp
      -- The running body depends on the stage only through n ≠ 1.
      have hrun : dataBodyB c eqD L γf g WLb 2 d (BornPh.run u rp) =
          dataBodyB c eqD L γf g WLb 3 d (BornPh.run u rp) := by
        simp only [dataBodyB]
        rw [show ((2 : Nat) ≠ 1) = ((3 : Nat) ≠ 1) from propext (by decide)]
      isimp only [bornModeB, BornPh.mode, hrun] at Hbody
      isimp only [bornModeB, BornPh.mode]
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hv Ho Hnc Hdb Htx Hcl
  · ihave #Hlb : monoNatLbOwn g.γb n $$ [Hbit]
    · iapply monoNatLbOwn_get g.γb (1 : Qp).half n $$ Hbit
    ihave #Hcl : bootClosed g.γb $$ []
    · iunfold bootClosed; iapply monoNatLbOwn_le 3 hge3 $$ Hlb
    imod Hclose $$ [Hw Hpv Hrow Hbit Hpf Hv2 Htr Hbody] with -
    · inext
      ileft
      iunfold dataRepB
      iexists d
      iframe Hw Hlr Hlp Hpv Hrow
      iexists n
      iframe Hbit Hpf
      iexists BornPh.run u rp
      iframe Hv2 Htr Hbody
    imodintro
    iframe Hv Ho Hnc Hdb Htx Hcl

/-- I-B, I-F. Create the actual commit callback from the resources meeting
inside restoreAlarms, including the auth and idle bucket owners. -/
theorem dataBorn_alarm_obs (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (g : DataGB)
    (x : GName × Ino × Option Nat × GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (d : mvcc.KBReal) (cl : Cluster) (γA : ApplyNames) (Ir : IProp GF)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (q : Qp) (γk : KVNames) (γa : auth.AuthNames) (stl : Loc) (RD : IProp GF)
    (hfresh : letI : GooseLocalGS GF := atCtxD L;
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; mvcc.api.mvccImage_fresh.law (GF := GF))
    (hpin : kvPin c.γ γk)
    (hci : ciKeys d.P) (hp : ∀ n ∈ mvcc.restBuckets, d.P.RB n = true) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) -∗ monoNatLbOwn g.γb 2 -∗
      cmtInvKc d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir))
        (kbStageB c x.2.2.2 g.γb x.2.2.1) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn x.2.2.2 (uint.nat (metaIdx D))) gic gout γt Hk Pr -∗
      srvRLogLb ⟨c.γ, [], W64 0⟩ [] -∗
      authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD -∗
      alarmSyncObs d.γB d.P (mvcc.api.mvccW d.gx)
        (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir)) Pr d.be q
        (kitSet (.on γa)) restBootBk
        iprop(authApplyResPre (.on γa) stl (auth.bump auth.bootState) d RD ∗
          ghostVar g.γv (1 : Qp).half (BornPh.run 0 x) ∗ bootClosed g.γb) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #HDS Hv #Hlb2 #Hci #HL Hauth
  iunfold alarmSyncObs
  iintro Hrb
  iunfold batchSyncObs
  iintro %st %t %db %hfin Hph Hg HW HPk HPr Ho Hnc
  imod batchGhostAt_read_boot γa stl d RD st cl γA Ir hci hp $$ Hg HPk Hauth Hrb with
    ⟨Hg, HPk, Hauth, Hrb, %h⟩
  obtain ⟨hm, hr, ha⟩ := h
  iunfold batchPhys at Hph
  icases Hph with ⟨%hk, Htxf, Hpend, Hdel, Hwb, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu⟩
  have hSC : st.S = st.C := hfin.2
  rw [hSC] at hm hr ha
  isimp only [hSC] at Hwtx
  imod dataBorn_narrow_synced c img eqD L γd γf x.2.2.2 g 0 x WLb d.γB d.P
      (mvcc.api.mvccW d.gx) (batchLockInv γA (metaTMR cl γA.ph d.γB d.P Ir))
      x.2.1 x.2.2.1 gic gout γt Hk Pr q st.tx db st.nm st.C γk hfresh hpin hm hr ha
      $$ HDS Hv Hlb2 Hci Ho Hnc Hdb Hwtx HL with ⟨Hv, Ho, Hnc, Hdb, Hwtx, #Hcl⟩
  imodintro
  iframe Hg HW HPk HPr Ho Hnc Hrb Hauth Hv Hcl
  iunfold batchPhys
  iexists hk
  iframe Htxf Hpend Hdel Hwb Hhkf Hhk Hdb Htxdb Hmu
  rw [hSC]
  iexact Hwtx
end narrow
end Perennial.EtcdGrove.etcd_dist.Skel
