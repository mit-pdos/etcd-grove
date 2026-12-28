/-
The lemmas of `applyAll`'s snapshot case (`kvAppliedOn_sa`, `snapRecv_imageR`, `snapRecv_imageOnR`,
`srvSnapDir_of_RO`), moved unchanged out of its proof `ApplyAllSnap.lean` (import tiers, 2026-11-19:
the examples' definitions import them, and a proof file is imported by linking modules only).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyAll
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applySnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyEntries
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Backend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__snapshotIfNeededAndCompactRaftLog
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.VerifyBackendConsistency
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Spec.go_etcd_io.raft.v3.raftpb.Message__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.Message__GetSnapshot
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadata
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.Message__GetTo
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReportSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MergedImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapAuthRecover
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section kvsa
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The applied auth state's revision is at least 1, with auth on** (auth-schema-srv A6's L-rev: the
lend's premise). -/
theorem kvAppliedM_rev (on : Bool) (γr : ReadNames) (A : List EntryModel) (x : apply.ApplyKV)
    (sa : auth.AuthState) :
    kvAppliedM (GF := GF) γr.raft γr.kv A x sa ⊢
      kvAppliedM γr.raft γr.kv A x sa ∗ ⌜on = true → 1 ≤ sa.revision⌝ := by
  cases on with
  | false =>
    iintro H; iframe H; ipureintro; intro h; cases h
  | true =>
    simp only [kvAppliedM]
    iintro H
    icases kvAppliedOn_sa γr A x sa $$ H with ⟨H, %hsa⟩
    iframe H
    ipureintro; intro _; rw [hsa]; exact srvAuthAtLog_rev_pos γr.kv A

end kvsa

section recvR
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
open go_etcd_io.raft.v3

/-! ### The snapshot receive inside the window (R2d'a task 4)

`snapRecv_image(On)` with the rest buckets at an image `r0` of the applied log `A`'s table
(`srvRestRp E γr A r0`) whose members have the model's ids (`hids`; inside the window `r0` is
`restReplay`, `restReplay_memKeys`), through the ids form of `membership.clusterImageOk_restModel`.
The proofs are the frozen ones with the rest opened and closed by `srvRestRp_open`/`srvRestRp_close`. -/

-- (no-mode N3 m5a) `snapRecv_imageR`, the auth-off receive, deleted (the off arm of `applyAll`'s
-- snapshot case went with h4).

/-- I-L, I-S. Retain the exact rest buckets of the received image, including which
buckets exist. Use the equality of the two models at the incoming log. -/
theorem snapshot_rest_at (γr : ReadNames) (d : mvcc.KBReal) (D : backend.Data)
    (k0 : Nat) (A : List EntryModel)
    (hr : bkRestAtNAL γr.kv.lt.mt (appliedTableM γr A) γr.kv.c0 γr.raft.raft.boot
      (γr.raft.pre ++ A) D)
    (ha : authBucketsAt (kvAuth γr.kv A) (backend.rbData d.P D))
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A) =
        restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A)) :
    restImg γr k0 A (backend.rbData d.P D) := by
  left
  constructor
  · obtain ⟨f, hf, hb⟩ := hr
    refine ⟨f, hf, fun n hn hna => ?_⟩
    rw [hcatch, rbData_real_lookup d D n hn]
    exact hb n hn hna
  · rw [kvAuth_unmasked] at ha
    exact ha

/-- I-L, I-S. At a snapshot install, split a fresh counter between the apply
protocol and the batch lock at the same physical name and stored index. -/
theorem snapshot_ls_alloc (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (i : w64) (v : GMap GoString backend.BktData)
    (hi : uint.nat i = A.length) (hr : restImg γr k0 A v) :
    srvRLogLb (GF := GF) γr.raft A ⊢
      |==> ∃ γls : GName, monoNatAuthOwn γls (1 : Qp).half (uint.nat i) ∗ srvPr γr k0 γls v := by
  rw [hi]
  iintro #HA
  imod (lsOwn_alloc (GF := GF) A.length) with ⟨%γls, Happly, Hlock⟩
  imodintro
  iexists γls
  iframe Happly
  iunfold srvPr
  iexists A
  iframe HA Hlock
  ipureintro; exact hr

/-- (#102 item 11, 2026-12-22) **The received image keeps the applied log's cluster version**: its `cluster` bucket is
the model's at the longer committed log `A'`. -/
theorem snapImage_clusterVerIn {γr : ReadNames} {d : mvcc.KBReal} {D : backend.Data} {cl : Loc} {i : w64}
    {A A' : List EntryModel} {memI : GMap w64 apply.MemberM} {k0 : Nat} {r0 : apply.RestM}
    (H : SnapImageFactsOn γr d D cl i A A' memI)
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
      restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
    (hr : r0.bk = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk)
    (hv : apply.clusterVerIn r0.bk) : apply.clusterVerIn (backend.rbData d.P D) := by
  rw [hr] at hv
  have h := clusterVerIn_restModelAt γr.kv.c0 γr.raft.raft.boot k0 k0
    ((List.prefix_append_right_inj γr.raft.pre).2 H.pre) hv
  rw [hcatch] at h
  refine apply.clusterVerIn_congr ?_ h
  have e := H.hA'.1 go!"cluster" (by unfold auth.authBkts; decide)
  rw [e, GMap.lookup_insert_ne _ _ (by decide)]

/-- **`snapRecv_imageOn` inside the window** (R2d'a task 4): at an image `r0` with the model's ids. -/
theorem snapRecv_imageOnR (γ : SrvRaft) (γr : ReadNames) (E : apply.AEnv GF) (i ai : w64)
    (D : backend.Data) (d : mvcc.KBReal) (A : List EntryModel) (x : apply.ApplyKV) (cl : Loc)
    (H : apply.RestM → IProp GF) (sa : auth.AuthState) (_hkb : E.BkTie = srvBkTie d)
    (hraft : γr.raft = ⟨γ, [], W64 0⟩) (hc0 : γr.kv.c0 = W64 0)
    (hch : γr.kv.ch0 = apply.alarmChain true false false) (hlog0 : γr.kv.log0 = [[], []])
    (hai : uint.Z ai = uint.Z γr.raft.ai0 + A.length) (hi : uint.Z ai < uint.Z i)
    (hboot : (γ.boot.length : Int) ≤ uint.Z i)
    (hRO : srvRestShape E d.γB cl H)
    (r0 : apply.RestM) (k0 : Nat)
    -- (B6′, 2026-12-04: until then the ids only) the image's members the model's, by id and peer URLs; (k0, ledger
    -- 2026-12-12) at the apply thread's start index `k0` (`restModelAt`)
    (hpeers : ∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
      ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) :
    ⊢ srvKVInvs E γr -∗ srvImageOn γ i D -∗
      kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) -∗ srvRestRpM E γr A r0 -∗
      membership.isRaftCluster cl ={⊤}=∗
      kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗ srvRestRpM E γr A r0 ∗
      ∃ (A' : List EntryModel) (u : Bool), srvRLogLb γr.raft A' ∗
        ⌜restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
          restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')⌝ ∗
        ⌜restImg γr k0 A' (backend.rbData d.P D)⌝ ∗
        ⌜SnapImageFactsOn γr d D cl i A A'
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem⌝ ∗
        -- (k0, ledger 2026-12-12, (a′); until then B6′, `r0`'s by id and peer URLs) the image's members' peer URLs the
        -- boot members' (`committed_peerURLs`; `Recover.spec`'s premise at the lock's `U`)
        ⌜∀ k, ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem !! k).map apply.MemberM.peerURLs =
            ((memBoot γr.raft.raft.boot) !! k).map apply.MemberM.peerURLs⌝ ∗
        -- (#84 (ii), 2026-12-05) and voters (`committed_voters`: `Recover.spec`'s premise)
        ⌜membership.allVoters (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem⌝ ∗
        mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗
        E.Cp (crevOf γr.kv A') := by
  have hpre0 : γr.raft.pre = [] := by rw [hraft]
  have hai0 : γr.raft.ai0 = W64 0 := by rw [hraft]
  have hrr : γr.raft.raft = γ := by rw [hraft]
  have hids : ∀ k, (r0.mem !! k).isSome =
      ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).isSome := fun k => by
    have := congrArg Option.isSome (hpeers k); simpa only [Option.isSome_map] using this
  have hz : uint.Z (W64 0) = 0 := rfl
  iintro #Hinvs #Himg Hka Hrest #Hrc
  iunfold srvRestRpM at Hrest
  icases Hrest with ⟨Hrest, Hclh⟩
  ihave ⟨%f0, %Hf0, Hrest, HrL, HrG, HrQ, HrE⟩ := srvRestRpMB_open E γr A r0 $$ Hrest
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, #HcI, #HrI, -, -, %Hw, %Hrows0, %Hrows1, -⟩
  have Hrows := And.intro Hrows0 Hrows1
  -- the certificate's KV names agree with the member's on the start values
  iunfold srvImageOn at Himg
  icases Himg with ⟨⟨%γk', %hk', #Hdb⟩, -⟩
  obtain ⟨h0', h1', h2', h3'⟩ := hk'
  -- (#90 pg64) the certificate's minimum lease TTL the cluster's, the member's (`kvInv_mt`)
  ihave %hmtR := kvInv_mt γr.raft γr.kv $$ HkI
  have hmt' : γk'.lt.mt = γr.kv.lt.mt := by rw [h3', hmtR, hrr]
  have hR : ∀ B, kvRaftOfOn γk'.c0 γk'.ch0 (srvAuthSt0, γk'.log0, []) B =
      kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) B := by
    intro B; rw [h0', h1', h2', hc0, hch, hlog0]
  have hk : ∀ B, kvModel γk' B = kvModel γr.kv B := by
    intro B; unfold kvModel kvFold; rw [hR, h0', hc0]
  have hsa : ∀ B, kvAuth γk' B = kvAuth γr.kv B := by
    intro B; unfold kvAuth kvFold; rw [hR, h0', hc0]
  have hcr : ∀ B, crevOf γk' B = crevOf γr.kv B := by
    intro B; simp only [crevOf, h0', h1', hc0, hch]
  iunfold dbImageOn at Hdb
  icases Hdb with ⟨%A', %u, #HA'0, %hA', #Him0⟩
  ihave #HA' : srvRLogLb γr.raft A' $$ []
  · rw [hraft]; iexact HA'0
  obtain ⟨hlen', himA, hst, hclI⟩ := hA'
  have hclaimI : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γr.kv A' := by
    rw [hclI.1]; simp [kvClaim, h0', hc0]
  simp only at hlen'
  rw [hz] at hlen'
  rw [hk, hcr] at hst
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hal, %Hch'⟩
  iunfold kvAppliedLOn at Hal
  icases Hal with ⟨#HA, Hhi, #Hc, %Hl⟩
  ihave %Hcmp := srvRLogLb_prefix γr.raft A A' $$ [HA HA']
  · iframe HA HA'
  rw [hai0, hz] at hai
  have hAA' : A <+: A' := by
    rcases Hcmp with h | h
    · exact h
    · have := h.length_le; omega
  imod kv_log_ccOkOn γr.raft γr.kv A' $$ HkI HrI HA' with %Hcc
  -- (sweep repairs 1, S4) the committed log's cluster requests
  imod kv_log_verOkOn γr.raft γr.kv A' $$ HkI HrI HA' with %Hver
  imod kv_log_plainOn γr.raft γr.kv A' $$ HkI HrI HA' with %Hpl
  -- the cluster's in-memory members, from the rest resource
  obtain ⟨secured, hRO, -⟩ := hRO
  rw [hRO]
  iunfold srvRestOwnAtH at Hrest
  icases Hrest with ⟨Hro, HH⟩
  iunfold srvRestOwnAt at Hro
  icases Hro with ⟨Hrb, Hrn, ⟨Hmem, Hvt⟩, %Hmi⟩
  ihave #HA'' : srvRLogLb γr.raft (γr.raft.pre ++ A') $$ []
  · rw [hpre0, List.nil_append]; iexact HA'
  have hLL : γr.raft.pre ++ A <+: γr.raft.pre ++ A' := (List.prefix_append_right_inj _).2 hAA'
  have hbl : γr.raft.raft.boot.length ≤ (γr.raft.pre ++ A').length := by
    rw [hpre0, hrr, List.nil_append]; omega
  have hcc' : ∀ m ∈ γr.raft.pre ++ A', m.typ ≠ W32 0 → ccWideOk γr.raft.raft.cfg m.data := by
    rw [hpre0, List.nil_append]
    intro m hm ht
    exact ccPolOk_wide _ _ (Hcc m hm ht)
  -- (route B) the entries within the boot log's length the boot policy's
  ihave %hbcc' := srv_bootPrefix_ccBoot γr.raft (γr.raft.pre ++ A') $$ [HrI HA'']
  · iframe HrI HA''
  ihave Hax := membership.clusterImageOk_restModel_holds cl γr.raft γr.kv.c0
    (γr.raft.pre ++ A) (γr.raft.pre ++ A') hpre0 hc0 hLL hbl hcc' hbcc'
    (by rw [hpre0, List.nil_append]; exact Hver) k0 _
    (fun k => by rw [apply.restLeasesWith_mem]; exact hids k)
    $$ Hrc HrI HA'' Hmem
  icases Hax with ⟨Hmem, %Himg⟩
  -- (k0, (a′)) the members' peer URLs at `A'` are the boot members' (`committed_peerURLs`)
  imod committed_peerURLs γr.raft A' hpre0 $$ HrI HA' with %Hpe
  have hpeerI : ∀ k, ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem !! k).map
      apply.MemberM.peerURLs = ((memBoot γr.raft.raft.boot) !! k).map apply.MemberM.peerURLs := by
    intro k
    have e1 := Hpe k
    simp only [hc0, hpre0, List.nil_append]
    exact e1
  imod committed_voters γr.raft (γr.raft.pre ++ A') hpre0 $$ HrI HA'' with %Hvot0
  have hvotI : membership.allVoters
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem := by
    rw [hc0]; exact Hvot0
  -- the image's clauses at the member's names
  obtain ⟨hci, htm, hrest, hauth⟩ := himA
  rw [hsa] at hauth
  have hrest' : bkRestAtNAL γr.kv.lt.mt (appliedTableM γr A') γr.kv.c0 γr.raft.raft.boot
      (γr.raft.pre ++ A') D := by
    obtain ⟨f, hf, hb⟩ := hrest
    simp only [List.nil_append] at hf hb
    have hT : kvLeases γk' A' = appliedTableM γr A' := by
      rw [appliedTableM_true, hpre0]; unfold kvLeases kvFold; simp only [List.nil_append]; rw [hR, h0', hc0]
    rw [hT, hmt'] at hf
    rw [hT] at hb
    refine ⟨f, hf, fun n hn hna => ?_⟩
    rw [hb n hn hna, hpre0, hrr, hc0, h0', List.nil_append]
  -- (N3 3a-ii) the image's compaction revision the store's permit (`crevOf_cpOk_on`)
  imod crevOf_cpOk_on γr.raft γr.kv A' $$ HkI HrI HA' with HCp
  -- (auth-lease S3a, Draft rev 5 §5) the image's leased keys' leases are live in the mode's table
  have hl0 : mvcc.LogNoLease ([[], []] : mvcc.Log) := by
    intro cs hcs c hc; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
    rcases hcs with rfl | rfl <;> simp at hc
  have hlive : keysLeasesLive (kvFold γr.kv A') := by
    unfold kvFold; rw [hlog0]; exact keysLeasesLive_kvRaftOfOn _ _ _ _ hl0
  imodintro
  isplitl [Hhi]
  · iunfold kvAppliedOn
    iunfold kvAppliedLOn
    iframe HA Hhi Hc
    ipureintro; exact ⟨Hl, Hch'⟩
  isplitl [Hrb Hrn Hmem Hvt HH HrL HrG HrQ HrE Hclh]
  · iunfold srvRestRpM
    iframe Hclh
    iapply srvRestRpMB_close
    iexists f0
    iframe HrL HrG HrQ HrE
    isplitr
    · ipureintro; exact Hf0
    rw [hRO]
    iunfold srvRestOwnAtH
    iframe HH
    iunfold srvRestOwnAt
    iframe Hrb Hrn Hmem Hvt
    ipureintro; exact Hmi
  iexists A', u
  iframe HA'
  have hfacts : SnapImageFactsOn γr d D cl i A A'
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem := {
    pre := hAA'
    len := by omega
    hst := hst
    nolease := fun k id hk => by
      rw [appliedTableM_eq_model γr A' hpre0]
      exact hlive k id hk
    hmetaI := by obtain ⟨t, ht⟩ := htm; exact ⟨t, hci, ht⟩
    hlease := imageLeasesAtT_of_NAL d hrest'
    halarm := by have h := image_alarmNAL d hrest'; rwa [hpre0, List.nil_append] at h
    hauthI := authBucketsAt_rbData d D _ hauth
    hmemb := image_membBucketsNAL d hrest'
    himg := clusterImageOk_of_NAL d _ hrest' Himg
    hA' := ⟨restModel_bk_of_NAL d hrest', rfl⟩
    hclaim := ⟨hclaimI, hclI.2⟩ }
  ihave %hcatch := restModelAt_catch_inv γr k0 A' (by rw [hc0, hai0]; omega)
    (by simpa only [hpre0, List.nil_append] using hbl) $$ [HrI HA']
  · iframe HrI HA'
  isplitr
  · ipureintro; exact hcatch
  isplitr
  · ipureintro; exact snapshot_rest_at γr d D k0 A' hrest' hfacts.hauthI hcatch
  isplitr
  · ipureintro; exact hfacts
  isplitr
  · ipureintro; exact hpeerI
  isplitr
  · ipureintro; exact hvotI
  isplitr
  · rw [← hk, ← hcr]; iexact Him0
  -- the compaction revision's permit (`crevOf_cpOk_on`)
  rw [Hw.2]
  iapply kvCpAt_of_log γr A' _ (fun _ => Int.le_refl _) $$ [$HCp $HA']

end recvR

section snapDir
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (restart S6a, 2026-11-13) **The disk snapshot's directory, from the snapshot path's bundle**: the
bundle's storage over its snapshotter, the member's directory invariant at the removal counter
`γm` (`snapRmM`). -/
theorem srvSnapDir_of_RO (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γm : GName) (id : w64) :
    srvMemberIDAddr s ↦□ id ∗ srvSnapRO (GF := GF) s ci E γr γm ⊢ srvSnapDir γr.raft.raft id s γm := by
  iintro ⟨#Hmid, #Hro⟩
  iunfold srvSnapRO at Hro
  icases Hro with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d, %Hp,
    #HL, #Hzl, #HD, #HF, #HFg, #Hvo, #HQ, #HW, #HSs, #HSi, #HH, #HHi, #HSt, #HM, #Hinv,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hsws⟩
  icombine Hmid HM gives %hidm
  subst hidm
  obtain ⟨-, -, -, hsl, -⟩ := Hp
  iunfold srvSnapDir
  iexists stp, ss, config.snapDirOf cfg.DataDir', γd, srvImageM γr.raft.raft, snapRmM γm
  iunfold rnSnapInv
  iframe HSt HSi Hinv Hsws
  isplitr
  · ipureintro; exact hsl
  iintro !> %j #Hj
  iunfold snapRmM
  iexact Hj

end snapDir

end EtcdGrove
end Perennial
